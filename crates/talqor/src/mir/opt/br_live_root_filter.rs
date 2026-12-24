//! Joisha (ISMM 2007, §3.4) Conservative Intraprocedural Live-Root Filter (`--br-live-root-filter`).
//!
//! Identifies `LowOp::ArcRelease` and `LowOp::Call(Runtime("talqor_arc_release"))` sites on
//! cycle-capable heap tags where a *distinct*, dominating, post-live owning stack root `r`
//! provably still reaches the decremented target `v` immediately after the decrement executes
//! (`r ->* v` with zero intervening mutations along the traversed field/list dependency set).
//!
//! Because `v` remains strongly reachable from `r` after `dec(v)`, a non-zero decrement
//! (`rc: k -> k - 1`, `k >= 2`) at such a site cannot isolate a cyclic garbage component and
//! therefore safely skips Bacon–Rajan purple buffering (`possible_root`).
//!
//! Categorically excluded (never filtered):
//! - Heap field / list slot overwrites (intervening store kills `ObjFieldOffset` / `ListElement`).
//! - Last-root drops (no distinct dominating post-live anchor root).
//! - All 7 cascade edge-release sites inside `runtime.rs::drain_released_worklist`.
//! - Releases after opaque or heap-mutating calls (non-pure/non-readonly calls kill non-empty deps).
//! - Weak references, headerless `StructSlot`s, and `ptr_offset` interior pointers.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::hir::TyKind;
use crate::mir::low::{
    LowAliasClass, LowCallee, LowFunction, LowOp, LowOperand, LowOperandKind, LowPointerKind,
    LowTerminator, LowType, LowValueDefinition, LowValueId, ModuleCallAbiMap, ParamOwnership,
};
use crate::mir::opt::effect::{classify_runtime_call, RuntimeEffect};
use crate::mir::BlockId;
use crate::runtime;

const MAX_ANCHOR_PATHS_PER_VALUE: usize = 4;
const MAX_DEPS_PER_PATH: usize = 8;

/// Static compile-time telemetry for `--br-live-root-filter`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BrLiveRootFilterStats {
    pub candidate_releases: u64,
    pub filtered_releases: u64,
    pub filtered_j1_copy: u64,
    pub filtered_j2_field_or_list: u64,
}

impl BrLiveRootFilterStats {
    pub const ZERO: Self = Self {
        candidate_releases: 0,
        filtered_releases: 0,
        filtered_j1_copy: 0,
        filtered_j2_field_or_list: 0,
    };

    pub fn merge(&mut self, other: Self) {
        self.candidate_releases = self
            .candidate_releases
            .saturating_add(other.candidate_releases);
        self.filtered_releases = self
            .filtered_releases
            .saturating_add(other.filtered_releases);
        self.filtered_j1_copy = self.filtered_j1_copy.saturating_add(other.filtered_j1_copy);
        self.filtered_j2_field_or_list = self
            .filtered_j2_field_or_list
            .saturating_add(other.filtered_j2_field_or_list);
    }
}

/// Memory dependency traversed along a strong root path from `AnchorPath::root`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AnchorDep {
    /// Element slot of a pointer-holding heap list.
    ListElement,
    /// Fixed-layout object field at exact byte offset (from `talqor_intrinsic_obj_load_ptr`).
    ObjFieldOffset(i64),
    /// Dynamic or opaque object field read (`talqor_obj_get` / dynamic offset).
    AnyObjField,
    /// `LowOp::Load` with explicit `LowAliasClass`.
    FieldAlias(LowAliasClass),
}

/// Proven strong reachability path from a distinct stack root `root`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct AnchorPath {
    /// Distinct owning SSA value (`LowValueId`) acting as the live strong root.
    pub root: LowValueId,
    /// Memory-alias dependencies traversed from `root` (`empty` => Rule J1 duplicate handle).
    pub deps: BTreeSet<AnchorDep>,
    /// True iff the value holds its own separate `+1` owning handle distinct from `root`'s RC.
    pub distinct_handle: bool,
}

/// Abstract provenance lattice per `LowValueId`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnchorProvenance {
    /// Unreached / uninitialized (lattice Top) or proven constant null (`0`/`None`).
    NullOrTop,
    /// Value is guaranteed strongly reachable from at least one live root in the set.
    Anchored(BTreeSet<AnchorPath>),
    /// No sound intraprocedural anchor proof (lattice Bottom).
    Unanchored,
}

impl AnchorProvenance {
    fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::NullOrTop, x) | (x, Self::NullOrTop) => x.clone(),
            (Self::Unanchored, _) | (_, Self::Unanchored) => Self::Unanchored,
            (Self::Anchored(s1), Self::Anchored(s2)) => {
                // Keep every root `r` present in BOTH incoming sets, unioning deps and
                // intersecting `distinct_handle` (`true` iff `true` on both paths).
                let mut by_root1: BTreeMap<LowValueId, Vec<&AnchorPath>> = BTreeMap::new();
                for a in s1 {
                    by_root1.entry(a.root).or_default().push(a);
                }
                let mut by_root2: BTreeMap<LowValueId, Vec<&AnchorPath>> = BTreeMap::new();
                for a in s2 {
                    by_root2.entry(a.root).or_default().push(a);
                }
                let mut merged = BTreeSet::new();
                for (root, list1) in by_root1 {
                    let Some(list2) = by_root2.get(&root) else {
                        continue;
                    };
                    // Take best merged path per common root (union of minimal dep sets).
                    let mut best_distinct: Option<BTreeSet<AnchorDep>> = None;
                    let mut best_any: Option<BTreeSet<AnchorDep>> = None;
                    for a1 in &list1 {
                        for a2 in list2 {
                            let mut deps = a1.deps.clone();
                            deps.extend(a2.deps.iter().copied());
                            if deps.len() > MAX_DEPS_PER_PATH {
                                continue;
                            }
                            if a1.distinct_handle && a2.distinct_handle {
                                let replace = best_distinct
                                    .as_ref()
                                    .is_none_or(|cur| deps.len() < cur.len());
                                if replace {
                                    best_distinct = Some(deps.clone());
                                }
                            }
                            let replace_any =
                                best_any.as_ref().is_none_or(|cur| deps.len() < cur.len());
                            if replace_any {
                                best_any = Some(deps);
                            }
                        }
                    }
                    if let Some(deps) = best_distinct {
                        merged.insert(AnchorPath {
                            root,
                            deps,
                            distinct_handle: true,
                        });
                    } else if let Some(deps) = best_any {
                        merged.insert(AnchorPath {
                            root,
                            deps,
                            distinct_handle: false,
                        });
                    }
                }
                if merged.is_empty() {
                    Self::Unanchored
                } else {
                    while merged.len() > MAX_ANCHOR_PATHS_PER_VALUE {
                        merged.pop_last();
                    }
                    Self::Anchored(merged)
                }
            }
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct FlowState {
    anchors: BTreeMap<LowValueId, AnchorProvenance>,
    /// Count of unclaimed `+1` retains (`talqor_arc_retain(tag, v)`) awaiting a subsequent
    /// `dst = Copy(v)` in Talqor MIR's `retain(a); release(old_b); b = Copy(a)` lowering.
    pending_retains: BTreeMap<LowValueId, u32>,
}

fn join_flow_states(a: &FlowState, b: &FlowState) -> FlowState {
    let mut keys: BTreeSet<LowValueId> = a.anchors.keys().copied().collect();
    keys.extend(b.anchors.keys().copied());
    let mut anchors = BTreeMap::new();
    for k in keys {
        let pa = a.anchors.get(&k).unwrap_or(&AnchorProvenance::Unanchored);
        let pb = b.anchors.get(&k).unwrap_or(&AnchorProvenance::Unanchored);
        let joined = pa.join(pb);
        if !matches!(joined, AnchorProvenance::Unanchored) {
            anchors.insert(k, joined);
        }
    }
    let mut pending_retains = BTreeMap::new();
    for (&k, &ca) in &a.pending_retains {
        if let Some(&cb) = b.pending_retains.get(&k) {
            let m = ca.min(cb);
            if m > 0 {
                pending_retains.insert(k, m);
            }
        }
    }
    FlowState {
        anchors,
        pending_retains,
    }
}

fn is_cycle_capable_arc_tag(tag: i64) -> bool {
    matches!(
        tag,
        runtime::TAG_OBJECT
            | runtime::TAG_LIST
            | runtime::TAG_TUPLE
            | runtime::TAG_DICT
            | runtime::TAG_CLOSURE
            | runtime::TAG_ITERATOR
            | runtime::TAG_TASK
    )
}

fn is_strong_owning_ptr_ty(ty: LowType) -> bool {
    matches!(
        ty,
        LowType::Pointer(
            LowPointerKind::Object
                | LowPointerKind::List
                | LowPointerKind::Tuple
                | LowPointerKind::Dict
                | LowPointerKind::Closure
                | LowPointerKind::Iterator
                | LowPointerKind::Task
        )
    )
}

fn const_int(op: &LowOperand) -> Option<i64> {
    match op.kind {
        LowOperandKind::ConstInt(v) => Some(v),
        _ => None,
    }
}

fn operand_value(op: &LowOperand) -> Option<LowValueId> {
    match op.kind {
        LowOperandKind::Value(v) => Some(v),
        _ => None,
    }
}

/// Extract `(tag, released_operand)` if `op` is either `LowOp::ArcRelease` or
/// `LowOp::Call { callee: Runtime("talqor_arc_release"), args: [tag, val], .. }`.
pub(crate) fn extract_arc_release_site(op: &LowOp) -> Option<(i64, &LowOperand)> {
    match op {
        LowOp::ArcRelease { tag, value } => Some((*tag, value)),
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } if name == "talqor_arc_release" => {
            let tag = const_int(args.first()?)?;
            let value = args.get(1)?;
            Some((tag, value))
        }
        _ => None,
    }
}

fn is_strong_owning_source_ty(func: &LowFunction, ty: &TyKind) -> bool {
    match ty {
        TyKind::Class(name) => !func
            .type_layouts
            .get(name)
            .is_some_and(|layout| layout.is_structure),
        TyKind::Nullable(inner) => match inner.non_null() {
            // `Struct?` is heap-boxed with `TalqorObjectHeader` (low.rs:101-108).
            TyKind::Class(_)
            | TyKind::List(_)
            | TyKind::Object
            | TyKind::Enum(_)
            | TyKind::Tuple
            | TyKind::Dict
            | TyKind::Closure
            | TyKind::Func { .. }
            | TyKind::Iterator
            | TyKind::Task => true,
            _ => false,
        },
        TyKind::List(_)
        | TyKind::Object
        | TyKind::Enum(_)
        | TyKind::Tuple
        | TyKind::Dict
        | TyKind::Closure
        | TyKind::Func { .. }
        | TyKind::Iterator
        | TyKind::Task => true,
        _ => false,
    }
}

fn is_zero_init_value(func: &LowFunction, vid: LowValueId) -> bool {
    func.values
        .get(vid as usize)
        .is_some_and(|val| matches!(val.definition, LowValueDefinition::ZeroInit))
}

fn is_valid_anchor_root(
    func: &LowFunction,
    ptr_offset_derived: &HashSet<LowValueId>,
    vid: LowValueId,
) -> bool {
    if ptr_offset_derived.contains(&vid) {
        return false;
    }
    let Some(val) = func.values.get(vid as usize) else {
        return false;
    };
    if matches!(val.definition, LowValueDefinition::ZeroInit) {
        return false;
    }
    if is_strong_owning_ptr_ty(val.ty) {
        return true;
    }
    // Fixed-layout load intrinsics (`talqor_intrinsic_obj_load_ptr`,
    // `talqor_intrinsic_typed_list_load_ptr`) carry `LowType::I64` on their raw result
    // value while `source_value_types[vid]` preserves the exact owning Talqor heap type.
    if val.ty == LowType::I64 {
        if let Some(src_ty) = func.source_value_types.get(vid as usize) {
            return is_strong_owning_source_ty(func, src_ty);
        }
    }
    false
}

fn collect_ptr_offset_derived(func: &LowFunction) -> HashSet<LowValueId> {
    let mut set = HashSet::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            let res = inst.result;
            match &inst.op {
                LowOp::Call {
                    callee: LowCallee::Runtime(name),
                    ..
                } if name == "talqor_intrinsic_ptr_offset" => {
                    set.insert(res);
                }
                LowOp::StackSlotAddr { .. } => {
                    set.insert(res);
                }
                LowOp::Copy(op) => {
                    if let Some(src) = operand_value(op) {
                        if set.contains(&src) {
                            set.insert(res);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    set
}

fn build_copy_canon_map(func: &LowFunction) -> HashMap<LowValueId, LowValueId> {
    let mut direct: HashMap<LowValueId, LowValueId> = HashMap::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            if let LowOp::Copy(op) = &inst.op {
                if let Some(src) = operand_value(op) {
                    direct.insert(inst.result, src);
                }
            }
        }
    }
    let mut canon = HashMap::with_capacity(func.values.len());
    for v in &func.values {
        let mut cur = v.id;
        let mut hops = 0usize;
        while let Some(&next) = direct.get(&cur) {
            if next == cur || hops > func.values.len() {
                break;
            }
            cur = next;
            hops += 1;
        }
        canon.insert(v.id, cur);
    }
    canon
}

fn compute_dominators(func: &LowFunction) -> Vec<HashSet<usize>> {
    let n = func.blocks.len();
    if n == 0 {
        return Vec::new();
    }
    let id_to_idx: HashMap<BlockId, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, b) in func.blocks.iter().enumerate() {
        match b.terminator {
            LowTerminator::Goto(t) => {
                if let Some(&ti) = id_to_idx.get(&t) {
                    preds[ti].push(i);
                }
            }
            LowTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                if let Some(&ti) = id_to_idx.get(&then_block) {
                    preds[ti].push(i);
                }
                if let Some(&ei) = id_to_idx.get(&else_block) {
                    preds[ei].push(i);
                }
            }
            LowTerminator::Return(_) | LowTerminator::ReturnVoid => {}
        }
    }

    let all: HashSet<usize> = (0..n).collect();
    let mut dom: Vec<HashSet<usize>> = vec![all; n];
    dom[0] = HashSet::from([0usize]);

    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..n {
            if preds[b].is_empty() {
                let single = HashSet::from([b]);
                if dom[b] != single {
                    dom[b] = single;
                    changed = true;
                }
                continue;
            }
            let mut iter = preds[b].iter();
            let first = *iter.next().unwrap();
            let mut next = dom[first].clone();
            for &p in iter {
                next.retain(|x| dom[p].contains(x));
            }
            next.insert(b);
            if next != dom[b] {
                dom[b] = next;
                changed = true;
            }
        }
    }
    dom
}

fn value_dominates_inst(
    func: &LowFunction,
    id_to_idx: &HashMap<BlockId, usize>,
    dom: &[HashSet<usize>],
    vid: LowValueId,
    use_blk_idx: usize,
    use_inst_idx: usize,
) -> bool {
    let Some(val) = func.values.get(vid as usize) else {
        return false;
    };
    match val.definition {
        LowValueDefinition::Parameter { .. } | LowValueDefinition::ZeroInit => true,
        LowValueDefinition::BlockParam { block, .. } => id_to_idx
            .get(&block)
            .is_some_and(|&bi| dom[use_blk_idx].contains(&bi)),
        LowValueDefinition::Instruction { block, index } => {
            let Some(&def_bi) = id_to_idx.get(&block) else {
                return false;
            };
            if def_bi == use_blk_idx {
                index < use_inst_idx
            } else {
                dom[use_blk_idx].contains(&def_bi)
            }
        }
    }
}

fn collect_op_uses(op: &LowOp, out: &mut Vec<LowValueId>) {
    let mut push = |o: &LowOperand| {
        if let LowOperandKind::Value(v) = o.kind {
            out.push(v);
        }
    };
    match op {
        LowOp::Copy(o) | LowOp::Unary { operand: o, .. } | LowOp::Assume { condition: o } => {
            push(o);
        }
        LowOp::Binary { left, right, .. } | LowOp::Power { left, right, .. } => {
            push(left);
            push(right);
        }
        LowOp::Load { address, .. } => push(address),
        LowOp::Store { address, value, .. } => {
            push(address);
            push(value);
        }
        LowOp::Guard { condition, .. } => push(condition),
        LowOp::SliceGuard {
            base, start, end, ..
        } => {
            push(base);
            push(start);
            push(end);
        }
        LowOp::SliceLoadUnchecked { slice, index, .. } => {
            push(slice);
            push(index);
        }
        LowOp::VectorGetChecked { vector, index, .. }
        | LowOp::VectorLoadUnchecked { vector, index, .. } => {
            push(vector);
            push(index);
        }
        LowOp::ListGetChecked { list, index, .. }
        | LowOp::ListLoadUnchecked { list, index, .. } => {
            push(list);
            push(index);
        }
        LowOp::BufferAlloc { capacity, .. } => push(capacity),
        LowOp::BufferPushUnchecked { buffer, value, .. } => {
            push(buffer);
            push(value);
        }
        LowOp::BufferLoadUnchecked { buffer, index, .. } => {
            push(buffer);
            push(index);
        }
        LowOp::BufferMaterialize { buffer, .. } => push(buffer),
        LowOp::Text(t) => match t {
            crate::mir::low::TextOp::New { capacity } => push(capacity),
            crate::mir::low::TextOp::AppendBytes { sink, .. }
            | crate::mir::low::TextOp::Len { sink }
            | crate::mir::low::TextOp::Clear { sink }
            | crate::mir::low::TextOp::Finish { sink } => push(sink),
            crate::mir::low::TextOp::AppendInt { sink, value }
            | crate::mir::low::TextOp::AppendFloat { sink, value }
            | crate::mir::low::TextOp::AppendBool { sink, value } => {
                push(sink);
                push(value);
            }
        },
        LowOp::Task(t) => match t {
            crate::mir::low::TaskOp::ReadyValue { value } => push(value),
            crate::mir::low::TaskOp::Poll { task } => push(task),
            crate::mir::low::TaskOp::FrameLoad { frame, slot, .. } => {
                push(frame);
                push(slot);
            }
            crate::mir::low::TaskOp::FrameStore {
                frame, slot, value, ..
            } => {
                push(frame);
                push(slot);
                push(value);
            }
        },
        LowOp::Call { callee, args, .. } => {
            match callee {
                LowCallee::Closure(c) => push(c),
                LowCallee::Virtual { receiver, .. } => push(receiver),
                LowCallee::Direct(_) | LowCallee::Runtime(_) => {}
            }
            for a in args {
                push(a);
            }
        }
        LowOp::ArcRelease { value, .. }
        | LowOp::Print { value, .. }
        | LowOp::StringFrom { value, .. } => push(value),
        LowOp::StringConcat { left, right } => {
            push(left);
            push(right);
        }
        LowOp::FunctionAddress(_)
        | LowOp::StackSlotAddr { .. }
        | LowOp::ReleaseStackSlot { .. }
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_) => {}
    }
}

/// Backward value liveness: returns `live_out[block_idx][inst_idx]` = set of `LowValueId`s
/// live strictly *after* instruction `inst_idx` in `block_idx`.
fn compute_live_out(
    func: &LowFunction,
    id_to_idx: &HashMap<BlockId, usize>,
) -> Vec<Vec<HashSet<LowValueId>>> {
    let n = func.blocks.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, b) in func.blocks.iter().enumerate() {
        match b.terminator {
            LowTerminator::Goto(t) => {
                if let Some(&ti) = id_to_idx.get(&t) {
                    succs[i].push(ti);
                }
            }
            LowTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                if let Some(&ti) = id_to_idx.get(&then_block) {
                    succs[i].push(ti);
                }
                if let Some(&ei) = id_to_idx.get(&else_block) {
                    succs[i].push(ei);
                }
            }
            LowTerminator::Return(_) | LowTerminator::ReturnVoid => {}
        }
    }

    // Incoming phi uses attributed to the end of each predecessor block.
    let mut phi_edge_uses: Vec<HashSet<LowValueId>> = vec![HashSet::new(); n];
    let mut block_param_defs: Vec<HashSet<LowValueId>> = vec![HashSet::new(); n];
    for (bi, b) in func.blocks.iter().enumerate() {
        for bp in &b.params {
            block_param_defs[bi].insert(bp.value);
            for (pred_id, op) in &bp.incoming {
                if let (Some(&pi), LowOperandKind::Value(v)) = (id_to_idx.get(pred_id), &op.kind) {
                    phi_edge_uses[pi].insert(*v);
                }
            }
        }
    }

    let mut live_in: Vec<HashSet<LowValueId>> = vec![HashSet::new(); n];
    let mut live_out_blk: Vec<HashSet<LowValueId>> = vec![HashSet::new(); n];
    let mut inst_uses_cache: Vec<Vec<Vec<LowValueId>>> = Vec::with_capacity(n);
    for b in &func.blocks {
        let mut per_blk = Vec::with_capacity(b.instructions.len());
        for inst in &b.instructions {
            let mut u = Vec::new();
            collect_op_uses(&inst.op, &mut u);
            per_blk.push(u);
        }
        inst_uses_cache.push(per_blk);
    }

    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..n).rev() {
            let mut out = phi_edge_uses[bi].clone();
            for &si in &succs[bi] {
                for &v in &live_in[si] {
                    if !block_param_defs[si].contains(&v) {
                        out.insert(v);
                    }
                }
            }
            let mut cur = out.clone();
            match &func.blocks[bi].terminator {
                LowTerminator::Return(op) | LowTerminator::Branch { cond: op, .. } => {
                    if let LowOperandKind::Value(v) = op.kind {
                        cur.insert(v);
                    }
                }
                LowTerminator::ReturnVoid | LowTerminator::Goto(_) => {}
            }
            for ii in (0..func.blocks[bi].instructions.len()).rev() {
                let def = func.blocks[bi].instructions[ii].result;
                cur.remove(&def);
                for &u in &inst_uses_cache[bi][ii] {
                    cur.insert(u);
                }
            }
            if out != live_out_blk[bi] || cur != live_in[bi] {
                live_out_blk[bi] = out;
                live_in[bi] = cur;
                changed = true;
            }
        }
    }

    let mut per_inst: Vec<Vec<HashSet<LowValueId>>> = Vec::with_capacity(n);
    for bi in 0..n {
        let m = func.blocks[bi].instructions.len();
        let mut outs = vec![HashSet::new(); m];
        let mut cur = live_out_blk[bi].clone();
        match &func.blocks[bi].terminator {
            LowTerminator::Return(op) | LowTerminator::Branch { cond: op, .. } => {
                if let LowOperandKind::Value(v) = op.kind {
                    cur.insert(v);
                }
            }
            LowTerminator::ReturnVoid | LowTerminator::Goto(_) => {}
        }
        for ii in (0..m).rev() {
            outs[ii] = cur.clone();
            let def = func.blocks[bi].instructions[ii].result;
            cur.remove(&def);
            for &u in &inst_uses_cache[bi][ii] {
                cur.insert(u);
            }
        }
        per_inst.push(outs);
    }
    per_inst
}

fn aliases_may_overlap(a: LowAliasClass, b: LowAliasClass) -> bool {
    match (a, b) {
        (LowAliasClass::Unknown, _) | (_, LowAliasClass::Unknown) => true,
        (x, y) => x == y,
    }
}

fn kill_paths(state: &mut FlowState, mut pred: impl FnMut(&AnchorPath) -> bool) {
    let mut to_unanchor = Vec::new();
    for (&vid, prov) in state.anchors.iter_mut() {
        if let AnchorProvenance::Anchored(set) = prov {
            set.retain(|p| !pred(p));
            if set.is_empty() {
                to_unanchor.push(vid);
            }
        }
    }
    for vid in to_unanchor {
        state.anchors.remove(&vid);
    }
}

fn kill_root(state: &mut FlowState, canon: &HashMap<LowValueId, LowValueId>, root_vid: LowValueId) {
    state.pending_retains.remove(&root_vid);
    // If `root_vid` holds its own separate `+1` handle (`distinct_handle == true` on an anchor),
    // releasing `root_vid` drops ONLY `root_vid`'s handle and does NOT drop `canon[root_vid]`.
    let has_distinct_own_handle = matches!(
        state.anchors.get(&root_vid),
        Some(AnchorProvenance::Anchored(set)) if set.iter().any(|p| p.distinct_handle)
    );
    if has_distinct_own_handle {
        kill_paths(state, |p| p.root == root_vid);
    } else {
        let target_canon = canon.get(&root_vid).copied().unwrap_or(root_vid);
        state.pending_retains.remove(&target_canon);
        kill_paths(state, |p| {
            p.root == root_vid || canon.get(&p.root).copied().unwrap_or(p.root) == target_canon
        });
    }
}

fn kill_all_nonempty_deps(state: &mut FlowState) {
    kill_paths(state, |p| !p.deps.is_empty());
}

fn kill_list_dep(state: &mut FlowState) {
    kill_paths(state, |p| p.deps.contains(&AnchorDep::ListElement));
}

fn kill_obj_field_offset(state: &mut FlowState, off_opt: Option<i64>) {
    kill_paths(state, |p| {
        p.deps.iter().any(|d| match (d, off_opt) {
            (AnchorDep::ObjFieldOffset(o), Some(k)) => *o == k,
            (AnchorDep::ObjFieldOffset(_), None) => true,
            (AnchorDep::AnyObjField | AnchorDep::FieldAlias(_), _) => true,
            (AnchorDep::ListElement, _) => false,
        })
    });
}

fn kill_field_alias(state: &mut FlowState, alias: LowAliasClass) {
    kill_paths(state, |p| {
        p.deps.iter().any(|d| match d {
            AnchorDep::FieldAlias(a) => aliases_may_overlap(*a, alias),
            AnchorDep::AnyObjField => true,
            AnchorDep::ObjFieldOffset(_) => {
                matches!(alias, LowAliasClass::Unknown | LowAliasClass::ContainerData(_))
            }
            AnchorDep::ListElement => false,
        })
    });
}

fn is_scalar_typed_list_operand(func: &LowFunction, op: &LowOperand) -> bool {
    let Some(vid) = operand_value(op) else {
        return false;
    };
    let Some(ty) = func.source_value_types.get(vid as usize) else {
        return false;
    };
    match ty.non_null() {
        TyKind::List(elem) => matches!(
            elem.as_ref(),
            TyKind::Int64 | TyKind::Float64 | TyKind::Bool
        ),
        _ => false,
    }
}

/// Derive the post-load `AnchorProvenance` for loading an element/field from `base_op` with
/// memory dependency `dep`. `load_retains` is `true` when the load itself returns a retained
/// `+1` owning handle (e.g., `talqor_intrinsic_obj_load_ptr`, `talqor_intrinsic_typed_list_load_ptr`).
fn derive_load_provenance(
    func: &LowFunction,
    ptr_offset_derived: &HashSet<LowValueId>,
    state: &FlowState,
    base_op: &LowOperand,
    dep: AnchorDep,
    load_retains: bool,
) -> AnchorProvenance {
    let Some(base_vid) = operand_value(base_op) else {
        return AnchorProvenance::Unanchored;
    };
    let mut paths = BTreeSet::new();
    // 1. Direct root: `base_vid` itself is an owning strong root (not an unretained borrowed
    //    heap/list load whose `deps` are non-empty and `distinct_handle` is `false` on every
    //    known anchor; move-copies with `deps.is_empty()`, e.g. `roots = Copy(alloc)`, remain
    //    valid owning roots!).
    let base_is_unretained_borrow = matches!(
        state.anchors.get(&base_vid),
        Some(AnchorProvenance::Anchored(existing))
            if !existing.is_empty()
                && existing
                    .iter()
                    .all(|a| !a.distinct_handle && !a.deps.is_empty())
    );
    if !base_is_unretained_borrow && is_valid_anchor_root(func, ptr_offset_derived, base_vid) {
        let mut deps = BTreeSet::new();
        deps.insert(dep);
        paths.insert(AnchorPath {
            root: base_vid,
            deps,
            distinct_handle: load_retains,
        });
    }
    // 2. Transitive inheritance from `base_vid`'s existing anchors (depth k).
    if let Some(AnchorProvenance::Anchored(existing)) = state.anchors.get(&base_vid) {
        for a in existing {
            let mut deps = a.deps.clone();
            deps.insert(dep);
            if deps.len() <= MAX_DEPS_PER_PATH {
                paths.insert(AnchorPath {
                    root: a.root,
                    deps,
                    distinct_handle: load_retains,
                });
            }
        }
    }
    if paths.is_empty() {
        AnchorProvenance::Unanchored
    } else {
        while paths.len() > MAX_ANCHOR_PATHS_PER_VALUE {
            paths.pop_last();
        }
        AnchorProvenance::Anchored(paths)
    }
}

fn mark_value_retained(state: &mut FlowState, vid: LowValueId) {
    if let Some(AnchorProvenance::Anchored(set)) = state.anchors.get_mut(&vid) {
        let upgraded: BTreeSet<AnchorPath> = set
            .iter()
            .map(|p| AnchorPath {
                root: p.root,
                deps: p.deps.clone(),
                distinct_handle: true,
            })
            .collect();
        *set = upgraded;
    }
}

fn is_direct_callee_readonly(
    name: &str,
    call_abis: Option<&ModuleCallAbiMap>,
) -> bool {
    let Some(summary) = call_abis.and_then(|m| m.get(name)) else {
        return false;
    };
    // Only consider direct callees readonly when every parameter access is None/Read
    // AND the precise field-write summary records zero field or list writes.
    summary.field_writes.precise
        && !summary.field_writes.writes_unknown_obj_field
        && !summary.field_writes.writes_list_data
        && !summary.field_writes.writes_list_len_or_ptr
        && summary.field_writes.obj_field_bits == 0
        && summary.param_access.iter().all(|a| {
            matches!(
                a,
                crate::mir::low::ArgumentAccess::None | crate::mir::low::ArgumentAccess::Read
            )
        })
}

fn transfer_instruction(
    func: &LowFunction,
    call_abis: Option<&ModuleCallAbiMap>,
    ptr_offset_derived: &HashSet<LowValueId>,
    canon: &HashMap<LowValueId, LowValueId>,
    state: &mut FlowState,
    inst: &crate::mir::low::LowInstruction,
) {
    // Handle explicit ARC releases first (kill any anchor whose root is dropped here).
    if let Some((_tag, rel_op)) = extract_arc_release_site(&inst.op) {
        if let Some(rv) = operand_value(rel_op) {
            kill_root(state, canon, rv);
        }
        return;
    }

    match &inst.op {
        LowOp::Copy(src_op) => {
            let dst = inst.result;
            match src_op.kind {
                LowOperandKind::ConstInt(0) => {
                    state.anchors.insert(dst, AnchorProvenance::NullOrTop);
                }
                LowOperandKind::Value(src) => {
                    if is_zero_init_value(func, src) {
                        state.anchors.insert(dst, AnchorProvenance::NullOrTop);
                        return;
                    }
                    // Consume one pending pre-copy `talqor_arc_retain(tag, src)` if present.
                    let had_pending_retain =
                        if let Some(cnt) = state.pending_retains.get_mut(&src) {
                            if *cnt > 0 {
                                *cnt -= 1;
                                if *cnt == 0 {
                                    state.pending_retains.remove(&src);
                                }
                                true
                            } else {
                                false
                            }
                        } else {
                            false
                        };
                    let mut paths = BTreeSet::new();
                    if is_valid_anchor_root(func, ptr_offset_derived, src) {
                        paths.insert(AnchorPath {
                            root: src,
                            deps: BTreeSet::new(),
                            distinct_handle: had_pending_retain,
                        });
                    }
                    if let Some(AnchorProvenance::Anchored(existing)) = state.anchors.get(&src) {
                        for a in existing {
                            paths.insert(AnchorPath {
                                root: a.root,
                                deps: a.deps.clone(),
                                distinct_handle: a.distinct_handle || had_pending_retain,
                            });
                        }
                    }
                    if paths.is_empty() {
                        if matches!(state.anchors.get(&src), Some(AnchorProvenance::NullOrTop)) {
                            state.anchors.insert(dst, AnchorProvenance::NullOrTop);
                        } else {
                            state.anchors.remove(&dst);
                        }
                    } else {
                        while paths.len() > MAX_ANCHOR_PATHS_PER_VALUE {
                            paths.pop_last();
                        }
                        state.anchors.insert(dst, AnchorProvenance::Anchored(paths));
                    }
                }
                _ => {
                    state.anchors.remove(&dst);
                }
            }
        }

        LowOp::ListGetChecked { list, .. } | LowOp::ListLoadUnchecked { list, .. } => {
            let dst = inst.result;
            let prov = derive_load_provenance(
                func,
                ptr_offset_derived,
                state,
                list,
                AnchorDep::ListElement,
                false,
            );
            match prov {
                AnchorProvenance::Unanchored => {
                    state.anchors.remove(&dst);
                }
                other => {
                    state.anchors.insert(dst, other);
                }
            }
        }

        LowOp::Load {
            address,
            loaded_ty,
            alias,
            ..
        } => {
            let dst = inst.result;
            if is_strong_owning_ptr_ty(*loaded_ty) {
                let prov = derive_load_provenance(
                    func,
                    ptr_offset_derived,
                    state,
                    address,
                    AnchorDep::FieldAlias(*alias),
                    false,
                );
                match prov {
                    AnchorProvenance::Unanchored => {
                        state.anchors.remove(&dst);
                    }
                    other => {
                        state.anchors.insert(dst, other);
                    }
                }
            } else {
                state.anchors.remove(&dst);
            }
        }

        LowOp::Store { alias, .. } => {
            kill_field_alias(state, *alias);
        }

        LowOp::BufferPushUnchecked { .. } => {
            kill_list_dep(state);
        }

        LowOp::ReleaseStackSlot { .. } => {
            // Stack struct cleanup can release embedded object/list references.
            kill_all_nonempty_deps(state);
        }

        LowOp::Task(crate::mir::low::TaskOp::FrameStore { alias, .. }) => {
            kill_field_alias(state, *alias);
        }

        LowOp::Call { callee, args, abi } => {
            // Consuming argument transfers drop the caller's handle to that root.
            for (i, arg) in args.iter().enumerate() {
                if matches!(
                    abi.param_ownership.get(i).copied(),
                    Some(ParamOwnership::Move | ParamOwnership::MoveUnique)
                ) {
                    if let Some(av) = operand_value(arg) {
                        kill_root(state, canon, av);
                    }
                }
            }

            match callee {
                LowCallee::Runtime(name) => match name.as_str() {
                    // Explicit ARC retain:
                    // 1) Records a pending `+1` retain on `rv` for a subsequent `dst = Copy(rv)`
                    //    (Talqor's `retain(a); release(old_b); b = Copy(a)` lowering), AND
                    // 2) Upgrades any already-materialized copy/load anchor on `rv` to
                    //    `distinct_handle = true`.
                    "talqor_arc_retain" => {
                        if let Some(rv) = args.get(1).and_then(operand_value) {
                            let entry = state.pending_retains.entry(rv).or_insert(0);
                            *entry = entry.saturating_add(1).min(4);
                            mark_value_retained(state, rv);
                            let rv_canon = canon.get(&rv).copied().unwrap_or(rv);
                            let matching: Vec<LowValueId> = state
                                .anchors
                                .iter()
                                .filter_map(|(&k, prov)| match prov {
                                    AnchorProvenance::Anchored(set)
                                        if set.iter().any(|p| {
                                            p.deps.is_empty()
                                                && (p.root == rv
                                                    || canon.get(&p.root).copied().unwrap_or(p.root)
                                                        == rv_canon)
                                        }) =>
                                    {
                                        Some(k)
                                    }
                                    _ => None,
                                })
                                .collect();
                            for k in matching {
                                mark_value_retained(state, k);
                            }
                        }
                    }

                    // J2: Retained pointer load from fixed-layout object field.
                    "talqor_intrinsic_obj_load_ptr" => {
                        if let Some(base_op) = args.first() {
                            let dst = inst.result;
                            let dep = match args.get(1).and_then(const_int) {
                                Some(off) => AnchorDep::ObjFieldOffset(off),
                                None => AnchorDep::AnyObjField,
                            };
                            let prov = derive_load_provenance(
                                func,
                                ptr_offset_derived,
                                state,
                                base_op,
                                dep,
                                true,
                            );
                            match prov {
                                AnchorProvenance::Unanchored => {
                                    state.anchors.remove(&dst);
                                }
                                other => {
                                    state.anchors.insert(dst, other);
                                }
                            }
                        }
                    }

                    // J2: Retained dynamic object field load.
                    "talqor_obj_get" => {
                        if let Some(base_op) = args.first() {
                            let dst = inst.result;
                            let prov = derive_load_provenance(
                                func,
                                ptr_offset_derived,
                                state,
                                base_op,
                                AnchorDep::AnyObjField,
                                true,
                            );
                            match prov {
                                AnchorProvenance::Unanchored => {
                                    state.anchors.remove(&dst);
                                }
                                other => {
                                    state.anchors.insert(dst, other);
                                }
                            }
                        }
                    }

                    // J2: Retained pointer load from typed or dynamic list.
                    "talqor_intrinsic_typed_list_load_ptr" | "talqor_list_get_data" => {
                        if let Some(list_op) = args.first() {
                            let dst = inst.result;
                            let is_ptr_res = func
                                .values
                                .get(dst as usize)
                                .is_some_and(|v| is_strong_owning_ptr_ty(v.ty));
                            if is_ptr_res || name == "talqor_intrinsic_typed_list_load_ptr" {
                                let prov = derive_load_provenance(
                                    func,
                                    ptr_offset_derived,
                                    state,
                                    list_op,
                                    AnchorDep::ListElement,
                                    true,
                                );
                                match prov {
                                    AnchorProvenance::Unanchored => {
                                        state.anchors.remove(&dst);
                                    }
                                    other => {
                                        state.anchors.insert(dst, other);
                                    }
                                }
                            } else {
                                state.anchors.remove(&dst);
                            }
                        }
                    }

                    // Object field pointer store: kill matching field offset AND consume moved val.
                    "talqor_intrinsic_obj_store_ptr" => {
                        let off_opt = args.get(1).and_then(const_int);
                        kill_obj_field_offset(state, off_opt);
                        let is_move = args
                            .get(4)
                            .and_then(const_int)
                            .is_some_and(|f| (f & runtime::ARC_STORE_FLAG_RETAIN_NEW) == 0);
                        if is_move {
                            if let Some(nv) = args.get(3).and_then(operand_value) {
                                kill_root(state, canon, nv);
                            }
                        }
                    }

                    "talqor_intrinsic_obj_store_any"
                    | "talqor_obj_set"
                    | "talqor_obj_set_tag" => {
                        kill_obj_field_offset(state, None);
                        if name == "talqor_intrinsic_obj_store_any" {
                            let is_move = args
                                .get(4)
                                .and_then(const_int)
                                .is_some_and(|f| (f & runtime::ARC_STORE_FLAG_RETAIN_NEW) == 0);
                            if is_move {
                                if let Some(nv) = args.get(2).and_then(operand_value) {
                                    kill_root(state, canon, nv);
                                }
                            }
                        }
                    }

                    "talqor_intrinsic_mem_store_i64" | "talqor_intrinsic_mem_store_f64" => {
                        let off_opt = args.get(1).and_then(const_int);
                        kill_obj_field_offset(state, off_opt);
                    }

                    // Typed list pointer store: kill ListElement AND consume moved value.
                    "talqor_intrinsic_typed_list_store_ptr" => {
                        kill_list_dep(state);
                        let is_move = args
                            .get(4)
                            .and_then(const_int)
                            .is_some_and(|f| (f & runtime::ARC_STORE_FLAG_RETAIN_NEW) == 0);
                        if is_move {
                            if let Some(nv) = args.get(3).and_then(operand_value) {
                                kill_root(state, canon, nv);
                            }
                        }
                    }

                    "talqor_intrinsic_typed_list_store_i64"
                    | "talqor_intrinsic_typed_list_store_f64" => {
                        if !args
                            .first()
                            .is_some_and(|op| is_scalar_typed_list_operand(func, op))
                        {
                            kill_list_dep(state);
                        }
                    }

                    "talqor_list_set"
                    | "talqor_list_set_f64"
                    | "talqor_list_push"
                    | "talqor_list_push_f64"
                    | "talqor_typed_list_push_i64"
                    | "talqor_typed_list_push_f64"
                    | "talqor_typed_list_push_ptr"
                    | "talqor_append" => {
                        if matches!(
                            name.as_str(),
                            "talqor_typed_list_push_i64" | "talqor_typed_list_push_f64"
                        ) && args
                            .first()
                            .is_some_and(|op| is_scalar_typed_list_operand(func, op))
                        {
                            // Scalar list push cannot mutate pointer list storage.
                        } else {
                            kill_list_dep(state);
                        }
                        if name == "talqor_typed_list_push_ptr" {
                            let is_move = args.get(3).and_then(const_int) == Some(0);
                            if is_move {
                                if let Some(nv) = args.get(2).and_then(operand_value) {
                                    kill_root(state, canon, nv);
                                }
                            }
                        }
                    }

                    // J2 (borrowed passthrough): unretained pointer loads emitted by O2 borrow
                    // demotion; `distinct_handle = false` so they are never filtered themselves
                    // unless explicitly retained, while downstream retained loads still inherit
                    // the underlying owning root.
                    "talqor_intrinsic_mem_load_i64" => {
                        let dst = inst.result;
                        if let Some(base_op) = args.first() {
                            if is_valid_anchor_root(func, ptr_offset_derived, dst) {
                                let dep = match args.get(1).and_then(const_int) {
                                    Some(off) => AnchorDep::ObjFieldOffset(off),
                                    None => AnchorDep::AnyObjField,
                                };
                                let prov = derive_load_provenance(
                                    func,
                                    ptr_offset_derived,
                                    state,
                                    base_op,
                                    dep,
                                    false,
                                );
                                match prov {
                                    AnchorProvenance::Unanchored => {
                                        state.anchors.remove(&dst);
                                    }
                                    other => {
                                        state.anchors.insert(dst, other);
                                    }
                                }
                            } else {
                                state.anchors.remove(&dst);
                            }
                        }
                    }

                    "talqor_intrinsic_typed_list_load_i64" => {
                        let dst = inst.result;
                        if let Some(list_op) = args.first() {
                            if is_valid_anchor_root(func, ptr_offset_derived, dst) {
                                let prov = derive_load_provenance(
                                    func,
                                    ptr_offset_derived,
                                    state,
                                    list_op,
                                    AnchorDep::ListElement,
                                    false,
                                );
                                match prov {
                                    AnchorProvenance::Unanchored => {
                                        state.anchors.remove(&dst);
                                    }
                                    other => {
                                        state.anchors.insert(dst, other);
                                    }
                                }
                            } else {
                                state.anchors.remove(&dst);
                            }
                        }
                    }

                    // Pure / ReadOnly / AllocOnly runtime calls do not mutate existing strong edges.
                    "talqor_obj_alloc_meta" | "talqor_intrinsic_obj_alloc_fixed" => {
                        if inst.ty != LowType::Void {
                            state.anchors.remove(&inst.result);
                        }
                    }

                    other => {
                        let eff = classify_runtime_call(other);
                        if !matches!(
                            eff,
                            RuntimeEffect::Pure | RuntimeEffect::ReadOnly | RuntimeEffect::AllocOnly
                        ) {
                            kill_all_nonempty_deps(state);
                        }
                        if inst.ty != LowType::Void {
                            state.anchors.remove(&inst.result);
                        }
                    }
                },

                LowCallee::Direct(name) => {
                    if !is_direct_callee_readonly(name, call_abis) {
                        kill_all_nonempty_deps(state);
                    }
                    if inst.ty != LowType::Void {
                        state.anchors.remove(&inst.result);
                    }
                }

                LowCallee::Virtual { .. } | LowCallee::Closure(_) => {
                    kill_all_nonempty_deps(state);
                    if inst.ty != LowType::Void {
                        state.anchors.remove(&inst.result);
                    }
                }
            }
        }

        _ => {
            if inst.ty != LowType::Void {
                state.anchors.remove(&inst.result);
            }
        }
    }
}

/// Run the Joisha ISMM 2007 §3.4 conservative live-root filter analysis on `func`.
///
/// Returns `(filtered_sites, stats)` where every `(block_id, inst_idx)` in `filtered_sites`
/// is a verified `LowOp::ArcRelease` or `LowOp::Call(Runtime("talqor_arc_release"))` site on a
/// cycle-capable tag whose decremented value is provably anchored by a distinct, dominating,
/// post-live strong root.
pub fn analyze_br_live_root_filtered_releases(
    func: &LowFunction,
    call_abis: Option<&ModuleCallAbiMap>,
) -> (BTreeSet<(BlockId, usize)>, BrLiveRootFilterStats) {
    let mut filtered = BTreeSet::new();
    let mut stats = BrLiveRootFilterStats::ZERO;
    let n = func.blocks.len();
    if n == 0 {
        return (filtered, stats);
    }

    let id_to_idx: HashMap<BlockId, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let dom = compute_dominators(func);
    let live_out = compute_live_out(func, &id_to_idx);
    let ptr_offset_derived = collect_ptr_offset_derived(func);
    let canon = build_copy_canon_map(func);

    // Collect values explicitly released anywhere in `func` so we never treat a released
    // parameter as permanently live across the entire function.
    let mut released_anywhere: HashSet<LowValueId> = HashSet::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            if let Some((_, rel_op)) = extract_arc_release_site(&inst.op) {
                if let Some(rv) = operand_value(rel_op) {
                    released_anywhere.insert(rv);
                    if let Some(&c) = canon.get(&rv) {
                        released_anywhere.insert(c);
                    }
                }
            }
            if let LowOp::Call { args, abi, .. } = &inst.op {
                for (i, a) in args.iter().enumerate() {
                    if matches!(
                        abi.param_ownership.get(i).copied(),
                        Some(ParamOwnership::Move | ParamOwnership::MoveUnique)
                    ) {
                        if let Some(av) = operand_value(a) {
                            released_anywhere.insert(av);
                            if let Some(&c) = canon.get(&av) {
                                released_anywhere.insert(c);
                            }
                        }
                    }
                }
            }
        }
    }

    let is_unreleased_borrowed_param = |vid: LowValueId| -> bool {
        let Some(val) = func.values.get(vid as usize) else {
            return false;
        };
        let LowValueDefinition::Parameter { index } = val.definition else {
            return false;
        };
        func.signature.param_ownership.get(index).copied() == Some(ParamOwnership::Borrowed)
            && !released_anywhere.contains(&vid)
    };

    // Forward fixed-point dataflow over block entry/exit FlowStates.
    let mut block_out: Vec<Option<FlowState>> = vec![None; n];
    let mut block_in: Vec<FlowState> = vec![FlowState::default(); n];

    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, b) in func.blocks.iter().enumerate() {
        match b.terminator {
            LowTerminator::Goto(t) => {
                if let Some(&ti) = id_to_idx.get(&t) {
                    preds[ti].push(i);
                }
            }
            LowTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                if let Some(&ti) = id_to_idx.get(&then_block) {
                    preds[ti].push(i);
                }
                if let Some(&ei) = id_to_idx.get(&else_block) {
                    preds[ei].push(i);
                }
            }
            LowTerminator::Return(_) | LowTerminator::ReturnVoid => {}
        }
    }

    let mut changed = true;
    let mut iter_count = 0usize;
    let max_iters = (n * 8).max(32);
    while changed && iter_count < max_iters {
        changed = false;
        iter_count += 1;
        for bi in 0..n {
            // Merge predecessor exit states.
            let mut in_state = if bi == 0 {
                FlowState::default()
            } else {
                let mut merged: Option<FlowState> = None;
                for &pi in &preds[bi] {
                    let Some(ref ps) = block_out[pi] else {
                        continue;
                    };
                    merged = Some(match merged {
                        None => ps.clone(),
                        Some(acc) => join_flow_states(&acc, ps),
                    });
                }
                match merged {
                    Some(s) => s,
                    None => continue, // Unreachable block.
                }
            };

            // Evaluate `LowBlockParam` phi joins from predecessor exit states.
            for bp in &func.blocks[bi].params {
                let mut joined: Option<AnchorProvenance> = None;
                for (pred_id, op) in &bp.incoming {
                    let Some(&pi) = id_to_idx.get(pred_id) else {
                        continue;
                    };
                    let Some(ref ps) = block_out[pi] else {
                        continue;
                    };
                    let edge_prov = match op.kind {
                        LowOperandKind::ConstInt(0) => AnchorProvenance::NullOrTop,
                        LowOperandKind::Value(v) => {
                            if is_zero_init_value(func, v) {
                                AnchorProvenance::NullOrTop
                            } else {
                                ps.anchors
                                    .get(&v)
                                    .cloned()
                                    .unwrap_or(AnchorProvenance::Unanchored)
                            }
                        }
                        _ => AnchorProvenance::Unanchored,
                    };
                    joined = Some(match joined {
                        None => edge_prov,
                        Some(acc) => acc.join(&edge_prov),
                    });
                }
                match joined {
                    Some(AnchorProvenance::Unanchored) | None => {
                        in_state.anchors.remove(&bp.value);
                    }
                    Some(other) => {
                        in_state.anchors.insert(bp.value, other);
                    }
                }
            }

            let mut cur = in_state.clone();
            for inst in &func.blocks[bi].instructions {
                transfer_instruction(
                    func,
                    call_abis,
                    &ptr_offset_derived,
                    &canon,
                    &mut cur,
                    inst,
                );
            }

            if block_out[bi].as_ref() != Some(&cur) || block_in[bi] != in_state {
                block_in[bi] = in_state;
                block_out[bi] = Some(cur);
                changed = true;
            }
        }
    }

    // Final pass: evaluate each release site strictly using converged `state_before`.
    for bi in 0..n {
        if block_out[bi].is_none() {
            continue;
        }
        let mut cur = block_in[bi].clone();
        let blk_id = func.blocks[bi].id;
        for (ii, inst) in func.blocks[bi].instructions.iter().enumerate() {
            if let Some((tag, rel_op)) = extract_arc_release_site(&inst.op) {
                if is_cycle_capable_arc_tag(tag) {
                    if let Some(vid) = operand_value(rel_op) {
                        stats.candidate_releases = stats.candidate_releases.saturating_add(1);
                        if let Some(AnchorProvenance::Anchored(paths)) = cur.anchors.get(&vid) {
                            let valid_anchor = paths.iter().find(|a| {
                                let root_canon = canon.get(&a.root).copied().unwrap_or(a.root);
                                a.distinct_handle
                                    && a.root != vid
                                    && is_valid_anchor_root(func, &ptr_offset_derived, a.root)
                                    && value_dominates_inst(func, &id_to_idx, &dom, a.root, bi, ii)
                                    && (is_unreleased_borrowed_param(a.root)
                                        || is_unreleased_borrowed_param(root_canon)
                                        || live_out[bi][ii].contains(&a.root))
                            });
                            if let Some(anchor) = valid_anchor {
                                filtered.insert((blk_id, ii));
                                stats.filtered_releases = stats.filtered_releases.saturating_add(1);
                                if anchor.deps.is_empty() {
                                    stats.filtered_j1_copy =
                                        stats.filtered_j1_copy.saturating_add(1);
                                } else {
                                    stats.filtered_j2_field_or_list =
                                        stats.filtered_j2_field_or_list.saturating_add(1);
                                }
                            }
                        }
                    }
                }
            }

            transfer_instruction(
                func,
                call_abis,
                &ptr_offset_derived,
                &canon,
                &mut cur,
                inst,
            );
        }
    }

    (filtered, stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::HirLowering;
    use crate::mir::low::low_prepare::{
        apply_br_live_root_filter, prepare_low_module, LowPrepareOptions,
    };
    use crate::mir::opt::{optimize_module, OptLevel, OptimizeOptions};
    use crate::mir::MirBuilder;

    fn lower_and_filter(source: &str) -> (crate::mir::low::LowModule, BrLiveRootFilterStats) {
        let (tokens, mut diag) = crate::lexer::Lexer::new(source).tokenize();
        assert!(!diag.has_errors(), "lex errors: {:?}", diag.diagnostics);
        let mut parser = crate::parser::Parser::new(source, tokens, &mut diag);
        let ast = parser.parse_program();
        assert!(!diag.has_errors(), "parse errors: {:?}", diag.diagnostics);
        let hir = HirLowering::new()
            .lower(&ast)
            .unwrap_or_else(|d| panic!("HIR errors: {:?}", d.diagnostics));
        let mut mir = MirBuilder::lower_module(&hir);
        let report = optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2))
            .expect("MIR optimize must succeed");
        let mut low_mod = prepare_low_module(
            &mir,
            Some(&report.call_abis),
            None,
            LowPrepareOptions::default(),
        )
        .expect("prepare_low_module must succeed");
        let stats = apply_br_live_root_filter(&mut low_mod, Some(&report.call_abis))
            .expect("apply_br_live_root_filter + verify must succeed");
        (low_mod, stats)
    }

    #[test]
    fn j2_unmutated_inring_cursor_loop_is_filtered() {
        // Mirror `rq7_control_inring_decref.tq`: `roots` is populated/mutated earlier in the
        // same function (so O2 borrow-demotion keeps owning retains/releases on `cur`), then
        // a mutation-free in-ring sweep loop traverses `roots[slot]` -> `cur.next`.
        let src = r#"
class RingNode {
    id: int = 0
    next: RingNode? = none
}

fn build_and_walk(n: int) -> int {
    let roots: list[RingNode?] = [none; 4]
    let k = 0
    while k < 4 {
        let a = RingNode()
        a.id = k + 1
        a.next = a
        roots[k] = a
        k += 1
    }

    let acc = 0
    let cur: RingNode? = none
    let i = 0
    while i < n {
        cur = roots[i % 4]
        let hop = 0
        while hop < 4 {
            if cur != none {
                acc += cur.id
                cur = cur.next
            }
            hop += 1
        }
        i += 1
    }
    cur = none
    roots = []
    return acc
}

fn main() {
    let _ = build_and_walk(8)
}
main()
"#;
        let (low_mod, stats) = lower_and_filter(src);
        let walk = low_mod
            .functions
            .iter()
            .find(|f| f.name == "build_and_walk")
            .expect("missing build_and_walk");
        if walk.br_live_root_filtered_releases.is_empty() {
            eprintln!("=== build_and_walk LowMIR dump ===");
            eprintln!("sig: {:?}", walk.signature);
            for b in &walk.blocks {
                eprintln!("b{}: params={:?}", b.id, b.params);
                for (i, inst) in b.instructions.iter().enumerate() {
                    eprintln!("  [{i}] v{}:{:?} = {:?}", inst.result, inst.ty, inst.op);
                }
                eprintln!("  term: {:?}", b.terminator);
            }
        }
        assert!(
            !walk.br_live_root_filtered_releases.is_empty(),
            "build_and_walk read-only cursor loop must have filtered releases; stats={stats:?}"
        );
        assert!(
            stats.filtered_j2_field_or_list > 0,
            "expected J2 field/list filtered releases, got {stats:?}"
        );
    }

    #[test]
    fn j1_duplicate_local_root_copy_is_filtered() {
        // `a` is conditionally overwritten BEFORE `b = a` (preventing borrow-demotion of `b`),
        // then `b` is dropped via `b = none` while `a` stays strictly live afterward.
        let src = r#"
class RingNode {
    id: int = 0
    next: RingNode? = none
}

fn dup_root_read(flag: int) -> int {
    let a = RingNode()
    a.id = 7
    if flag != 0 {
        a = RingNode()
        a.id = 9
    }
    let b: RingNode? = none
    let i = 0
    let sum = 0
    while i < 3 {
        b = a
        if b != none {
            sum += b.id
        }
        b = none
        i += 1
    }
    return sum + a.id
}

fn main() {
    let _ = dup_root_read(1)
}
main()
"#;
        let (low_mod, stats) = lower_and_filter(src);
        let f = low_mod
            .functions
            .iter()
            .find(|f| f.name == "dup_root_read")
            .expect("missing dup_root_read");
        if f.br_live_root_filtered_releases.is_empty() {
            eprintln!("=== dup_root_read LowMIR dump ===");
            for b in &f.blocks {
                eprintln!("b{}: params={:?}", b.id, b.params);
                for (i, inst) in b.instructions.iter().enumerate() {
                    eprintln!("  [{i}] v{}:{:?} = {:?}", inst.result, inst.ty, inst.op);
                }
                eprintln!("  term: {:?}", b.terminator);
            }
        }
        assert!(
            !f.br_live_root_filtered_releases.is_empty(),
            "dup_root_read duplicate copy release must be filtered; stats={stats:?}"
        );
        assert!(
            stats.filtered_j1_copy > 0,
            "expected J1 copy filtered release, got {stats:?}"
        );
    }

    #[test]
    fn negative_field_overwrite_kills_anchor() {
        let src = r#"
class Node {
    next: Node? = none
}

fn sever_edge(a: Node) {
    let old = a.next
    a.next = none
    // Dropping `old` after severing `a.next` MUST NOT be filtered!
    let _ = old
}

fn main() {
    let n = Node()
    n.next = n
    sever_edge(n)
}
main()
"#;
        let (low_mod, _stats) = lower_and_filter(src);
        let sever = low_mod
            .functions
            .iter()
            .find(|f| f.name == "sever_edge")
            .expect("missing sever_edge");
        assert!(
            sever.br_live_root_filtered_releases.is_empty(),
            "field overwrite MUST kill anchor before releasing old; got {:?}",
            sever.br_live_root_filtered_releases
        );
    }

    #[test]
    fn negative_list_overwrite_kills_anchor() {
        let src = r#"
class Node {
    next: Node? = none
}

fn sever_list_elem(xs: list[Node?]) {
    let old = xs[0]
    xs[0] = none
    // Dropping `old` after mutating `xs[0]` MUST NOT be filtered!
    let _ = old
}

fn main() {
    let xs: list[Node?] = [none; 1]
    sever_list_elem(xs)
}
main()
"#;
        let (low_mod, _stats) = lower_and_filter(src);
        let sever = low_mod
            .functions
            .iter()
            .find(|f| f.name == "sever_list_elem")
            .expect("missing sever_list_elem");
        assert!(
            sever.br_live_root_filtered_releases.is_empty(),
            "list mutation MUST kill anchor before releasing old; got {:?}",
            sever.br_live_root_filtered_releases
        );
    }

    #[test]
    fn negative_mutating_call_kills_anchor() {
        let src = r#"
class Node {
    next: Node? = none
}

fn mutate_node(n: Node) {
    n.next = none
}

fn load_then_mutate_call(a: Node) {
    let old = a.next
    mutate_node(a)
    let _ = old
}

fn main() {
    let a = Node()
    a.next = a
    load_then_mutate_call(a)
}
main()
"#;
        let (low_mod, _stats) = lower_and_filter(src);
        let f = low_mod
            .functions
            .iter()
            .find(|f| f.name == "load_then_mutate_call")
            .expect("missing load_then_mutate_call");
        assert!(
            f.br_live_root_filtered_releases.is_empty(),
            "mutating callee MUST kill anchor before releasing old; got {:?}",
            f.br_live_root_filtered_releases
        );
    }

    #[test]
    fn negative_last_root_drop_never_filtered() {
        let src = r#"
class Node {
    next: Node? = none
}

fn drop_sole_cycle() {
    let a = Node()
    a.next = a
    // Returning drops the last external root `a`: MUST NOT be filtered!
}

fn main() {
    drop_sole_cycle()
}
main()
"#;
        let (low_mod, _stats) = lower_and_filter(src);
        let f = low_mod
            .functions
            .iter()
            .find(|f| f.name == "drop_sole_cycle")
            .expect("missing drop_sole_cycle");
        assert!(
            f.br_live_root_filtered_releases.is_empty(),
            "last-root drop MUST NEVER be filtered; got {:?}",
            f.br_live_root_filtered_releases
        );
    }
}
