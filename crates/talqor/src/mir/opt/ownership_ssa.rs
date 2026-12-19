//! Unified flow-sensitive `O_bot x R_bot` ownership & reachability analysis for MidMIR.
//!
//! Implements ADR 0014 §1.2–1.3:
//! - Finite height-6 ownership lattice `O_bot`:
//!   `Bottom < {Fresh < UniqueOwned < Owned, Immortal} < Shared < Borrowed < Consumed`
//!   with `Immortal ⊔ x = Shared` strictly scoped to `TAG_STRING` (`TyKind::String`);
//!   for non-string types, `Immortal ⊔ x = Borrowed`.
//! - Finite height-3 reachability lattice `R_bot` (`ReachabilityState` from `type_scc.rs`).
//! - Flow-sensitive per-`MidEffectId` ownership map `effect_states` with `AliasGroupId`
//!   tracking and true CFG backward liveness (covering `Branch.cond`, `Return`, loops,
//!   and successor `MidBlockParam` incoming edges).
//! - Branch-local `talqor_arc_retain` (never leaks ownership across sibling branches),
//!   `ZeroInit -> Leaf`, heap loads -> `Shared`, `talqor_task_get_{local_ptr,awaiting}`
//!   -> `Borrowed`, `Fresh -> UniqueOwned` demotion on in-place `Write`/`ReadWrite` calls
//!   and receiver writes, `weak_downgrade` / `obj_store_weak` / `weak_store` -> `Shared`,
//!   and `TAG_UNKNOWN_ANY_CONSUME` / `ARC_STORE_FLAG_RETAIN_NEW == 0` consumption.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::hir::TyKind;
use crate::mir::low::{FunctionCallAbiSummary, ParamOwnership};
use crate::mir::mid::{
    MidEffectId, MidFunction, MidMemoryOp, MidOperand, MidOperandKind, MidRValue, MidTerminator,
    MidValueDefinition, MidValueId,
};
use crate::mir::{BlockId, MirTypeLayout};
use crate::runtime::{ARC_STORE_FLAG_RETAIN_NEW, TAG_UNKNOWN_ANY_CONSUME};

use super::call_summary::{ArgSet, CallSummary};
use super::type_scc::{compute_type_sccs, ReachabilityState, TypeSccGraph};

/// Conservative stack alias-root equivalence class (linking `Use`/`Copy` views).
pub type AliasGroupId = u32;

/// Height-6 ownership lattice `O_bot` (ADR 0014 §1.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OwnershipState {
    /// Unreachable or unvisited CFG edge (`⊥`).
    Bottom,
    /// Newly allocated or `returns_fresh` `+1` handle (`rc == 1`, `in_deg_heap == 0`,
    /// `has_weak == 0`, unescaped and unmutated).
    Fresh,
    /// Exclusive `+1` handle (`rc == 1`, `in_deg_heap == 0`, `has_weak == 0`).
    UniqueOwned,
    /// Stack-confined `+1` handle (`in_deg_heap == 0`, `has_weak == 0`, `rc >= 1`).
    Owned,
    /// General `+1` handle (may be heap-escaped, aliased, or weak-referenced).
    Shared,
    /// Static immutable allocation (`retain`/`release` are no-ops; `TAG_STRING`).
    Immortal,
    /// Non-owning `+0` view; MUST NOT be released, moved, or treated as `in_deg_heap == 0`.
    Borrowed,
    /// Ownership transferred or released (`⊤`); all subsequent uses are forbidden.
    Consumed,
}

impl OwnershipState {
    /// Commutative, associative, idempotent least upper bound `join_O`.
    ///
    /// `Immortal ⊔ x = Shared` (for `x in {Fresh, UniqueOwned, Owned}`) is strictly
    /// permitted only when `is_string == true` (`TAG_STRING`); otherwise `Borrowed`.
    pub const fn join_for_ty(self, other: Self, is_string: bool) -> Self {
        use OwnershipState::*;
        match (self, other) {
            (Bottom, x) | (x, Bottom) => x,
            (Consumed, _) | (_, Consumed) => Consumed,
            (Borrowed, _) | (_, Borrowed) => Borrowed,
            (Immortal, Immortal) => Immortal,
            (Immortal, Fresh | UniqueOwned | Owned | Shared)
            | (Fresh | UniqueOwned | Owned | Shared, Immortal) => {
                if is_string {
                    Shared
                } else {
                    Borrowed
                }
            }
            (Shared, _) | (_, Shared) => Shared,
            (Owned, _) | (_, Owned) => Owned,
            (UniqueOwned, _) | (_, UniqueOwned) => UniqueOwned,
            (Fresh, Fresh) => Fresh,
        }
    }

    /// Conservative least upper bound without a `TAG_STRING` witness.
    pub const fn join(self, other: Self) -> Self {
        self.join_for_ty(other, false)
    }

    pub const fn is_owning(self) -> bool {
        matches!(self, Self::Fresh | Self::UniqueOwned | Self::Owned | Self::Shared)
    }

    pub const fn is_unique(self) -> bool {
        matches!(self, Self::Fresh | Self::UniqueOwned)
    }
}

/// Summary ownership & reachability fact for a single tracked `MidValueId`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnershipValueFact {
    pub value: MidValueId,
    pub state: OwnershipState,
    pub reach: ReachabilityState,
    pub alias_group: AliasGroupId,
    pub consumed_at: Option<(u32, usize)>,
    pub escapes: bool,
    pub immortal_candidate: bool,
}

/// Result of unified flow-sensitive ownership & reachability analysis on a `MidFunction`.
#[derive(Debug, Clone, Default)]
pub struct OwnershipSsa {
    pub facts: HashMap<MidValueId, OwnershipValueFact>,
    /// Flow-sensitive ownership state map indexed by `MidEffectId`.
    /// Missing keys default to `OwnershipState::Bottom`.
    pub effect_states: Vec<BTreeMap<MidValueId, OwnershipState>>,
    pub alias_groups: HashMap<MidValueId, AliasGroupId>,
}

impl OwnershipSsa {
    /// Back-compatible single-function analysis wrapper (empty layouts & call summaries).
    pub fn analyze(function: &MidFunction) -> Result<Self, String> {
        let empty_layouts = BTreeMap::new();
        let sccs = compute_type_sccs(&empty_layouts);
        let empty_summaries = BTreeMap::new();
        Self::analyze_with_context(function, &empty_layouts, &sccs, &empty_summaries, None)
    }

    /// Full ADR 0014 §1.2–1.3 analysis with closed-world type SCCs, layouts,
    /// interprocedural call summaries, and optional enclosing `FunctionCallAbiSummary`.
    pub fn analyze_with_context(
        function: &MidFunction,
        type_layouts: &BTreeMap<String, MirTypeLayout>,
        sccs: &TypeSccGraph,
        summaries: &BTreeMap<String, CallSummary>,
        sig_abi: Option<&FunctionCallAbiSummary>,
    ) -> Result<Self, String> {
        let mut analysis = Self {
            facts: HashMap::new(),
            effect_states: vec![BTreeMap::new(); function.effects.len().max(1)],
            alias_groups: HashMap::new(),
        };
        if function.blocks.is_empty() {
            return Ok(analysis);
        }

        // 1. Identify tracked values (heap pointers + `Any`, skipping value `struct`s)
        //    and build order-independent `AliasGroupId` equivalence classes across `Use` copies.
        let mut tracked: HashSet<MidValueId> = HashSet::new();
        let mut is_string_val: HashMap<MidValueId, bool> = HashMap::new();
        let mut reach_map: HashMap<MidValueId, ReachabilityState> = HashMap::new();
        let mut immortal_set: HashSet<MidValueId> = HashSet::new();
        let mut uf_parent: BTreeMap<MidValueId, MidValueId> = BTreeMap::new();

        for val in &function.values {
            if !is_tracked_ty(&val.ty, type_layouts) {
                continue;
            }
            tracked.insert(val.id);
            uf_parent.insert(val.id, val.id);
            is_string_val.insert(val.id, *val.ty.non_null() == TyKind::String);

            let (reach, is_immortal) = match val.definition {
                MidValueDefinition::ZeroInit => (ReachabilityState::Leaf, false),
                MidValueDefinition::Instruction { block, index } => {
                    let inst = &function.blocks[block as usize].instructions[index];
                    if matches!(inst.rvalue, MidRValue::ImmortalStringLit(_)) {
                        (ReachabilityState::Leaf, true)
                    } else if matches!(
                        inst.rvalue,
                        MidRValue::Use(MidOperand {
                            kind: MidOperandKind::ConstInt(0),
                            ..
                        })
                    ) {
                        (ReachabilityState::Leaf, false)
                    } else {
                        (sccs.ty_reachability(&val.ty), false)
                    }
                }
                MidValueDefinition::Parameter { .. } | MidValueDefinition::BlockParam { .. } => {
                    (sccs.ty_reachability(&val.ty), false)
                }
            };
            reach_map.insert(val.id, reach);
            if is_immortal {
                immortal_set.insert(val.id);
            }
        }

        for val in &function.values {
            if !tracked.contains(&val.id) {
                continue;
            }
            if let MidValueDefinition::Instruction { block, index } = val.definition {
                if let MidRValue::Use(MidOperand {
                    kind: MidOperandKind::Value(src),
                    ..
                }) = function.blocks[block as usize].instructions[index].rvalue
                {
                    if tracked.contains(&src) {
                        uf_union(&mut uf_parent, val.id, src);
                    }
                }
            }
        }

        let mut next_group: AliasGroupId = 0;
        let mut root_to_group: BTreeMap<MidValueId, AliasGroupId> = BTreeMap::new();
        let tracked_ids: Vec<MidValueId> = uf_parent.keys().copied().collect();
        for vid in tracked_ids {
            let root = uf_find(&mut uf_parent, vid);
            let gid = *root_to_group.entry(root).or_insert_with(|| {
                let g = next_group;
                next_group += 1;
                g
            });
            analysis.alias_groups.insert(vid, gid);
        }

        // Group members lookup for alias-group demotions.
        let mut group_members: HashMap<AliasGroupId, Vec<MidValueId>> = HashMap::new();
        for (&vid, &gid) in &analysis.alias_groups {
            group_members.entry(gid).or_default().push(vid);
        }

        // 2. Compute true backward CFG liveness for SSA values.
        let live_after = compute_mid_live_after(function);

        // 3. Seed entry state (Parameters + ZeroInit).
        let mut entry_state: BTreeMap<MidValueId, OwnershipState> = BTreeMap::new();
        for val in &function.values {
            if !tracked.contains(&val.id) {
                continue;
            }
            match val.definition {
                MidValueDefinition::Parameter { index } => {
                    let st = match sig_abi.and_then(|a| a.param_ownership.get(index).copied()) {
                        Some(ParamOwnership::MoveUnique) => OwnershipState::UniqueOwned,
                        Some(ParamOwnership::Move) => OwnershipState::Shared,
                        _ => OwnershipState::Borrowed,
                    };
                    entry_state.insert(val.id, st);
                }
                MidValueDefinition::ZeroInit => {
                    entry_state.insert(val.id, OwnershipState::Borrowed);
                }
                _ => {}
            }
        }
        let entry_eff = function.entry_effect as usize;
        if entry_eff < analysis.effect_states.len() {
            analysis.effect_states[entry_eff] = entry_state.clone();
        }

        // 4. Forward monotone fixed point along `MidEffectFlow`.
        let block_id_to_idx: HashMap<BlockId, usize> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut block_out_state: Vec<Option<BTreeMap<MidValueId, OwnershipState>>> =
            vec![None; function.blocks.len()];
        let mut block_in_state: Vec<Option<BTreeMap<MidValueId, OwnershipState>>> =
            vec![None; function.blocks.len()];
        block_in_state[0] = Some(entry_state);

        let max_iters = function.effects.len().saturating_mul(8).saturating_add(16);
        let mut escapes: HashSet<MidValueId> = HashSet::new();
        let mut def_states: HashMap<MidValueId, OwnershipState> = HashMap::new();

        let mut converged = false;
        for _ in 0..max_iters {
            let mut changed = false;

            for (b_idx, block) in function.blocks.iter().enumerate() {
                let mut state = if b_idx == 0 {
                    match &block_in_state[0] {
                        Some(s) => s.clone(),
                        None => continue,
                    }
                } else {
                    let mut merged: Option<BTreeMap<MidValueId, OwnershipState>> = None;
                    if let Some(ep) = &block.effect_param {
                        for &(pred_id, _) in &ep.incoming {
                            if let Some(&p_idx) = block_id_to_idx.get(&pred_id) {
                                if let Some(pred_state) = &block_out_state[p_idx] {
                                    merged = Some(match merged {
                                        None => pred_state.clone(),
                                        Some(acc) => {
                                            join_state_maps(&acc, pred_state, &is_string_val)
                                        }
                                    });
                                }
                            }
                        }
                    } else {
                        for (p_idx, p_blk) in function.blocks.iter().enumerate() {
                            if mid_successors(&p_blk.terminator).contains(&block.id) {
                                if let Some(pred_state) = &block_out_state[p_idx] {
                                    merged = Some(match merged {
                                        None => pred_state.clone(),
                                        Some(acc) => {
                                            join_state_maps(&acc, pred_state, &is_string_val)
                                        }
                                    });
                                }
                            }
                        }
                    }
                    let Some(m) = merged else {
                        continue;
                    };
                    m
                };

                // Apply `MidBlockParam` phi ownership joins.
                for param in &block.params {
                    if !tracked.contains(&param.value) {
                        continue;
                    }
                    let is_str = is_string_val.get(&param.value).copied().unwrap_or(false);
                    let mut joined = OwnershipState::Bottom;
                    for (pred_id, op) in &param.incoming {
                        let Some(pred_map) = block_id_to_idx
                            .get(pred_id)
                            .and_then(|&pi| block_out_state[pi].as_ref())
                        else {
                            continue;
                        };
                        let edge_st = match op.kind {
                            MidOperandKind::Value(vid) => {
                                if tracked.contains(&vid) {
                                    pred_map
                                        .get(&vid)
                                        .copied()
                                        .unwrap_or(OwnershipState::Bottom)
                                } else {
                                    OwnershipState::Borrowed
                                }
                            }
                            MidOperandKind::ConstInt(0) => OwnershipState::Borrowed,
                            _ => OwnershipState::Bottom,
                        };
                        joined = joined.join_for_ty(edge_st, is_str);
                    }
                    if joined != OwnershipState::Bottom {
                        state.insert(param.value, joined);
                        def_states.insert(param.value, joined);
                    }
                }

                if let Some(ep) = &block.effect_param {
                    let eid = ep.token as usize;
                    if eid < analysis.effect_states.len() && analysis.effect_states[eid] != state {
                        analysis.effect_states[eid] = state.clone();
                        changed = true;
                    }
                }
                if block_in_state[b_idx].as_ref() != Some(&state) {
                    block_in_state[b_idx] = Some(state.clone());
                    changed = true;
                }

                for inst in &block.instructions {
                    apply_instruction_transfer(
                        inst,
                        &tracked,
                        &immortal_set,
                        &analysis.alias_groups,
                        &group_members,
                        summaries,
                        &mut state,
                        &mut def_states,
                        &mut escapes,
                    );
                    if let Some(flow) = inst.effect_flow {
                        let out_id = flow.output as usize;
                        if out_id < analysis.effect_states.len()
                            && analysis.effect_states[out_id] != state
                        {
                            analysis.effect_states[out_id] = state.clone();
                            changed = true;
                        }
                    }
                }

                if let MidTerminator::Return(op) = &block.terminator {
                    if let Some(vid) = operand_value(op) {
                        if tracked.contains(&vid) {
                            escapes.insert(vid);
                        }
                    }
                }

                if block_out_state[b_idx].as_ref() != Some(&state) {
                    block_out_state[b_idx] = Some(state);
                    changed = true;
                }
            }

            if !changed {
                converged = true;
                break;
            }
        }

        if !converged {
            let poison_map = |m: &mut BTreeMap<MidValueId, OwnershipState>| {
                for &vid in &tracked {
                    if immortal_set.contains(&vid) {
                        m.entry(vid).or_insert(OwnershipState::Immortal);
                    } else {
                        let is_str = is_string_val.get(&vid).copied().unwrap_or(false);
                        let cur = m.get(&vid).copied().unwrap_or(OwnershipState::Bottom);
                        m.insert(vid, cur.join_for_ty(OwnershipState::Borrowed, is_str));
                    }
                }
            };
            for m in &mut analysis.effect_states {
                poison_map(m);
            }
            for m in block_in_state.iter_mut().flatten() {
                poison_map(m);
            }
            for m in block_out_state.iter_mut().flatten() {
                poison_map(m);
            }
            for &vid in &tracked {
                if !immortal_set.contains(&vid) {
                    escapes.insert(vid);
                }
            }
        }

        // 5. Validate explicit consuming uses against converged flow-sensitive states & CFG liveness.
        let mut consumed_at: HashMap<MidValueId, (u32, usize)> = HashMap::new();
        for (b_idx, block) in function.blocks.iter().enumerate() {
            let mut cur_state = match &block_in_state[b_idx] {
                Some(s) => s.clone(),
                None => continue,
            };
            for (i_idx, inst) in block.instructions.iter().enumerate() {
                if let MidRValue::RuntimeCall { func, args, .. } = &inst.rvalue {
                    if let Some(src_op) = explicit_consumed_operand(func, args) {
                        if let Some(vid) = operand_value(src_op) {
                            if tracked.contains(&vid) {
                                let st = cur_state
                                    .get(&vid)
                                    .copied()
                                    .unwrap_or(OwnershipState::Borrowed);
                                if matches!(st, OwnershipState::Borrowed | OwnershipState::Immortal)
                                {
                                    return Err(format!(
                                        "ownership SSA '{}': {:?} value %{} cannot be consumed",
                                        function.name, st, vid
                                    ));
                                }
                                if st == OwnershipState::Consumed {
                                    return Err(format!(
                                        "ownership SSA '{}': consumed value %{} cannot be consumed twice at b{}:{i_idx}",
                                        function.name, vid, block.id
                                    ));
                                }
                                if live_after[b_idx][i_idx].contains(&vid) {
                                    return Err(format!(
                                        "ownership SSA '{}': consumed value %{} is used after ({}, {})",
                                        function.name, vid, block.id, i_idx
                                    ));
                                }
                                consumed_at.insert(vid, (block.id, i_idx));
                            }
                        }
                    } else if let Some(src_op) = store_consumed_operand(func, args) {
                        if let Some(vid) = operand_value(src_op) {
                            if tracked.contains(&vid) {
                                consumed_at.entry(vid).or_insert((block.id, i_idx));
                            }
                        }
                    }
                }
                apply_instruction_transfer(
                    inst,
                    &tracked,
                    &immortal_set,
                    &analysis.alias_groups,
                    &group_members,
                    summaries,
                    &mut cur_state,
                    &mut def_states,
                    &mut escapes,
                );
            }
        }

        // 6. Populate summary `facts` table.
        let exit_maps: Vec<&BTreeMap<MidValueId, OwnershipState>> = function
            .blocks
            .iter()
            .enumerate()
            .filter_map(|(i, b)| {
                matches!(
                    b.terminator,
                    MidTerminator::Return(_) | MidTerminator::ReturnVoid
                )
                .then(|| block_out_state[i].as_ref())
                .flatten()
            })
            .collect();

        for val in &function.values {
            if !tracked.contains(&val.id) {
                continue;
            }
            let is_str = is_string_val.get(&val.id).copied().unwrap_or(false);
            let cat = consumed_at.get(&val.id).copied();
            let final_state = if cat.is_some() {
                OwnershipState::Consumed
            } else {
                let mut joined = OwnershipState::Bottom;
                for m in &exit_maps {
                    if let Some(&s) = m.get(&val.id) {
                        joined = joined.join_for_ty(s, is_str);
                    }
                }
                if joined == OwnershipState::Bottom {
                    def_states
                        .get(&val.id)
                        .copied()
                        .unwrap_or(OwnershipState::Borrowed)
                } else {
                    joined
                }
            };
            analysis.facts.insert(
                val.id,
                OwnershipValueFact {
                    value: val.id,
                    state: final_state,
                    reach: reach_map
                        .get(&val.id)
                        .copied()
                        .unwrap_or(ReachabilityState::Leaf),
                    alias_group: analysis.alias_groups.get(&val.id).copied().unwrap_or(0),
                    consumed_at: cat,
                    escapes: escapes.contains(&val.id),
                    immortal_candidate: immortal_set.contains(&val.id),
                },
            );
        }

        analysis.verify(function)?;
        Ok(analysis)
    }

    /// Queries the flow-sensitive ownership state of `value` at `effect`.
    pub fn state_at(&self, effect: MidEffectId, value: MidValueId) -> OwnershipState {
        self.effect_states
            .get(effect as usize)
            .and_then(|m| m.get(&value).copied())
            .unwrap_or(OwnershipState::Bottom)
    }

    /// Queries the reachability state of `value` in `R_bot`.
    pub fn reach_of(&self, value: MidValueId) -> ReachabilityState {
        self.facts
            .get(&value)
            .map(|f| f.reach)
            .unwrap_or(ReachabilityState::Leaf)
    }

    pub fn verify(&self, function: &MidFunction) -> Result<(), String> {
        for fact in self.facts.values() {
            if fact.state == OwnershipState::Consumed && fact.consumed_at.is_none() {
                return Err(format!(
                    "ownership SSA '{}': consumed value %{} has no consuming use",
                    function.name, fact.value
                ));
            }
            if fact.state == OwnershipState::Immortal && !fact.immortal_candidate {
                return Err(format!(
                    "ownership SSA '{}': value %{} is immortal without a static representation",
                    function.name, fact.value
                ));
            }
        }
        Ok(())
    }
}

fn uf_find(parent: &mut BTreeMap<MidValueId, MidValueId>, x: MidValueId) -> MidValueId {
    let mut root = x;
    while let Some(&p) = parent.get(&root) {
        if p == root {
            break;
        }
        root = p;
    }
    let mut cur = x;
    while let Some(&p) = parent.get(&cur) {
        if p == root {
            break;
        }
        parent.insert(cur, root);
        cur = p;
    }
    root
}

fn uf_union(parent: &mut BTreeMap<MidValueId, MidValueId>, a: MidValueId, b: MidValueId) {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra != rb {
        let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
        parent.insert(hi, lo);
    }
}

fn is_tracked_ty(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    if *ty == TyKind::Any {
        return true;
    }
    if !ty.is_pointer() {
        return false;
    }
    if let TyKind::Class(name) = ty {
        if layouts.get(name).is_some_and(|l| l.is_structure) {
            return false;
        }
    }
    true
}

fn join_state_maps(
    left: &BTreeMap<MidValueId, OwnershipState>,
    right: &BTreeMap<MidValueId, OwnershipState>,
    is_string_val: &HashMap<MidValueId, bool>,
) -> BTreeMap<MidValueId, OwnershipState> {
    let mut out = left.clone();
    for (&k, &rv) in right {
        let is_str = is_string_val.get(&k).copied().unwrap_or(false);
        let lv = out.get(&k).copied().unwrap_or(OwnershipState::Bottom);
        out.insert(k, lv.join_for_ty(rv, is_str));
    }
    out
}

fn demote_alias_group(
    vid: MidValueId,
    target: OwnershipState,
    alias_groups: &HashMap<MidValueId, AliasGroupId>,
    group_members: &HashMap<AliasGroupId, Vec<MidValueId>>,
    state: &mut BTreeMap<MidValueId, OwnershipState>,
) {
    let Some(&gid) = alias_groups.get(&vid) else {
        return;
    };
    let Some(members) = group_members.get(&gid) else {
        return;
    };
    for &m in members {
        if let Some(cur) = state.get_mut(&m) {
            if cur.is_owning() {
                *cur = match (*cur, target) {
                    (OwnershipState::Fresh, OwnershipState::UniqueOwned) => {
                        OwnershipState::UniqueOwned
                    }
                    (OwnershipState::Fresh | OwnershipState::UniqueOwned, OwnershipState::Owned) => {
                        OwnershipState::Owned
                    }
                    (_, OwnershipState::Shared) => OwnershipState::Shared,
                    (other, _) => other,
                };
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_instruction_transfer(
    inst: &crate::mir::mid::MidInstruction,
    tracked: &HashSet<MidValueId>,
    immortal_set: &HashSet<MidValueId>,
    alias_groups: &HashMap<MidValueId, AliasGroupId>,
    group_members: &HashMap<AliasGroupId, Vec<MidValueId>>,
    summaries: &BTreeMap<String, CallSummary>,
    state: &mut BTreeMap<MidValueId, OwnershipState>,
    def_states: &mut HashMap<MidValueId, OwnershipState>,
    escapes: &mut HashSet<MidValueId>,
) {
    // 1. Apply side effects to existing operands.
    match &inst.rvalue {
        MidRValue::RuntimeCall { func, args, .. } => match func.as_str() {
            "talqor_arc_retain" => {
                if let Some(vid) = args.get(1).and_then(operand_value) {
                    if tracked.contains(&vid) && !immortal_set.contains(&vid) {
                        let cur = state.get(&vid).copied().unwrap_or(OwnershipState::Borrowed);
                        if cur.is_owning() {
                            demote_alias_group(
                                vid,
                                OwnershipState::Owned,
                                alias_groups,
                                group_members,
                                state,
                            );
                        } else if cur == OwnershipState::Borrowed {
                            state.insert(vid, OwnershipState::Shared);
                        }
                    }
                }
            }
            "talqor_arc_release" | "talqor_task_set_awaiting" => {
                if let Some(vid) = args.get(1).and_then(operand_value) {
                    if tracked.contains(&vid) {
                        demote_alias_group(
                            vid,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        state.insert(vid, OwnershipState::Consumed);
                    }
                }
            }
            "talqor_iter_from_list" => {
                if let Some(vid) = args.first().and_then(operand_value) {
                    if tracked.contains(&vid) {
                        demote_alias_group(
                            vid,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        escapes.insert(vid);
                        state.insert(vid, OwnershipState::Consumed);
                    }
                }
            }
            "talqor_weak_downgrade" => {
                if let Some(vid) = args.first().and_then(operand_value) {
                    if tracked.contains(&vid) {
                        demote_alias_group(
                            vid,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        escapes.insert(vid);
                    }
                }
            }
            "talqor_obj_store_weak" | "talqor_weak_store" => {
                if let Some(rx) = args.first().and_then(operand_value) {
                    demote_alias_group(
                        rx,
                        OwnershipState::UniqueOwned,
                        alias_groups,
                        group_members,
                        state,
                    );
                }
                for op in args.iter().skip(1) {
                    if let Some(vid) = operand_value(op) {
                        if tracked.contains(&vid) {
                            demote_alias_group(
                                vid,
                                OwnershipState::Shared,
                                alias_groups,
                                group_members,
                                state,
                            );
                            escapes.insert(vid);
                        }
                    }
                }
            }
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_typed_list_store_ptr" => {
                if let Some(rx) = args.first().and_then(operand_value) {
                    demote_alias_group(
                        rx,
                        OwnershipState::UniqueOwned,
                        alias_groups,
                        group_members,
                        state,
                    );
                }
                let moves = store_flag_may_move(args.get(4));
                if let Some(val) = args.get(3).and_then(operand_value) {
                    if tracked.contains(&val) {
                        demote_alias_group(
                            val,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        escapes.insert(val);
                        if moves {
                            state.insert(val, OwnershipState::Consumed);
                        }
                    }
                }
            }
            "talqor_typed_list_push_ptr" => {
                if let Some(rx) = args.first().and_then(operand_value) {
                    demote_alias_group(
                        rx,
                        OwnershipState::UniqueOwned,
                        alias_groups,
                        group_members,
                        state,
                    );
                }
                let moves = store_flag_may_move(args.get(3));
                if let Some(val) = args.get(2).and_then(operand_value) {
                    if tracked.contains(&val) {
                        demote_alias_group(
                            val,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        escapes.insert(val);
                        if moves {
                            state.insert(val, OwnershipState::Consumed);
                        }
                    }
                }
            }
            "talqor_list_set" | "talqor_tuple_set" | "talqor_list_push" | "talqor_append" => {
                let (tag_idx, val_idx) = if matches!(func.as_str(), "talqor_list_set" | "talqor_tuple_set")
                {
                    (2, 3)
                } else {
                    (1, 2)
                };
                if let Some(rx) = args.first().and_then(operand_value) {
                    demote_alias_group(
                        rx,
                        OwnershipState::UniqueOwned,
                        alias_groups,
                        group_members,
                        state,
                    );
                }
                let consumes = any_tag_may_consume(args.get(tag_idx));
                if let Some(val) = args.get(val_idx).and_then(operand_value) {
                    if tracked.contains(&val) {
                        demote_alias_group(
                            val,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        escapes.insert(val);
                        if consumes {
                            state.insert(val, OwnershipState::Consumed);
                        }
                    }
                }
            }
            "talqor_intrinsic_mem_store_i64"
            | "talqor_intrinsic_mem_store_f64"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64" => {
                if let Some(rx) = args.first().and_then(operand_value) {
                    demote_alias_group(
                        rx,
                        OwnershipState::UniqueOwned,
                        alias_groups,
                        group_members,
                        state,
                    );
                }
            }
            "talqor_intrinsic_mem_load_i64"
            | "talqor_intrinsic_mem_load_f64"
            | "talqor_intrinsic_obj_load_ptr"
            | "talqor_intrinsic_typed_list_load_i64"
            | "talqor_intrinsic_typed_list_load_f64"
            | "talqor_intrinsic_typed_list_load_ptr"
            | "talqor_intrinsic_list_len_known"
            | "talqor_list_len"
            | "talqor_str_len"
            | "talqor_str_byte_len"
            | "talqor_task_get_local_ptr"
            | "talqor_task_get_awaiting" => {}
            _ => {
                if matches!(
                    super::effect::classify_runtime_call(func),
                    super::effect::RuntimeEffect::Impure
                        | super::effect::RuntimeEffect::MayRaise
                        | super::effect::RuntimeEffect::RetainRelease
                ) {
                    for op in args {
                        if let Some(vid) = operand_value(op) {
                            if tracked.contains(&vid) {
                                demote_alias_group(
                                    vid,
                                    OwnershipState::Shared,
                                    alias_groups,
                                    group_members,
                                    state,
                                );
                                escapes.insert(vid);
                            }
                        }
                    }
                }
            }
        },
        MidRValue::Call { func, args, .. } => {
            if let Some(summary) = summaries.get(func) {
                for (i, op) in args.iter().enumerate() {
                    let Some(vid) = operand_value(op) else {
                        continue;
                    };
                    if !tracked.contains(&vid) {
                        continue;
                    }
                    let escapes_arg = match &summary.escapes_args {
                        ArgSet::Unknown => true,
                        ArgSet::Known(set) => set.contains(&i),
                    };
                    if escapes_arg || op.ty == TyKind::Any {
                        demote_alias_group(
                            vid,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        escapes.insert(vid);
                    } else if summary.effects.writes {
                        // ADR 0014 §1.2: non-capturing Write/ReadWrite demotes Fresh -> UniqueOwned.
                        demote_alias_group(
                            vid,
                            OwnershipState::UniqueOwned,
                            alias_groups,
                            group_members,
                            state,
                        );
                    }
                }
            } else {
                // Unknown callee conservatively demotes all non-immortal arguments to Shared.
                for op in args {
                    if let Some(vid) = operand_value(op) {
                        if tracked.contains(&vid) {
                            demote_alias_group(
                                vid,
                                OwnershipState::Shared,
                                alias_groups,
                                group_members,
                                state,
                            );
                            escapes.insert(vid);
                        }
                    }
                }
            }
        }
        MidRValue::ClosureCall { closure, args, .. } => {
            for op in std::iter::once(closure).chain(args.iter()) {
                if let Some(vid) = operand_value(op) {
                    if tracked.contains(&vid) {
                        demote_alias_group(
                            vid,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        escapes.insert(vid);
                    }
                }
            }
        }
        MidRValue::VirtualCall { receiver, args, .. } => {
            for op in std::iter::once(receiver).chain(args.iter()) {
                if let Some(vid) = operand_value(op) {
                    if tracked.contains(&vid) {
                        demote_alias_group(
                            vid,
                            OwnershipState::Shared,
                            alias_groups,
                            group_members,
                            state,
                        );
                        escapes.insert(vid);
                    }
                }
            }
        }
        MidRValue::Memory(MidMemoryOp::Store { address, value, .. }) => {
            if let Some(rx) = operand_value(address) {
                demote_alias_group(
                    rx,
                    OwnershipState::UniqueOwned,
                    alias_groups,
                    group_members,
                    state,
                );
            }
            if let Some(val) = operand_value(value) {
                if tracked.contains(&val) {
                    demote_alias_group(
                        val,
                        OwnershipState::Shared,
                        alias_groups,
                        group_members,
                        state,
                    );
                    escapes.insert(val);
                }
            }
        }
        _ => {}
    }

    // 2. Define result value ownership state.
    if tracked.contains(&inst.result) {
        let res_state = match &inst.rvalue {
            MidRValue::Use(op) => operand_value(op)
                .and_then(|v| state.get(&v).copied())
                .unwrap_or(OwnershipState::Borrowed),
            MidRValue::ImmortalStringLit(_) => OwnershipState::Immortal,
            MidRValue::StringLit(_)
            | MidRValue::StrFromInt(_)
            | MidRValue::StrFromFloat(_)
            | MidRValue::StrConcat(_, _) => OwnershipState::Fresh,
            MidRValue::RuntimeCall { func, .. } => match func.as_str() {
                "talqor_task_get_local_ptr"
                | "talqor_task_get_awaiting"
                | "talqor_intrinsic_mem_load_i64"
                | "talqor_intrinsic_typed_list_load_i64" => OwnershipState::Borrowed,
                "talqor_intrinsic_obj_alloc_fixed"
                | "talqor_obj_alloc_meta"
                | "talqor_obj_new"
                | "talqor_list_new"
                | "talqor_list_with_capacity"
                | "talqor_typed_list_with_capacity"
                | "talqor_typed_list_fill_i64"
                | "talqor_typed_list_fill_f64"
                | "talqor_list_fill_dynamic"
                | "talqor_dict_new"
                | "talqor_tuple_new"
                | "talqor_closure_new"
                | "talqor_intrinsic_struct_box" => OwnershipState::Fresh,
                _ => OwnershipState::Shared,
            },
            MidRValue::Call { func, .. } => {
                if summaries.get(func).is_some_and(|s| s.returns_fresh) {
                    OwnershipState::Fresh
                } else {
                    OwnershipState::Shared
                }
            }
            MidRValue::ClosureCall { .. } | MidRValue::VirtualCall { .. } => OwnershipState::Shared,
            _ => OwnershipState::Borrowed,
        };
        state.insert(inst.result, res_state);
        def_states.insert(inst.result, res_state);
    }
}

fn explicit_consumed_operand<'a>(func: &str, args: &'a [MidOperand]) -> Option<&'a MidOperand> {
    match (func, args) {
        ("talqor_iter_from_list", [source]) => Some(source),
        ("talqor_task_set_awaiting", [_, source]) => Some(source),
        ("talqor_arc_release", [_, source]) => Some(source),
        _ => None,
    }
}

fn store_flag_may_move(arg: Option<&MidOperand>) -> bool {
    !matches!(
        arg.map(|a| &a.kind),
        Some(MidOperandKind::ConstInt(f)) if (*f & ARC_STORE_FLAG_RETAIN_NEW) != 0
    )
}

fn any_tag_may_consume(arg: Option<&MidOperand>) -> bool {
    match arg.map(|a| &a.kind) {
        Some(MidOperandKind::ConstInt(t)) => *t == TAG_UNKNOWN_ANY_CONSUME,
        _ => true,
    }
}

fn store_consumed_operand<'a>(func: &str, args: &'a [MidOperand]) -> Option<&'a MidOperand> {
    match func {
        "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_typed_list_store_ptr"
            if store_flag_may_move(args.get(4)) =>
        {
            args.get(3)
        }
        "talqor_typed_list_push_ptr" if store_flag_may_move(args.get(3)) => args.get(2),
        "talqor_list_set" | "talqor_tuple_set" if any_tag_may_consume(args.get(2)) => args.get(3),
        "talqor_list_push" | "talqor_append" if any_tag_may_consume(args.get(1)) => args.get(2),
        _ => None,
    }
}

fn operand_value(operand: &MidOperand) -> Option<MidValueId> {
    match operand.kind {
        MidOperandKind::Value(value) => Some(value),
        _ => None,
    }
}

fn mid_successors(term: &MidTerminator) -> Vec<BlockId> {
    match *term {
        MidTerminator::Goto(t) => vec![t],
        MidTerminator::Branch {
            then_block,
            else_block,
            ..
        } => {
            if then_block == else_block {
                vec![then_block]
            } else {
                vec![then_block, else_block]
            }
        }
        MidTerminator::Return(_) | MidTerminator::ReturnVoid => Vec::new(),
    }
}

fn rvalue_operands(rvalue: &MidRValue) -> Vec<&MidOperand> {
    match rvalue {
        MidRValue::Use(value)
        | MidRValue::UnaryOp(_, value, _)
        | MidRValue::PrintInt(value)
        | MidRValue::PrintFloat(value)
        | MidRValue::PrintBool(value)
        | MidRValue::PrintStr(value)
        | MidRValue::StrFromInt(value)
        | MidRValue::StrFromFloat(value)
        | MidRValue::StringBuilderAppendLiteral { builder: value, .. } => vec![value],
        MidRValue::BinaryOp(_, left, right, _)
        | MidRValue::StrConcat(left, right)
        | MidRValue::PowInt(left, right)
        | MidRValue::PowFloat(left, right) => vec![left, right],
        MidRValue::Call { args, .. } | MidRValue::RuntimeCall { args, .. } => args.iter().collect(),
        MidRValue::ClosureCall { closure, args, .. } => {
            std::iter::once(closure).chain(args).collect()
        }
        MidRValue::VirtualCall { receiver, args, .. } => {
            std::iter::once(receiver).chain(args).collect()
        }
        MidRValue::Memory(mem) => match mem {
            MidMemoryOp::Load { address, .. } => vec![address],
            MidMemoryOp::Store { address, value, .. } => vec![address, value],
            MidMemoryOp::Guard(op) | MidMemoryOp::Assume(op) => vec![op],
        },
        MidRValue::FuncAddr(_)
        | MidRValue::StringLit(_)
        | MidRValue::ImmortalStringLit(_) => Vec::new(),
    }
}

fn compute_mid_live_after(function: &MidFunction) -> Vec<Vec<HashSet<MidValueId>>> {
    let n = function.blocks.len();
    let id_to_idx: HashMap<BlockId, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();

    let mut live_in: Vec<HashSet<MidValueId>> = vec![HashSet::new(); n];
    let mut live_out: Vec<HashSet<MidValueId>> = vec![HashSet::new(); n];

    // Precompute incoming `MidBlockParam` uses per `(pred_idx, succ_idx)`.
    let mut phi_edge_uses: HashMap<(usize, usize), Vec<MidValueId>> = HashMap::new();
    for (s_idx, blk) in function.blocks.iter().enumerate() {
        for param in &blk.params {
            for (pred_id, op) in &param.incoming {
                if let (Some(&p_idx), Some(vid)) = (id_to_idx.get(pred_id), operand_value(op)) {
                    phi_edge_uses.entry((p_idx, s_idx)).or_default().push(vid);
                }
            }
        }
    }

    loop {
        let mut changed = false;
        for b_idx in (0..n).rev() {
            let blk = &function.blocks[b_idx];
            let mut out = HashSet::new();
            for succ_id in mid_successors(&blk.terminator) {
                if let Some(&s_idx) = id_to_idx.get(&succ_id) {
                    out.extend(live_in[s_idx].iter().copied());
                    if let Some(uses) = phi_edge_uses.get(&(b_idx, s_idx)) {
                        out.extend(uses.iter().copied());
                    }
                }
            }
            let mut cur = out.clone();
            match &blk.terminator {
                MidTerminator::Return(op) | MidTerminator::Branch { cond: op, .. } => {
                    if let Some(vid) = operand_value(op) {
                        cur.insert(vid);
                    }
                }
                MidTerminator::ReturnVoid | MidTerminator::Goto(_) => {}
            }
            for inst in blk.instructions.iter().rev() {
                cur.remove(&inst.result);
                for op in rvalue_operands(&inst.rvalue) {
                    if let Some(vid) = operand_value(op) {
                        cur.insert(vid);
                    }
                }
            }
            for param in &blk.params {
                cur.remove(&param.value);
            }
            if out != live_out[b_idx] || cur != live_in[b_idx] {
                live_out[b_idx] = out;
                live_in[b_idx] = cur;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut per_inst = vec![Vec::new(); n];
    for (b_idx, blk) in function.blocks.iter().enumerate() {
        let mut cur = live_out[b_idx].clone();
        match &blk.terminator {
            MidTerminator::Return(op) | MidTerminator::Branch { cond: op, .. } => {
                if let Some(vid) = operand_value(op) {
                    cur.insert(vid);
                }
            }
            MidTerminator::ReturnVoid | MidTerminator::Goto(_) => {}
        }
        let mut slots = vec![HashSet::new(); blk.instructions.len()];
        for i in (0..blk.instructions.len()).rev() {
            slots[i] = cur.clone();
            cur.remove(&blk.instructions[i].result);
            for op in rvalue_operands(&blk.instructions[i].rvalue) {
                if let Some(vid) = operand_value(op) {
                    cur.insert(vid);
                }
            }
        }
        per_inst[b_idx] = slots;
    }
    per_inst
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::mir::opt::call_summary::{ArgSet, CallSummary, EffectSummary, ReturnAlias};
    use crate::mir::{
        MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt, MirTerminator,
    };

    use super::*;

    fn string_parameter(stmts: Vec<MirStmt>) -> MidFunction {
        MidFunction::from_mir(&MirFunction {
            name: "ownership_ssa".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::String],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "text".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "dummy".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        })
        .expect("valid MidMIR")
    }

    fn arc_call(name: &str) -> MirStmt {
        MirStmt::Assign(
            1,
            MirRValue::RuntimeCall {
                func: name.to_string(),
                args: vec![
                    MirOperand::ConstInt(crate::runtime::TAG_STRING),
                    MirOperand::Local(0),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        )
    }

    #[test]
    fn retained_parameter_reaches_consumed_state_at_release() {
        let mid = string_parameter(vec![
            arc_call("talqor_arc_retain"),
            arc_call("talqor_arc_release"),
        ]);
        let analysis = OwnershipSsa::analyze(&mid).expect("balanced ownership is valid");
        let parameter = mid
            .values
            .iter()
            .find(|value| matches!(value.definition, MidValueDefinition::Parameter { .. }))
            .unwrap();
        assert_eq!(analysis.facts[&parameter.id].state, OwnershipState::Consumed);
    }

    #[test]
    fn borrowed_parameter_cannot_be_released_without_retain() {
        let mid = string_parameter(vec![arc_call("talqor_arc_release")]);
        assert!(OwnershipSsa::analyze(&mid)
            .unwrap_err()
            .contains("Borrowed"));
    }

    #[test]
    fn copy_of_borrowed_parameter_remains_borrowed() {
        let mid = MidFunction::from_mir(&MirFunction {
            name: "copy_borrowed".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::String],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "text".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "alias".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 2,
                    name: "dummy".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                MirOperand::Local(1),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        })
        .expect("valid MidMIR");
        let err = OwnershipSsa::analyze(&mid)
            .expect_err("copy of borrowed param must not be releasable");
        assert!(err.contains("Borrowed"), "{err}");
    }

    #[test]
    fn branch_local_retain_does_not_leak_to_sibling_branch() {
        let mid = MidFunction::from_mir(&MirFunction {
            name: "branch_local".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::String, TyKind::Bool],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "text".to_string(),
                    ty: TyKind::String,
                },
                MirLocal {
                    id: 1,
                    name: "cond".to_string(),
                    ty: TyKind::Bool,
                },
                MirLocal {
                    id: 2,
                    name: "dummy".to_string(),
                    ty: TyKind::Void,
                },
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(1),
                        then_block: 1,
                        else_block: 2,
                    }),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                MirOperand::Local(0),
                            ],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Void,
                        },
                    )],
                    terminator: Some(MirTerminator::ReturnVoid),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_release".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                MirOperand::Local(0),
                            ],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Void,
                        },
                    )],
                    terminator: Some(MirTerminator::ReturnVoid),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        })
        .expect("valid MidMIR");
        let err = OwnershipSsa::analyze(&mid).expect_err("retain on then must not permit release on else");
        assert!(err.contains("Borrowed"), "{err}");
    }

    #[test]
    fn ownership_lattice_join_laws_and_string_scoped_immortal() {
        use OwnershipState::*;
        let all = [
            Bottom,
            Fresh,
            UniqueOwned,
            Owned,
            Shared,
            Immortal,
            Borrowed,
            Consumed,
        ];
        for is_str in [false, true] {
            for &a in &all {
                assert_eq!(a.join_for_ty(a, is_str), a);
                assert_eq!(Bottom.join_for_ty(a, is_str), a);
                for &b in &all {
                    assert_eq!(a.join_for_ty(b, is_str), b.join_for_ty(a, is_str));
                    for &c in &all {
                        assert_eq!(
                            a.join_for_ty(b, is_str).join_for_ty(c, is_str),
                            a.join_for_ty(b.join_for_ty(c, is_str), is_str)
                        );
                    }
                }
            }
        }
        assert_eq!(Immortal.join_for_ty(Owned, true), Shared);
        assert_eq!(Immortal.join_for_ty(Owned, false), Borrowed);
    }

    #[test]
    fn fresh_demotes_on_write_call_and_weak_downgrade_and_zero_init_is_leaf() {
        let mut summaries = BTreeMap::new();
        summaries.insert(
            "mutate_in_place".to_string(),
            CallSummary {
                effects: EffectSummary {
                    writes: true,
                    ..EffectSummary::pure()
                },
                returns_fresh: false,
                returns_alias_of: ReturnAlias::known_none(),
                escapes_args: ArgSet::empty(),
            },
        );
        let mid = MidFunction::from_mir(&MirFunction {
            name: "demotions".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "obj".to_string(),
                    ty: TyKind::Object,
                },
                MirLocal {
                    id: 1,
                    name: "w".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 2,
                    name: "tmp".to_string(),
                    ty: TyKind::Void,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(24)],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::Call {
                            func: "mutate_in_place".to_string(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Void,
                        },
                    ),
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
        })
        .expect("valid MidMIR");
        let layouts = BTreeMap::new();
        let sccs = compute_type_sccs(&layouts);
        let analysis =
            OwnershipSsa::analyze_with_context(&mid, &layouts, &sccs, &summaries, None)
                .expect("valid");
        let i0 = &mid.blocks[0].instructions[0];
        let i1 = &mid.blocks[0].instructions[1];
        let i2 = &mid.blocks[0].instructions[2];
        assert_eq!(
            analysis.state_at(i0.effect_flow.unwrap().output, i0.result),
            OwnershipState::Fresh
        );
        assert_eq!(
            analysis.state_at(i1.effect_flow.unwrap().output, i0.result),
            OwnershipState::UniqueOwned
        );
        assert_eq!(
            analysis.state_at(i2.effect_flow.unwrap().output, i0.result),
            OwnershipState::Shared
        );
        let zero_init = mid
            .values
            .iter()
            .find(|v| matches!(v.definition, MidValueDefinition::ZeroInit) && v.ty == TyKind::Object)
            .unwrap();
        assert_eq!(analysis.reach_of(zero_init.id), ReachabilityState::Leaf);
    }

    #[test]
    fn ownership_ssa_loop_backedge_iter_escape_dynamic_flags_and_uf_order() {
        let mut parent = BTreeMap::from([(0, 0), (1, 1), (2, 2)]);
        // Reverse-order union (`0` is copy of `2`) must land in the same group.
        uf_union(&mut parent, 0, 2);
        uf_union(&mut parent, 1, 2);
        assert_eq!(uf_find(&mut parent, 0), 0);
        assert_eq!(uf_find(&mut parent, 1), 0);
        assert_eq!(uf_find(&mut parent, 2), 0);

        // Self-loop carrying a freshly allocated `Object` must not get poisoned to `Borrowed`
        // by the unvisited back-edge on iteration 1.
        let loop_mid = MidFunction::from_mir(&MirFunction {
            name: "loop_fresh".to_string(),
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
                    name: "obj".to_string(),
                    ty: TyKind::Object,
                },
                MirLocal {
                    id: 2,
                    name: "flags".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "tmp".to_string(),
                    ty: TyKind::Void,
                },
                MirLocal {
                    id: 4,
                    name: "xs".to_string(),
                    ty: TyKind::untyped_list(),
                },
                MirLocal {
                    id: 5,
                    name: "it".to_string(),
                    ty: TyKind::Iterator,
                },
                MirLocal {
                    id: 6,
                    name: "v".to_string(),
                    ty: TyKind::Object,
                },
                MirLocal {
                    id: 7,
                    name: "read_val".to_string(),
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
                                func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                                args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(24)],
                                arg_types: vec![TyKind::Int64; 2],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_with_capacity".to_string(),
                                args: vec![MirOperand::ConstInt(0)],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::untyped_list(),
                            },
                        ),
                        MirStmt::Assign(
                            6,
                            MirRValue::RuntimeCall {
                                func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                                args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(24)],
                                arg_types: vec![TyKind::Int64; 2],
                                ret_ty: TyKind::Int64,
                            },
                        ),
                        // Dynamic tag must fail closed as consuming/escaping.
                        MirStmt::Assign(
                            3,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_push".to_string(),
                                args: vec![
                                    MirOperand::Local(4),
                                    MirOperand::Local(2),
                                    MirOperand::Local(6),
                                ],
                                arg_types: vec![TyKind::untyped_list(), TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        // `talqor_iter_from_list` must mark `xs` escaped and consumed.
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_iter_from_list".to_string(),
                                args: vec![MirOperand::Local(4)],
                                arg_types: vec![TyKind::untyped_list()],
                                ret_ty: TyKind::Iterator,
                            },
                        ),
                    ],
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
                    stmts: vec![MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(24)],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Int64,
                        },
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: vec![MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_load_i64".to_string(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(24),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Int64,
                        },
                    )],
                    terminator: Some(MirTerminator::ReturnVoid),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        })
        .expect("valid MidMIR");
        let analysis = OwnershipSsa::analyze(&loop_mid).expect("valid");
        let xs_val = loop_mid.blocks[0].instructions[1].result;
        assert_eq!(analysis.facts[&xs_val].state, OwnershipState::Consumed);
        assert!(analysis.facts[&xs_val].escapes);
        let v_val = loop_mid.blocks[0].instructions[2].result;
        assert_eq!(analysis.facts[&v_val].state, OwnershipState::Consumed);
        assert!(analysis.facts[&v_val].consumed_at.is_some());
        let obj_phi = loop_mid.blocks[1]
            .params
            .iter()
            .find(|p| p.source_local == 1)
            .expect("loop header block param for obj")
            .value;
        assert_eq!(analysis.facts[&obj_phi].state, OwnershipState::Fresh);
        assert!(store_flag_may_move(Some(&MidOperand {
            ty: TyKind::Int64,
            kind: MidOperandKind::Value(xs_val),
        })));
        assert!(!store_flag_may_move(Some(&MidOperand {
            ty: TyKind::Int64,
            kind: MidOperandKind::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
        })));
    }
}
