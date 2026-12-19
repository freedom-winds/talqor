//! Closed-world Class Hierarchy Analysis (CHA) and Rapid Type Analysis (RTA)
//! devirtualization pass over persistent SSA [`MidModule`] (ADR 0015 §4).
//!
//! Runs inside `MidOptPass` (`devirt -> mid_inline -> devirt`), rewriting
//! monomorphic and allocation-exact `MidRValue::VirtualCall` sites into direct
//! `MidRValue::Call` instructions so `MidInliner`, `MidGVN`, `MidLICM`, and
//! ownership analyses optimize them directly.
//!
//! Soundness fail-closed rules:
//! - If any dynamic allocation (`talqor_obj_new` / `talqor_struct_new`),
//!   non-constant `type_id` allocation, `META_HAS_DYNAMIC_TAGS` layout, or
//!   opaque external class-returning call exists in the module, RTA pruning is
//!   disabled and the pass falls back strictly to closed-world CHA.
//! - Zero-target (`live_targets.is_empty()`) calls are never deleted; they
//!   remain `VirtualCall` so null-receiver traps stay deterministic.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::mid::{
    MidBlock, MidBlockParam, MidEffectKind, MidFunction, MidInstruction, MidOperand,
    MidOperandKind, MidRValue, MidTerminator, MidValue, MidValueDefinition, MidValueId,
};
use crate::mir::{BlockId, LocalId, MirLocal, MirTypeLayout};
use crate::runtime::META_HAS_DYNAMIC_TAGS;

use super::mid_opt::{
    rebuild_tables_and_effects, terminator_successors, typed_zero_operand, MidModule,
};

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct DevirtStats {
    pub total_virtual_calls: usize,
    pub devirtualized_exact_alloc: usize,
    pub devirtualized_monomorphic: usize,
    pub residual_virtual_calls: usize,
    pub rta_enabled: bool,
}

/// Runs closed-world CHA/RTA devirtualization across all functions in `module`.
/// Returns a per-function `changed` vector aligned with `module.functions`.
pub fn run_mid_devirt(module: &mut MidModule) -> Vec<bool> {
    run_mid_devirt_with_stats(module).0
}

/// Runs closed-world CHA/RTA devirtualization and returns `(per_fn_changed, stats)`.
pub fn run_mid_devirt_with_stats(module: &mut MidModule) -> (Vec<bool>, DevirtStats) {
    let mut stats = DevirtStats::default();
    let mut changed = vec![false; module.functions.len()];
    if module.functions.is_empty() || module.type_layouts.is_empty() {
        return (changed, stats);
    }

    let subclasses = build_subclass_map(&module.type_layouts);
    let type_id_to_class: HashMap<i64, String> = module
        .type_layouts
        .values()
        .filter(|layout| !layout.is_structure)
        .map(|layout| (layout.type_id, layout.name.clone()))
        .collect();
    let defined_funcs: HashSet<&str> = module
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .collect();

    let (instantiated, rta_sound) =
        collect_rta_instantiated_classes(module, &type_id_to_class, &defined_funcs);
    stats.rta_enabled = rta_sound;

    // Cache CHA/RTA singleton targets per `(base_class, vtable_slot)`.
    let mut slot_singleton_cache: HashMap<(String, usize), Option<String>> = HashMap::new();

    for (fn_idx, func) in module.functions.iter_mut().enumerate() {
        let has_vcall = func.blocks.iter().any(|b| {
            b.instructions
                .iter()
                .any(|inst| matches!(inst.rvalue, MidRValue::VirtualCall { .. }))
        });
        if !has_vcall {
            continue;
        }

        let exact_classes = analyze_exact_alloc_classes(func, &type_id_to_class);
        let mut fn_did_change = false;
        let mut needs_rebuild = false;

        let mut block_idx = 0usize;
        while block_idx < func.blocks.len() {
            let mut inst_idx = 0usize;
            while inst_idx < func.blocks[block_idx].instructions.len() {
                let (receiver, base_class, vtable_slot, args, ret_ty) =
                    match &func.blocks[block_idx].instructions[inst_idx].rvalue {
                        MidRValue::VirtualCall {
                            receiver,
                            base_class,
                            vtable_slot,
                            args,
                            ret_ty,
                            ..
                        } => (
                            receiver.clone(),
                            base_class.clone(),
                            *vtable_slot,
                            args.clone(),
                            ret_ty.clone(),
                        ),
                        _ => {
                            inst_idx += 1;
                            continue;
                        }
                    };

                stats.total_virtual_calls += 1;

                // Rule D1: receiver traces directly to exact class allocation(s) (non-null).
                if let MidOperandKind::Value(rx_val) = receiver.kind {
                    if let Some(exact_cls) = exact_classes.get(&rx_val) {
                        if let Some(slot) = module
                            .type_layouts
                            .get(exact_cls)
                            .and_then(|l| l.vtable_slots.get(vtable_slot))
                        {
                            func.blocks[block_idx].instructions[inst_idx].rvalue =
                                MidRValue::Call {
                                    func: slot.target_func.clone(),
                                    args,
                                    ret_ty,
                                };
                            stats.devirtualized_exact_alloc += 1;
                            fn_did_change = true;
                            inst_idx += 1;
                            continue;
                        }
                    }
                }

                // Rule D2: closed-world CHA/RTA live target set has cardinality 1.
                let cache_key = (base_class.clone(), vtable_slot);
                let singleton = slot_singleton_cache
                    .entry(cache_key)
                    .or_insert_with(|| {
                        resolve_monomorphic_slot_target(
                            &base_class,
                            vtable_slot,
                            &module.type_layouts,
                            &subclasses,
                            &instantiated,
                            rta_sound,
                        )
                    })
                    .clone();

                if let Some(target_func) = singleton {
                    let statically_non_null = match receiver.kind {
                        MidOperandKind::ConstInt(v) => v != 0,
                        MidOperandKind::Value(rx_val) => exact_classes.contains_key(&rx_val),
                        _ => false,
                    };
                    if statically_non_null {
                        func.blocks[block_idx].instructions[inst_idx].rvalue = MidRValue::Call {
                            func: target_func,
                            args,
                            ret_ty,
                        };
                        stats.devirtualized_monomorphic += 1;
                        fn_did_change = true;
                        inst_idx += 1;
                    } else if emit_null_guarded_direct_call(
                        func,
                        block_idx,
                        inst_idx,
                        receiver,
                        target_func,
                        args,
                        ret_ty,
                    ) {
                        stats.devirtualized_monomorphic += 1;
                        fn_did_change = true;
                        needs_rebuild = true;
                        // Tail instructions moved into the newly appended `done_bb`,
                        // which this outer `while block_idx < func.blocks.len()` visits next.
                        break;
                    } else {
                        stats.residual_virtual_calls += 1;
                        inst_idx += 1;
                    }
                } else {
                    // Rule D3 (0 live targets) or genuinely polymorphic (>1 live targets).
                    stats.residual_virtual_calls += 1;
                    inst_idx += 1;
                }
            }
            block_idx += 1;
        }

        if needs_rebuild {
            rebuild_tables_and_effects(func);
        }

        if fn_did_change {
            changed[fn_idx] = true;
        }
    }

    (changed, stats)
}

/// Maps `base_class -> direct subclasses` deterministically.
pub(crate) fn build_subclass_map(
    type_layouts: &BTreeMap<String, MirTypeLayout>,
) -> BTreeMap<String, Vec<String>> {
    let mut map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (name, layout) in type_layouts {
        if layout.is_structure {
            continue;
        }
        if let Some(ref sup) = layout.super_class {
            map.entry(sup.clone()).or_default().push(name.clone());
        }
    }
    map
}

/// Returns `base_class` together with all transitive subclasses in deterministic order.
pub(crate) fn transitive_subclasses(
    base_class: &str,
    subclasses: &BTreeMap<String, Vec<String>>,
) -> Vec<String> {
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut stack = vec![base_class.to_string()];
    let mut out = Vec::new();
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur.clone()) {
            continue;
        }
        out.push(cur.clone());
        if let Some(children) = subclasses.get(&cur) {
            for child in children {
                if !visited.contains(child) {
                    stack.push(child.clone());
                }
            }
        }
    }
    out
}

fn collect_rta_instantiated_classes(
    module: &MidModule,
    type_id_to_class: &HashMap<i64, String>,
    defined_funcs: &HashSet<&str>,
) -> (BTreeSet<String>, bool) {
    let mut instantiated = BTreeSet::new();
    let mut rta_sound = true;

    for layout in module.type_layouts.values() {
        if (layout.flags & META_HAS_DYNAMIC_TAGS) != 0 {
            rta_sound = false;
        }
    }

    for func in &module.functions {
        for block in &func.blocks {
            for inst in &block.instructions {
                match &inst.rvalue {
                    MidRValue::RuntimeCall {
                        func: rt_name,
                        args,
                        ret_ty,
                        ..
                    } => {
                        if rt_name == "talqor_intrinsic_obj_alloc_fixed"
                            || rt_name == "talqor_obj_alloc_fixed"
                            || rt_name == "talqor_obj_alloc_meta"
                        {
                            match args.first().map(|a| &a.kind) {
                                Some(MidOperandKind::ConstInt(tid)) => {
                                    if let Some(cls) = type_id_to_class.get(tid) {
                                        instantiated.insert(cls.clone());
                                    } else {
                                        rta_sound = false;
                                    }
                                }
                                _ => {
                                    rta_sound = false;
                                }
                            }
                        } else if rt_name == "talqor_obj_new" || rt_name == "talqor_struct_new" {
                            // Dynamic object allocation invalidates closed-world RTA pruning.
                            rta_sound = false;
                        } else if !rt_name.starts_with("talqor_")
                            && can_materialize_unknown_class(ret_ty)
                        {
                            // External/FFI call returning an object or Any: fail closed to CHA.
                            rta_sound = false;
                        }
                    }
                    MidRValue::Call {
                        func: callee,
                        ret_ty,
                        ..
                    } => {
                        if !defined_funcs.contains(callee.as_str())
                            && can_materialize_unknown_class(ret_ty)
                        {
                            rta_sound = false;
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    (instantiated, rta_sound)
}

fn can_materialize_unknown_class(ty: &TyKind) -> bool {
    let inner = ty.non_null();
    inner.is_class() || matches!(inner, TyKind::Object | TyKind::Any | TyKind::PyObject)
}

fn resolve_monomorphic_slot_target(
    base_class: &str,
    vtable_slot: usize,
    type_layouts: &BTreeMap<String, MirTypeLayout>,
    subclasses: &BTreeMap<String, Vec<String>>,
    instantiated: &BTreeSet<String>,
    rta_sound: bool,
) -> Option<String> {
    let candidates = transitive_subclasses(base_class, subclasses);
    let mut live_targets: BTreeSet<&str> = BTreeSet::new();
    for cls in &candidates {
        if rta_sound && !instantiated.contains(cls) {
            continue;
        }
        let layout = type_layouts.get(cls)?;
        let slot = layout.vtable_slots.get(vtable_slot)?;
        live_targets.insert(slot.target_func.as_str());
        if live_targets.len() > 1 {
            return None;
        }
    }
    if live_targets.len() == 1 {
        live_targets.into_iter().next().map(|s| s.to_string())
    } else {
        None
    }
}

/// Rewrites `func.blocks[block_idx].instructions[inst_idx]` from a monomorphic
/// `VirtualCall` into an explicit `if receiver == 0 { talqor_null_obj_error() } else { Call }`
/// diamond so Rule D2 devirtualization preserves deterministic null-receiver traps
/// even when the monomorphic callee is a no-op that never dereferences `self` (ADR 0015 §4).
fn emit_null_guarded_direct_call(
    func: &mut MidFunction,
    block_idx: usize,
    inst_idx: usize,
    receiver: MidOperand,
    target_func: String,
    args: Vec<MidOperand>,
    ret_ty: TyKind,
) -> bool {
    let orig_inst = func.blocks[block_idx].instructions[inst_idx].clone();
    let needs_result_merge = orig_inst.ty != TyKind::Void;
    let zero_op = if needs_result_merge {
        let Some(z) = typed_zero_operand(&orig_inst.ty) else {
            return false;
        };
        Some(z)
    } else {
        None
    };

    let head_block_id = func.blocks[block_idx].id;
    let null_block_id = func.blocks.len() as BlockId;
    let dispatch_block_id = null_block_id + 1;
    let done_block_id = null_block_id + 2;

    let is_null_local = func.source_locals.len() as LocalId;
    func.source_locals.push(MirLocal {
        id: is_null_local,
        name: format!("__devirt_null_{}", is_null_local),
        ty: TyKind::Bool,
    });
    let err_local = func.source_locals.len() as LocalId;
    func.source_locals.push(MirLocal {
        id: err_local,
        name: format!("__devirt_err_{}", err_local),
        ty: TyKind::Void,
    });

    let mut alloc_val = |ty: TyKind, source_local: Option<LocalId>, definition| -> MidValueId {
        let id = func.values.len() as MidValueId;
        func.values.push(MidValue {
            id,
            ty,
            source_local,
            definition,
        });
        id
    };

    let is_null_vid = alloc_val(
        TyKind::Bool,
        Some(is_null_local),
        MidValueDefinition::Instruction {
            block: head_block_id,
            index: inst_idx,
        },
    );
    let err_vid = alloc_val(
        TyKind::Void,
        Some(err_local),
        MidValueDefinition::Instruction {
            block: null_block_id,
            index: 0,
        },
    );

    let mut null_insts = vec![MidInstruction {
        result: err_vid,
        source_local: err_local,
        ty: TyKind::Void,
        rvalue: MidRValue::RuntimeCall {
            func: "talqor_null_obj_error".to_string(),
            args: Vec::new(),
            arg_types: Vec::new(),
            ret_ty: TyKind::Void,
        },
        effect: MidEffectKind::Control,
        effect_flow: None,
    }];

    let (dispatch_insts, done_params) = if let Some(z) = zero_op {
        let zero_vid = alloc_val(
            orig_inst.ty.clone(),
            Some(orig_inst.source_local),
            MidValueDefinition::Instruction {
                block: null_block_id,
                index: 1,
            },
        );
        null_insts.push(MidInstruction {
            result: zero_vid,
            source_local: orig_inst.source_local,
            ty: orig_inst.ty.clone(),
            rvalue: MidRValue::Use(z),
            effect: MidEffectKind::Pure,
            effect_flow: None,
        });

        let call_vid = alloc_val(
            orig_inst.ty.clone(),
            Some(orig_inst.source_local),
            MidValueDefinition::Instruction {
                block: dispatch_block_id,
                index: 0,
            },
        );
        let dispatch_inst = MidInstruction {
            result: call_vid,
            source_local: orig_inst.source_local,
            ty: orig_inst.ty.clone(),
            rvalue: MidRValue::Call {
                func: target_func,
                args,
                ret_ty,
            },
            effect: orig_inst.effect,
            effect_flow: None,
        };
        let done_param = MidBlockParam {
            value: orig_inst.result,
            source_local: orig_inst.source_local,
            ty: orig_inst.ty.clone(),
            incoming: vec![
                (null_block_id, MidOperand::value(zero_vid, orig_inst.ty.clone())),
                (
                    dispatch_block_id,
                    MidOperand::value(call_vid, orig_inst.ty.clone()),
                ),
            ],
        };
        (vec![dispatch_inst], vec![done_param])
    } else {
        let dispatch_inst = MidInstruction {
            result: orig_inst.result,
            source_local: orig_inst.source_local,
            ty: orig_inst.ty.clone(),
            rvalue: MidRValue::Call {
                func: target_func,
                args,
                ret_ty,
            },
            effect: orig_inst.effect,
            effect_flow: None,
        };
        (vec![dispatch_inst], Vec::new())
    };

    // Split `func.blocks[block_idx]` into `head` + `is_null`, then append `null_bb`,
    // `dispatch_bb`, and `done_bb` (containing the remaining tail instructions).
    let mut tail_insts = func.blocks[block_idx].instructions.split_off(inst_idx);
    tail_insts.remove(0); // remove original VirtualCall
    func.blocks[block_idx].instructions.push(MidInstruction {
        result: is_null_vid,
        source_local: is_null_local,
        ty: TyKind::Bool,
        rvalue: MidRValue::BinaryOp(
            BinaryOp::Eq,
            receiver,
            MidOperand {
                ty: TyKind::Int64,
                kind: MidOperandKind::ConstInt(0),
            },
            TyKind::Bool,
        ),
        effect: MidEffectKind::Pure,
        effect_flow: None,
    });
    let orig_term = std::mem::replace(
        &mut func.blocks[block_idx].terminator,
        MidTerminator::Branch {
            cond: MidOperand::value(is_null_vid, TyKind::Bool),
            then_block: null_block_id,
            else_block: dispatch_block_id,
        },
    );

    for succ in terminator_successors(&orig_term) {
        if let Some(sb) = func.blocks.get_mut(succ as usize) {
            for p in &mut sb.params {
                for (pred, _) in &mut p.incoming {
                    if *pred == head_block_id {
                        *pred = done_block_id;
                    }
                }
            }
        }
    }

    func.blocks.push(MidBlock {
        id: null_block_id,
        params: Vec::new(),
        effect_param: None,
        instructions: null_insts,
        terminator: MidTerminator::Goto(done_block_id),
    });
    func.blocks.push(MidBlock {
        id: dispatch_block_id,
        params: Vec::new(),
        effect_param: None,
        instructions: dispatch_insts,
        terminator: MidTerminator::Goto(done_block_id),
    });
    func.blocks.push(MidBlock {
        id: done_block_id,
        params: done_params,
        effect_param: None,
        instructions: tail_insts,
        terminator: orig_term,
    });
    true
}

/// Computes SSA values whose exact dynamic class is statically known from
/// `talqor_obj_alloc_fixed` / `talqor_obj_alloc_meta` sites (propagated through
/// `MidRValue::Use` copy chains and uniform `MidBlockParam` merges, ADR 0015 §4 Rule D1).
fn analyze_exact_alloc_classes(
    func: &MidFunction,
    type_id_to_class: &HashMap<i64, String>,
) -> HashMap<MidValueId, String> {
    let mut exact: HashMap<MidValueId, String> = HashMap::new();
    let mut changed = true;
    while changed {
        changed = false;
        for block in &func.blocks {
            for param in &block.params {
                if exact.contains_key(&param.value) || param.incoming.is_empty() {
                    continue;
                }
                let mut unified: Option<&String> = None;
                let mut all_same = true;
                for (_, op) in &param.incoming {
                    let MidOperandKind::Value(src) = op.kind else {
                        all_same = false;
                        break;
                    };
                    let Some(cls) = exact.get(&src) else {
                        all_same = false;
                        break;
                    };
                    match unified {
                        None => unified = Some(cls),
                        Some(prev) if prev == cls => {}
                        Some(_) => {
                            all_same = false;
                            break;
                        }
                    }
                }
                if all_same {
                    if let Some(cls) = unified.cloned() {
                        exact.insert(param.value, cls);
                        changed = true;
                    }
                }
            }
            for inst in &block.instructions {
                if exact.contains_key(&inst.result) {
                    continue;
                }
                match &inst.rvalue {
                    MidRValue::RuntimeCall { func, args, .. }
                        if func == "talqor_intrinsic_obj_alloc_fixed"
                            || func == "talqor_obj_alloc_fixed"
                            || func == "talqor_obj_alloc_meta" =>
                    {
                        if let Some(MidOperandKind::ConstInt(tid)) = args.first().map(|a| &a.kind)
                        {
                            if let Some(cls) = type_id_to_class.get(tid) {
                                exact.insert(inst.result, cls.clone());
                                changed = true;
                            }
                        }
                    }
                    MidRValue::Use(op) => {
                        if let MidOperandKind::Value(src) = op.kind {
                            if let Some(cls) = exact.get(&src).cloned() {
                                exact.insert(inst.result, cls);
                                changed = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    exact
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{
        MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt,
        MirTerminator, MirVtableSlot,
    };

    fn make_hierarchy_layouts() -> BTreeMap<String, MirTypeLayout> {
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Base".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: vec![
                    MirVtableSlot {
                        slot_idx: 0,
                        method_name: "ping".to_string(),
                        declaring_class: "Base".to_string(),
                        target_func: "Base_ping".to_string(),
                    },
                    MirVtableSlot {
                        slot_idx: 1,
                        method_name: "fixed".to_string(),
                        declaring_class: "Base".to_string(),
                        target_func: "Base_fixed".to_string(),
                    },
                ],
                name: "Base".to_string(),
                type_id: 1,
                is_structure: false,
                header_bytes: 24,
                num_slots: 0,
                byte_size: 24,
                flags: 0,
                slot_tags: Vec::new(),
                fields: Vec::new(),
            },
        );
        layouts.insert(
            "SubA".to_string(),
            MirTypeLayout {
                super_class: Some("Base".to_string()),
                vtable_slots: vec![
                    MirVtableSlot {
                        slot_idx: 0,
                        method_name: "ping".to_string(),
                        declaring_class: "Base".to_string(),
                        target_func: "SubA_ping".to_string(),
                    },
                    MirVtableSlot {
                        slot_idx: 1,
                        method_name: "fixed".to_string(),
                        declaring_class: "Base".to_string(),
                        target_func: "Base_fixed".to_string(),
                    },
                ],
                name: "SubA".to_string(),
                type_id: 2,
                is_structure: false,
                header_bytes: 24,
                num_slots: 0,
                byte_size: 24,
                flags: 0,
                slot_tags: Vec::new(),
                fields: Vec::new(),
            },
        );
        layouts.insert(
            "SubB".to_string(),
            MirTypeLayout {
                super_class: Some("Base".to_string()),
                vtable_slots: vec![
                    MirVtableSlot {
                        slot_idx: 0,
                        method_name: "ping".to_string(),
                        declaring_class: "Base".to_string(),
                        target_func: "SubB_ping".to_string(),
                    },
                    MirVtableSlot {
                        slot_idx: 1,
                        method_name: "fixed".to_string(),
                        declaring_class: "Base".to_string(),
                        target_func: "Base_fixed".to_string(),
                    },
                ],
                name: "SubB".to_string(),
                type_id: 3,
                is_structure: false,
                header_bytes: 24,
                num_slots: 0,
                byte_size: 24,
                flags: 0,
                slot_tags: Vec::new(),
                fields: Vec::new(),
            },
        );
        layouts
    }

    fn stub_method(name: &str, cls: &str, ret_val: i64) -> MirFunction {
        let ty = TyKind::Class(cls.to_string());
        MirFunction {
            name: name.to_string(),
            sig: MirFuncSig {
                params: vec![ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "self".to_string(),
                ty,
            }],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![],
                terminator: Some(MirTerminator::Return(MirOperand::ConstInt(ret_val))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    #[test]
    fn devirt_handles_exact_alloc_rta_singleton_null_guard_and_fail_closed_cha() {
        let layouts = make_hierarchy_layouts();
        let base_ty = TyKind::Class("Base".to_string());
        let suba_ty = TyKind::Class("SubA".to_string());

        // Caller allocates ONLY `SubA` (type_id = 2), then calls:
        // 1) exact-alloc `a.ping()` (Rule D1 -> direct `SubA_ping`, no extra null guard)
        // 2) param `p.ping()` (Rule D2 via RTA since only `SubA` is instantiated -> `SubA_ping` + null guard)
        // 3) param `p.fixed()` (Rule D2 via CHA since all overrides map to `Base_fixed` + null guard)
        let caller = MirFunction {
            name: "caller".to_string(),
            sig: MirFuncSig {
                params: vec![base_ty.clone()],
                return_ty: TyKind::Int64,
            },
            locals: vec![
                MirLocal {
                    id: 0,
                    name: "p".to_string(),
                    ty: base_ty.clone(),
                },
                MirLocal {
                    id: 1,
                    name: "a".to_string(),
                    ty: suba_ty.clone(),
                },
                MirLocal {
                    id: 2,
                    name: "r1".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 3,
                    name: "r2".to_string(),
                    ty: TyKind::Int64,
                },
                MirLocal {
                    id: 4,
                    name: "r3".to_string(),
                    ty: TyKind::Int64,
                },
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            args: vec![MirOperand::ConstInt(2), MirOperand::ConstInt(0)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: suba_ty.clone(),
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::VirtualCall {
                            receiver: MirOperand::Local(1),
                            base_class: "Base".to_string(),
                            vtable_slot: 0,
                            args: vec![MirOperand::Local(1)],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        3,
                        MirRValue::VirtualCall {
                            receiver: MirOperand::Local(0),
                            base_class: "Base".to_string(),
                            vtable_slot: 0,
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::VirtualCall {
                            receiver: MirOperand::Local(0),
                            base_class: "Base".to_string(),
                            vtable_slot: 1,
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(4))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut mod_rta = MidModule {
            functions: vec![
                MidFunction::from_mir(&caller).unwrap(),
                MidFunction::from_mir(&stub_method("Base_ping", "Base", 1)).unwrap(),
                MidFunction::from_mir(&stub_method("SubA_ping", "SubA", 2)).unwrap(),
                MidFunction::from_mir(&stub_method("SubB_ping", "SubB", 3)).unwrap(),
                MidFunction::from_mir(&stub_method("Base_fixed", "Base", 9)).unwrap(),
            ],
            moved_locals: vec![HashSet::new(); 5],
            type_layouts: layouts.clone(),
            bce_proofs: BTreeMap::new(),
        };

        let (changed, stats) = run_mid_devirt_with_stats(&mut mod_rta);
        assert!(stats.rta_enabled);
        assert_eq!(stats.total_virtual_calls, 3);
        assert_eq!(stats.devirtualized_exact_alloc, 1);
        assert_eq!(stats.devirtualized_monomorphic, 2);
        assert_eq!(stats.residual_virtual_calls, 0);
        assert!(changed[0]);
        mod_rta.functions[0].verify().expect("devirt MidFunction must verify");
        let has_null_guard = mod_rta.functions[0]
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .any(|i| matches!(&i.rvalue, MidRValue::RuntimeCall { func, .. } if func == "talqor_null_obj_error"));
        assert!(
            has_null_guard,
            "Rule D2 devirtualization on unproven receiver must preserve talqor_null_obj_error guard"
        );

        // Now add a `talqor_obj_new` dynamic allocation in a helper function:
        // RTA must fail closed to pure CHA! Then:
        // - `a.ping()` still devirtualizes via Rule D1 (exact alloc)
        // - `p.fixed()` still devirtualizes via CHA (all subclasses map slot 1 -> `Base_fixed`)
        // - `p.ping()` MUST stay residual `VirtualCall` (Base/SubA/SubB disagree under CHA!)
        let dyn_helper = MirFunction {
            name: "dyn_alloc".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Object,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "o".to_string(),
                ty: TyKind::Object,
            }],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_new".to_string(),
                        args: vec![MirOperand::ConstInt(99)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Object,
                    },
                )],
                terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mut mod_cha = MidModule {
            functions: vec![
                MidFunction::from_mir(&caller).unwrap(),
                MidFunction::from_mir(&dyn_helper).unwrap(),
                MidFunction::from_mir(&stub_method("Base_ping", "Base", 1)).unwrap(),
                MidFunction::from_mir(&stub_method("SubA_ping", "SubA", 2)).unwrap(),
                MidFunction::from_mir(&stub_method("SubB_ping", "SubB", 3)).unwrap(),
                MidFunction::from_mir(&stub_method("Base_fixed", "Base", 9)).unwrap(),
            ],
            moved_locals: vec![HashSet::new(); 6],
            type_layouts: layouts,
            bce_proofs: BTreeMap::new(),
        };

        let (_, cha_stats) = run_mid_devirt_with_stats(&mut mod_cha);
        assert!(!cha_stats.rta_enabled, "talqor_obj_new must disable RTA");
        assert_eq!(cha_stats.devirtualized_exact_alloc, 1);
        assert_eq!(cha_stats.devirtualized_monomorphic, 1);
        assert_eq!(cha_stats.residual_virtual_calls, 1);
        mod_cha.functions[0].verify().expect("CHA MidFunction must verify");
    }
}
