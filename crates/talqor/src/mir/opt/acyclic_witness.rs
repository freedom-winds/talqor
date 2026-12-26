//! Layer 3 static `AcyclicStoreWitness` emitter and compiler-side SSCC statistics (ADR 0014 §4.3).
//!
//! Scans every mutable strong-reference heap store site in a verified `LowFunction`,
//! classifies it in strict priority order:
//!   `LeafVal` > `DiffScc` > `FreshDisjoint` > `UniqueOwnedDisjoint` > emitted (residual barrier),
//! strictly enforcing Guardrails A & B (never eliding `Borrowed` receivers, self-stores `x.f = x`,
//! `Copy`-aliased operands, `weak`-downgraded values, or open/dynamic `Any` / `list[any]` loops).
//!
//! When `mode` is `SsccElisionMode::Full`, all 4 rules run and emitted
//! `LowProofKind::AcyclicStoreWitness` entries are machine-checked via
//! `LowFunction::attach_verified_proofs`. The 5-tier ablation ladder enables:
//!   - `SsccElisionMode::Off` (`--sscc-elision=none` / `--no-sscc-elision`): 0 rules
//!   - `SsccElisionMode::TypeSccOnly` (`--sscc-elision=type-scc`): `DiffScc` only
//!   - `SsccElisionMode::TypeSccLeaf` (`--sscc-elision=type-scc-leaf`): `DiffScc + LeafVal`
//!   - `SsccElisionMode::TypeSccLeafFresh` (`--sscc-elision=type-scc-leaf-fresh`):
//!     `DiffScc + LeafVal + FreshDisjoint`
//!   - `SsccElisionMode::Full` (`--sscc-elision=full`): all 4 rules.

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::time::Instant;

use crate::hir::TyKind;
use crate::mir::low::low_prepare::SsccElisionMode;
use crate::mir::low::{
    AcyclicWitnessReason, ArgumentAccess, LowCallee, LowFunction, LowInstruction, LowOp,
    LowOperand, LowOperandKind, LowPointerKind, LowProof, LowProofDefinition, LowProofId,
    LowProofKind, LowTerminator, LowType, LowValueDefinition, LowValueId, MayNotAliasReason,
    ModuleCallAbiMap, ParamOwnership, ReturnOwnership, SccId, SsccCompileStats, TaskOp, TextOp,
    SCC_ID_UNIVERSAL,
};
use crate::mir::mid::MidFunction;
use crate::mir::{BlockId, MirFieldStorageKind, MirTypeLayout};
use crate::runtime::{
    is_cycle_capable_elem_tag, HAZARD_SITE_BORROWED_RECV, HAZARD_SITE_ELIDED,
    HAZARD_SITE_UNOWNED_RECV, HAZARD_SITE_WOULD_ELIDE_BORROWED, HAZARD_SITE_WOULD_ELIDE_NOSELF,
    META_HAS_DYNAMIC_TAGS, META_MAY_CYCLE, TAG_BOOL, TAG_FLOAT, TAG_INT, TAG_NONE, TAG_STRING,
    TAG_TENSOR, TAG_VECTOR, TAG_WEAK,
};

use super::type_scc::TypeSccGraph;

/// Fine-grained assumption mask for Phase 7B TCB ablation (Arm C) and per-site
/// counterfactual fallback re-verification (`--sscc-tcb-audit-json`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct WitnessAssumptionMask {
    /// Conservatively treat inter-procedural `ArgumentAccess` (`None`/`Read`/`Write`/`ReadWrite`)
    /// on `Direct`/`Virtual`/`Closure` calls as `Capture`.
    pub mask_argument_access: bool,
    /// Conservatively treat `returns_fresh` / `ReturnOwnership::Fresh` on
    /// `Direct`/`Virtual`/`Closure` calls as non-fresh (`ReturnOwnership::Owned`).
    pub mask_returns_fresh: bool,
    /// Disable the known runtime allocator whitelist (`is_known_allocator_runtime`).
    pub mask_allocator_whitelist: bool,
    /// Conservatively treat formal parameter `ParamOwnership::MoveUnique` as `Move`
    /// (diagnostic sensitivity check only).
    pub mask_param_move_unique: bool,
}

impl WitnessAssumptionMask {
    pub const PRODUCTION: Self = Self {
        mask_argument_access: false,
        mask_returns_fresh: false,
        mask_allocator_whitelist: false,
        mask_param_move_unique: false,
    };

    /// Arm C (`type-local-ownership`): keep intra-procedural `param_ownership` and
    /// local runtime allocators, but mask inter-procedural `call_abis` summaries
    /// (`ArgumentAccess` -> `Capture`, `returns_fresh` -> `false`).
    pub const LOCAL_ONLY: Self = Self {
        mask_argument_access: true,
        mask_returns_fresh: true,
        mask_allocator_whitelist: false,
        mask_param_move_unique: false,
    };
}

/// Bitmask constants for the 4 independent SSCC elision rules (Table 4 deepening).
pub const RULE_BIT_LEAF: u8 = 1 << 0;
pub const RULE_BIT_DIFFSCC: u8 = 1 << 1;
pub const RULE_BIT_FRESH: u8 = 1 << 2;
pub const RULE_BIT_UNIQUE: u8 = 1 << 3;

/// Per-site counterfactual TCB audit record produced by [`audit_function_tcb`].
#[derive(Debug, Clone)]
pub struct SiteTcbAudit {
    pub site_id: Option<u32>,
    pub function: String,
    pub block_id: BlockId,
    pub inst_idx: usize,
    pub owner_type: Option<String>,
    pub field_or_op: String,
    pub is_inline_struct: bool,
    pub eligible_for_proof: bool,
    /// 4-bit mask of all rules that pass `classify` + `low.verify()` in Arm D (`full`).
    pub rule_mask: u8,
    /// 4-bit mask of all rules that pass `classify` + `low.verify()` in Arm C (`type-local-ownership`).
    pub arm_c_rule_mask: u8,
    pub arm_a_rule: &'static str,
    pub arm_b_rule: &'static str,
    pub arm_b_rule_diffscc_first: &'static str,
    pub arm_c_rule: &'static str,
    pub arm_d_rule: &'static str,
    pub arm_d_rule_diffscc_first: &'static str,
    pub tier_diffscc_elided: bool,
    pub tier_leaf_elided: bool,
    pub tier_fresh_elided: bool,
    pub tier_full_elided: bool,
    pub requires_argument_access: bool,
    pub requires_returns_fresh: bool,
    pub requires_allocator_whitelist: bool,
    pub requires_interproc: bool,
    pub requires_param_move_unique: bool,
    pub fallback_without_argument_access: Option<&'static str>,
    pub fallback_without_returns_fresh: Option<&'static str>,
    pub fallback_without_allocator_whitelist: Option<&'static str>,
    pub fallback_without_interproc: Option<&'static str>,
    pub fallback_without_param_move_unique: Option<&'static str>,
    /// For each 3-bit mask `m in 0..8` (`bit0 = mask_argument_access`,
    /// `bit1 = mask_returns_fresh`, `bit2 = mask_allocator_whitelist`), the winning
    /// verified rule (under `LeafVal > DiffScc > FreshDisjoint > UniqueOwnedDisjoint`),
    /// or `None` if no valid verified proof survives under mask `m`.
    pub tcb_mask_verified_rules: [Option<&'static str>; 8],
}

/// Analyzes every mutable strong heap store site in `low`, optionally attaches verified
/// `AcyclicStoreWitness` proofs according to `mode`, and returns per-function
/// `SsccCompileStats`.
pub fn analyze_and_attach_witnesses(
    low: &mut LowFunction,
    mid: &MidFunction,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    mode: SsccElisionMode,
) -> Result<SsccCompileStats, String> {
    analyze_and_attach_witnesses_with_hazards(low, mid, sccs, call_abis, mode, None, false)
}

/// Extended witness analyzer supporting Phase Fix-5A Experiment 4:
/// - `unsafe_hazard == Some(SsccUnsafeHazard::NoSelfCheck)`: records sites where receiver is
///   `Fresh` or `UniqueOwned` (passing all Guardrail A + dominance + escape checks) and only
///   Guardrail B (`MayNotAlias`) prevented elision into `low.unsafe_hazard_elided_sites`.
/// - `record_hazard_shadow`: records static `HAZARD_SITE_*` flags for every store site into
///   `low.hazard_site_flags` (used by `--sscc-hazard-shadow` / `TALQOR_HAZARD_SHADOW_JSON`).
pub fn analyze_and_attach_witnesses_with_hazards(
    low: &mut LowFunction,
    mid: &MidFunction,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    mode: SsccElisionMode,
    unsafe_hazard: Option<crate::SsccUnsafeHazard>,
    record_hazard_shadow: bool,
) -> Result<SsccCompileStats, String> {
    let (stats, _, _) = analyze_and_attach_witnesses_timed(
        low,
        mid,
        sccs,
        call_abis,
        mode,
        unsafe_hazard,
        record_hazard_shadow,
        false,
    )?;
    Ok(stats)
}

/// Timed variant separating SSCC static witness analysis microseconds from `LowVerifier`
/// microseconds, with opt-in `skip_low_verifier` (`--no-low-verifier` Experiment B ablation).
#[allow(clippy::too_many_arguments)]
pub fn analyze_and_attach_witnesses_timed(
    low: &mut LowFunction,
    _mid: &MidFunction,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    mode: SsccElisionMode,
    unsafe_hazard: Option<crate::SsccUnsafeHazard>,
    record_hazard_shadow: bool,
    skip_low_verifier: bool,
) -> Result<(SsccCompileStats, u64, u64), String> {
    let mut stats = SsccCompileStats::ZERO;
    if low.blocks.is_empty() {
        return Ok((stats, 0, 0));
    }

    let analysis_t0 = Instant::now();
    let emit_proofs = mode.is_enabled();
    let (predecessors, dominators) = if emit_proofs || record_hazard_shadow {
        compute_low_cfg_and_dom(low)
    } else {
        (Vec::new(), Vec::new())
    };
    let mut proofs: Vec<LowProof> = Vec::new();
    let mut unsafe_no_self_sites: Vec<(BlockId, usize)> = Vec::new();
    let mut shadow_flags_out: Vec<((BlockId, usize), u64)> = Vec::new();
    let mask = if mode.allows_interproc_call_summaries() {
        WitnessAssumptionMask::PRODUCTION
    } else {
        WitnessAssumptionMask::LOCAL_ONLY
    };
    let collect_no_self = unsafe_hazard == Some(crate::SsccUnsafeHazard::NoSelfCheck);

    for block in &low.blocks {
        for (inst_idx, instruction) in block.instructions.iter().enumerate() {
            let Some(site) = classify_store_site(low, sccs, instruction) else {
                continue;
            };

            if !emit_proofs {
                stats.emitted = stats.emitted.saturating_add(1);
                if record_hazard_shadow {
                    let hflags = compute_static_hazard_flags(
                        low,
                        call_abis,
                        &predecessors,
                        &dominators,
                        block.id,
                        inst_idx,
                        &site,
                        false,
                        mask,
                    );
                    shadow_flags_out.push(((block.id, inst_idx), hflags));
                }
                continue;
            }

            // R1 requires a strong heap pointer receiver (not StructSlot, Weak, Void, or erased I64)
            // and a valid input effect token.
            if site.receiver.ty == LowType::Void
                || !matches!(
                    site.receiver.ty,
                    LowType::Pointer(kind)
                        if !matches!(kind, LowPointerKind::StructSlot | LowPointerKind::Weak)
                )
            {
                stats.emitted = stats.emitted.saturating_add(1);
                continue;
            }
            let Some(effect_flow) = instruction.effect_flow else {
                stats.emitted = stats.emitted.saturating_add(1);
                continue;
            };

            let classified = classify_witness(
                low,
                sccs,
                call_abis,
                &predecessors,
                &dominators,
                block.id,
                inst_idx,
                &site,
                mode,
                mask,
            );

            match classified {
                Some((reason, value_op)) => {
                    match &reason {
                        AcyclicWitnessReason::LeafVal => {
                            stats.eliminated_leaf = stats.eliminated_leaf.saturating_add(1);
                        }
                        AcyclicWitnessReason::DiffScc { .. } => {
                            stats.eliminated_diffscc = stats.eliminated_diffscc.saturating_add(1);
                        }
                        AcyclicWitnessReason::FreshDisjoint { .. } => {
                            stats.eliminated_fresh = stats.eliminated_fresh.saturating_add(1);
                        }
                        AcyclicWitnessReason::UniqueOwnedDisjoint { .. } => {
                            stats.eliminated_unique = stats.eliminated_unique.saturating_add(1);
                        }
                    }
                    proofs.push(LowProof {
                        id: 0 as LowProofId, // Reassigned densely by `attach_verified_proofs`.
                        kind: LowProofKind::AcyclicStoreWitness {
                            receiver: site.receiver,
                            value: value_op,
                            effect_token: effect_flow.input,
                            reason,
                        },
                        definition: LowProofDefinition {
                            block: block.id,
                            instruction: inst_idx,
                        },
                    });
                    if record_hazard_shadow {
                        shadow_flags_out.push(((block.id, inst_idx), HAZARD_SITE_ELIDED));
                    }
                }
                None => {
                    let hflags = if collect_no_self || record_hazard_shadow {
                        compute_static_hazard_flags(
                            low,
                            call_abis,
                            &predecessors,
                            &dominators,
                            block.id,
                            inst_idx,
                            &site,
                            false,
                            mask,
                        )
                    } else {
                        0
                    };
                    if record_hazard_shadow {
                        shadow_flags_out.push(((block.id, inst_idx), hflags));
                    }
                    if collect_no_self && (hflags & HAZARD_SITE_WOULD_ELIDE_NOSELF) != 0 {
                        unsafe_no_self_sites.push((block.id, inst_idx));
                        stats.eliminated_fresh = stats.eliminated_fresh.saturating_add(1);
                    } else {
                        stats.emitted = stats.emitted.saturating_add(1);
                    }
                }
            }
        }
    }

    if record_hazard_shadow {
        for (site_key, flags) in shadow_flags_out {
            low.hazard_site_flags.insert(site_key, flags);
        }
    }
    if collect_no_self {
        for site_key in unsafe_no_self_sites {
            low.unsafe_hazard_elided_sites.insert(site_key);
        }
    }

    let analysis_us = analysis_t0.elapsed().as_micros().min(u64::MAX as u128) as u64;
    let mut verify_us = 0u64;
    if emit_proofs && !proofs.is_empty() {
        if skip_low_verifier {
            low.attach_proofs_unchecked(proofs);
        } else {
            let verify_t0 = Instant::now();
            low.attach_verified_proofs_with_unsafe_hazard(proofs, unsafe_hazard)?;
            verify_us = verify_t0.elapsed().as_micros().min(u64::MAX as u128) as u64;
        }
    }

    Ok((stats, analysis_us, verify_us))
}

/// Static Guardrail A (`Borrowed`/unowned receiver) & Guardrail B (`Fresh`/`UniqueOwned`
/// missing `MayNotAlias(u, v)`) classifier for residual store sites.
#[allow(clippy::too_many_arguments)]
fn compute_static_hazard_flags(
    low: &LowFunction,
    call_abis: Option<&ModuleCallAbiMap>,
    predecessors: &[BTreeSet<BlockId>],
    dominators: &[BTreeSet<BlockId>],
    site_block: BlockId,
    site_index: usize,
    site: &StoreSiteInfo,
    is_elided: bool,
    mask: WitnessAssumptionMask,
) -> u64 {
    if is_elided {
        return HAZARD_SITE_ELIDED;
    }
    let mut flags: u64 = 0;
    if site.is_fill_result {
        return flags;
    }
    let LowOperandKind::Value(rx_raw) = site.receiver.kind else {
        return flags;
    };
    let rx = strip_copy_aliases(low, rx_raw);
    let Some(rx_val) = low.values.get(rx as usize) else {
        return flags;
    };

    // Guardrail B check: does receiver pass Fresh or UniqueOwned (all checks EXCEPT MayNotAlias)?
    let fresh_rx_ok = match rx_val.definition {
        LowValueDefinition::Instruction { block: ab, index: ai } => low
            .blocks
            .get(ab as usize)
            .and_then(|b| b.instructions.get(ai))
            .is_some_and(|alloc_inst| {
                is_fresh_alloc_instruction(alloc_inst, call_abis, mask)
                    && strictly_dominates(dominators, ab, ai, site_block, site_index)
                    && value_unescaped_between(
                        low,
                        predecessors,
                        rx,
                        Some((ab, ai)),
                        site_block,
                        site_index,
                        false,
                        mask,
                    )
            }),
        _ => false,
    };
    let unique_rx_ok = match rx_val.definition {
        LowValueDefinition::Parameter { index } => {
            !mask.mask_param_move_unique
                && low.signature.param_ownership.get(index).copied()
                    == Some(ParamOwnership::MoveUnique)
                && value_unescaped_between(
                    low,
                    predecessors,
                    rx,
                    None,
                    site_block,
                    site_index,
                    true,
                    mask,
                )
        }
        LowValueDefinition::Instruction { block: ab, index: ai } => low
            .blocks
            .get(ab as usize)
            .and_then(|b| b.instructions.get(ai))
            .is_some_and(|inst| {
                is_fresh_alloc_instruction(inst, call_abis, mask)
                    && strictly_dominates(dominators, ab, ai, site_block, site_index)
                    && value_unescaped_between(
                        low,
                        predecessors,
                        rx,
                        Some((ab, ai)),
                        site_block,
                        site_index,
                        true,
                        mask,
                    )
            }),
        LowValueDefinition::ZeroInit | LowValueDefinition::BlockParam { .. } => false,
    };
    if matches!(site.value, StoreValue::Operand { .. }) && (fresh_rx_ok || unique_rx_ok) {
        flags |= HAZARD_SITE_WOULD_ELIDE_NOSELF;
    }

    // Guardrail A static audit: unowned / Borrowed receiver sites.
    match rx_val.definition {
        LowValueDefinition::Parameter { index } => {
            let own = low.signature.param_ownership.get(index).copied();
            if own == Some(ParamOwnership::Borrowed) {
                flags |= HAZARD_SITE_BORROWED_RECV | HAZARD_SITE_UNOWNED_RECV;
                if value_unescaped_between(
                    low,
                    predecessors,
                    rx,
                    None,
                    site_block,
                    site_index,
                    true,
                    mask,
                ) {
                    flags |= HAZARD_SITE_WOULD_ELIDE_BORROWED;
                }
            } else if own != Some(ParamOwnership::MoveUnique) {
                flags |= HAZARD_SITE_UNOWNED_RECV;
            }
        }
        LowValueDefinition::Instruction { .. } => {
            if !fresh_rx_ok && !unique_rx_ok {
                flags |= HAZARD_SITE_UNOWNED_RECV;
            }
        }
        LowValueDefinition::BlockParam { .. } => {
            flags |= HAZARD_SITE_UNOWNED_RECV;
        }
        LowValueDefinition::ZeroInit => {}
    }

    flags
}

// ---------------------------------------------------------------------------
// Store-site recognition (mirrors `low.rs::acyclic_store_site`)
// ---------------------------------------------------------------------------

enum StoreValue {
    Operand {
        value: LowOperand,
        /// Optional explicit runtime tag operand for tagged setters whose value is
        /// paired with a tag in the same call (`obj_store_ptr`, `obj_store_any`,
        /// `typed_list_store_ptr`, `list_set`, `tuple_set`, `typed_list_push_ptr`,
        /// `list_push`, `append`).
        dynamic_tag: Option<LowOperand>,
        /// True for untagged payload setters (`dict_set`, `list_push_reserved`,
        /// `task_set_result_i64`) whose raw `i64` payload must not be classified as
        /// `LeafVal` unless statically null (`0` / `ZeroInit`).
        untagged_i64_payload: bool,
        /// True when `LowVerifier` accepts `LeafVal` solely from a compile-time leaf
        /// `dynamic_tag` constant even if `value` is statically `TyKind::Any`
        /// (`talqor_intrinsic_obj_store_any`, `#161`).
        const_leaf_tag_overrides_any: bool,
    },
    /// Split tag-commit setter (`talqor_obj_set_tag` / `talqor_closure_set_env_tag`).
    TagCommit(LowOperand),
}

struct StoreSiteInfo {
    receiver: LowOperand,
    value: StoreValue,
    is_fill_result: bool,
}

fn is_known_leaf_runtime_tag(tag: i64) -> bool {
    matches!(
        tag,
        TAG_INT | TAG_FLOAT | TAG_BOOL | TAG_STRING | TAG_NONE | TAG_VECTOR | TAG_TENSOR | TAG_WEAK
    )
}

fn is_non_heap_receiver(ty: LowType) -> bool {
    matches!(
        ty,
        LowType::Pointer(LowPointerKind::StructSlot | LowPointerKind::Weak)
    )
}

fn classify_store_site(
    low: &LowFunction,
    sccs: &TypeSccGraph,
    instruction: &LowInstruction,
) -> Option<StoreSiteInfo> {
    match &instruction.op {
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } => match name.as_str() {
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_typed_list_store_ptr"
                if args.len() > 3 =>
            {
                if is_non_heap_receiver(args[0].ty) {
                    return None;
                }
                Some(StoreSiteInfo {
                    receiver: args[0].clone(),
                    value: StoreValue::Operand {
                        value: args[3].clone(),
                        dynamic_tag: Some(args[2].clone()),
                        untagged_i64_payload: false,
                        const_leaf_tag_overrides_any: false,
                    },
                    is_fill_result: false,
                })
            }
            "talqor_intrinsic_obj_store_any" if args.len() > 3 => {
                if is_non_heap_receiver(args[0].ty) {
                    return None;
                }
                Some(StoreSiteInfo {
                    receiver: args[0].clone(),
                    value: StoreValue::Operand {
                        value: args[2].clone(),
                        dynamic_tag: Some(args[3].clone()),
                        untagged_i64_payload: false,
                        const_leaf_tag_overrides_any: true,
                    },
                    is_fill_result: false,
                })
            }
            "talqor_list_set" | "talqor_tuple_set" if args.len() > 3 => Some(StoreSiteInfo {
                receiver: args[0].clone(),
                value: StoreValue::Operand {
                    value: args[3].clone(),
                    dynamic_tag: Some(args[2].clone()),
                    untagged_i64_payload: false,
                    const_leaf_tag_overrides_any: false,
                },
                is_fill_result: false,
            }),
            "talqor_dict_set" if args.len() > 3 => Some(StoreSiteInfo {
                receiver: args[0].clone(),
                value: StoreValue::Operand {
                    value: args[3].clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: true,
                    const_leaf_tag_overrides_any: false,
                },
                is_fill_result: false,
            }),
            "talqor_task_set_local_ptr" if args.len() > 3 => Some(StoreSiteInfo {
                receiver: args[0].clone(),
                value: StoreValue::Operand {
                    value: args[3].clone(),
                    dynamic_tag: Some(args[2].clone()),
                    untagged_i64_payload: false,
                    const_leaf_tag_overrides_any: false,
                },
                is_fill_result: false,
            }),
            // `#126` C1: split value halves `talqor_obj_set` / `talqor_closure_set_env` are
            // omitted so only the committing `*_set_tag` fires the SSCC witness barrier.
            "talqor_typed_list_push_ptr"
            | "talqor_list_push"
            | "talqor_intrinsic_list_push_reserved"
            | "talqor_append"
                if args.len() > 2 =>
            {
                if is_non_heap_receiver(args[0].ty) {
                    return None;
                }
                let dynamic_tag = if matches!(
                    name.as_str(),
                    "talqor_typed_list_push_ptr" | "talqor_list_push" | "talqor_append"
                ) {
                    Some(args[1].clone())
                } else {
                    None
                };
                Some(StoreSiteInfo {
                    receiver: args[0].clone(),
                    value: StoreValue::Operand {
                        value: args[2].clone(),
                        dynamic_tag: dynamic_tag.clone(),
                        untagged_i64_payload: dynamic_tag.is_none(),
                        const_leaf_tag_overrides_any: false,
                    },
                    is_fill_result: false,
                })
            }
            "talqor_task_set_result_i64" if args.len() > 2 => Some(StoreSiteInfo {
                receiver: args[0].clone(),
                value: StoreValue::Operand {
                    value: args[2].clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: true,
                    const_leaf_tag_overrides_any: false,
                },
                is_fill_result: false,
            }),
            "talqor_task_set_awaiting" if args.len() > 1 => Some(StoreSiteInfo {
                receiver: args[0].clone(),
                value: StoreValue::Operand {
                    value: args[1].clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: args[1].ty == LowType::I64,
                    const_leaf_tag_overrides_any: false,
                },
                is_fill_result: false,
            }),
            "talqor_obj_set_tag" | "talqor_closure_set_env_tag" if args.len() > 2 => {
                if is_non_heap_receiver(args[0].ty) {
                    return None;
                }
                Some(StoreSiteInfo {
                    receiver: args[0].clone(),
                    value: StoreValue::TagCommit(args[2].clone()),
                    is_fill_result: false,
                })
            }
            "talqor_typed_list_fill_i64" if args.len() > 1 => {
                let recv = LowOperand {
                    ty: instruction.ty,
                    kind: LowOperandKind::Value(instruction.result),
                };
                // Skip strictly scalar/leaf typed-list fills (not strong pointer stores).
                if source_ty(low, &recv).is_some_and(|ty| sccs.is_leaf_ty(ty)) {
                    return None;
                }
                Some(StoreSiteInfo {
                    receiver: recv,
                    value: StoreValue::Operand {
                        value: args[1].clone(),
                        dynamic_tag: Some(args[0].clone()),
                        untagged_i64_payload: false,
                        const_leaf_tag_overrides_any: false,
                    },
                    is_fill_result: true,
                })
            }
            "talqor_list_fill_dynamic" if args.len() > 1 => Some(StoreSiteInfo {
                receiver: LowOperand {
                    ty: instruction.ty,
                    kind: LowOperandKind::Value(instruction.result),
                },
                value: StoreValue::Operand {
                    value: args[1].clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: true,
                    const_leaf_tag_overrides_any: false,
                },
                is_fill_result: true,
            }),
            _ => None,
        },
        LowOp::Task(TaskOp::FrameStore { frame, value, .. }) => {
            if matches!(value.ty, LowType::I1 | LowType::F64 | LowType::Unit) {
                return None;
            }
            Some(StoreSiteInfo {
                receiver: frame.clone(),
                value: StoreValue::Operand {
                    value: value.clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: value.ty == LowType::I64,
                    const_leaf_tag_overrides_any: false,
                },
                is_fill_result: false,
            })
        }
        LowOp::BufferPushUnchecked { buffer, value, .. } => {
            // Skip strictly scalar typed-buffer pushes.
            let is_scalar = match value.ty {
                LowType::I1 | LowType::F64 | LowType::Unit => true,
                LowType::I64 => source_ty(low, value).is_some_and(|ty| {
                    matches!(ty.non_null(), TyKind::Int64 | TyKind::Bool | TyKind::None)
                }),
                _ => false,
            };
            if is_scalar {
                return None;
            }
            Some(StoreSiteInfo {
                receiver: buffer.clone(),
                value: StoreValue::Operand {
                    value: value.clone(),
                    dynamic_tag: None,
                    untagged_i64_payload: false,
                    const_leaf_tag_overrides_any: false,
                },
                is_fill_result: false,
            })
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Witness classification: LeafVal > DiffScc > FreshDisjoint > UniqueOwnedDisjoint
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn classify_witness(
    low: &LowFunction,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    predecessors: &[BTreeSet<BlockId>],
    dominators: &[BTreeSet<BlockId>],
    site_block: BlockId,
    site_index: usize,
    site: &StoreSiteInfo,
    mode: SsccElisionMode,
    mask: WitnessAssumptionMask,
) -> Option<(AcyclicWitnessReason, LowOperand)> {
    let allow_leaf = mode.allows_leaf();
    let allow_fresh = mode.allows_fresh();
    let allow_unique = mode.allows_unique();
    let candidates = classify_witness_all_rules(
        low,
        sccs,
        call_abis,
        predecessors,
        dominators,
        site_block,
        site_index,
        site,
        mask,
    );
    if allow_leaf {
        if let Some(hit) = candidates.leaf {
            return Some(hit);
        }
    }
    if let Some(hit) = candidates.diffscc {
        return Some(hit);
    }
    if allow_fresh {
        if let Some(hit) = candidates.fresh {
            return Some(hit);
        }
    }
    if allow_unique {
        if let Some(hit) = candidates.unique {
            return Some(hit);
        }
    }
    None
}

struct AllRuleCandidates {
    leaf: Option<(AcyclicWitnessReason, LowOperand)>,
    diffscc: Option<(AcyclicWitnessReason, LowOperand)>,
    fresh: Option<(AcyclicWitnessReason, LowOperand)>,
    unique: Option<(AcyclicWitnessReason, LowOperand)>,
}

/// Evaluates all 4 SSCC witness rules independently (no priority short-circuit)
/// under `mask`, enabling both exact rule-intersection attribution and
/// priority-ordered selection via [`classify_witness`].
#[allow(clippy::too_many_arguments)]
fn classify_witness_all_rules(
    low: &LowFunction,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    predecessors: &[BTreeSet<BlockId>],
    dominators: &[BTreeSet<BlockId>],
    site_block: BlockId,
    site_index: usize,
    site: &StoreSiteInfo,
    mask: WitnessAssumptionMask,
) -> AllRuleCandidates {
    let mut out = AllRuleCandidates {
        leaf: None,
        diffscc: None,
        fresh: None,
        unique: None,
    };
    match &site.value {
        StoreValue::TagCommit(tag_op) => {
            let is_const_leaf = matches!(
                tag_op.kind,
                LowOperandKind::ConstInt(tag)
                    if !is_cycle_capable_elem_tag(tag) && is_known_leaf_runtime_tag(tag)
            );
            if is_const_leaf {
                out.leaf = Some((AcyclicWitnessReason::LeafVal, tag_op.clone()));
            }
            out
        }
        StoreValue::Operand {
            value,
            dynamic_tag,
            untagged_i64_payload,
            const_leaf_tag_overrides_any,
        } => {
            // 1. LeafVal (falsifies Theorem 2.1(3)).
            let is_null = is_null_operand(low, value);
            let untagged_i64_blocked =
                *untagged_i64_payload && value.ty == LowType::I64 && !is_null;
            let is_const_leaf_tag = dynamic_tag.as_ref().is_some_and(|tag_op| {
                matches!(
                    tag_op.kind,
                    LowOperandKind::ConstInt(tag)
                        if !is_cycle_capable_elem_tag(tag) && is_known_leaf_runtime_tag(tag)
                )
            });
            let tag_allows_leaf = !untagged_i64_blocked
                && match dynamic_tag {
                    Some(_) => {
                        is_null
                            || matches!(
                                value.ty,
                                LowType::I1
                                    | LowType::F64
                                    | LowType::Unit
                                    | LowType::Pointer(
                                        LowPointerKind::String
                                            | LowPointerKind::Vector
                                            | LowPointerKind::Tensor
                                            | LowPointerKind::Weak
                                            | LowPointerKind::Exception
                                    )
                            )
                            || is_const_leaf_tag
                    }
                    None => true,
                };
            if tag_allows_leaf
                && (is_leaf_operand(low, sccs, value)
                    || (*const_leaf_tag_overrides_any && is_const_leaf_tag))
            {
                out.leaf = Some((AcyclicWitnessReason::LeafVal, value.clone()));
            }

            // `LowType::I64` paired with an untagged setter or a non-leaf/dynamic runtime tag
            // (e.g. `emit_copy_struct_at_offsets` loading `DynamicAny` / `ArcPtr` payloads into
            // `TyKind::Int64`) is type-erased and may hold an arbitrary heap pointer.
            let erased_i64_payload = value.ty == LowType::I64
                && !is_null
                && (*untagged_i64_payload || (dynamic_tag.is_some() && !is_const_leaf_tag));

            // 2. DiffScc (falsifies Theorem 2.1(1)).
            // Unconditionally reject `SCC_ID_UNIVERSAL` (`0`) on either side because
            // `v_top` collapses supertypes (`Any`, `Object`) and erased/unknown types
            // (which could dynamically hold a member of the same cyclic SCC, `#71` #1).
            let (rx_scc, rx_cyc) = operand_scc(low, sccs, &site.receiver);
            let (val_scc, val_cyc) = if erased_i64_payload {
                (SCC_ID_UNIVERSAL, true)
            } else {
                operand_scc(low, sccs, value)
            };
            if rx_scc != SCC_ID_UNIVERSAL
                && val_scc != SCC_ID_UNIVERSAL
                && !(rx_cyc && val_cyc && rx_scc == val_scc)
                && crate::mir::low::receiver_subtypes_safe_for_diff_scc(
                    source_ty(low, &site.receiver),
                    val_scc,
                    val_cyc,
                    &low.type_layouts,
                    sccs,
                )
            {
                let open_rx_ok =
                    !is_open_scc_type(low, &site.receiver) || (rx_scc == SCC_ID_UNIVERSAL && rx_cyc);
                let open_val_ok =
                    !is_open_scc_type(low, value) || (val_scc == SCC_ID_UNIVERSAL && val_cyc);
                if open_rx_ok && open_val_ok {
                    out.diffscc = Some((
                        AcyclicWitnessReason::DiffScc {
                            receiver_scc: rx_scc,
                            value_scc: val_scc,
                            receiver_cyclic: rx_cyc,
                            value_cyclic: val_cyc,
                        },
                        value.clone(),
                    ));
                }
            }

            // Fill-result receivers are defined at `site` itself; keep conservative for
            // FreshDisjoint / UniqueOwnedDisjoint unless strict dominance holds.
            if site.is_fill_result {
                return out;
            }

            let LowOperandKind::Value(rx_raw) = site.receiver.kind else {
                return out;
            };
            let rx = strip_copy_aliases(low, rx_raw);
            let Some(rx_val) = low.values.get(rx as usize) else {
                return out;
            };

            // 3. FreshDisjoint (falsifies Theorem 2.1(2); Guardrails A & B).
            if let LowValueDefinition::Instruction { block: ab, index: ai } = rx_val.definition {
                if let Some(alloc_inst) = low
                    .blocks
                    .get(ab as usize)
                    .and_then(|b| b.instructions.get(ai))
                {
                    if is_fresh_alloc_instruction(alloc_inst, call_abis, mask)
                        && strictly_dominates(dominators, ab, ai, site_block, site_index)
                        && value_unescaped_between(
                            low,
                            predecessors,
                            rx,
                            Some((ab, ai)),
                            site_block,
                            site_index,
                            false,
                            mask,
                        )
                    {
                        if let Some(non_alias) = find_may_not_alias(
                            low,
                            call_abis,
                            predecessors,
                            dominators,
                            rx,
                            &site.receiver,
                            value,
                            erased_i64_payload,
                            Some((ab, ai)),
                            site_block,
                            site_index,
                            mask,
                        ) {
                            out.fresh = Some((
                                AcyclicWitnessReason::FreshDisjoint {
                                    alloc_site: LowProofDefinition {
                                        block: ab,
                                        instruction: ai,
                                    },
                                    non_alias,
                                },
                                value.clone(),
                            ));
                        }
                    }
                }
            }

            // 4. UniqueOwnedDisjoint (falsifies Theorem 2.1(2); Guardrails A & B).
            let (is_unique, rx_alloc) = match rx_val.definition {
                LowValueDefinition::Parameter { index } => {
                    let ok = !mask.mask_param_move_unique
                        && low.signature.param_ownership.get(index).copied()
                            == Some(ParamOwnership::MoveUnique)
                        && value_unescaped_between(
                            low,
                            predecessors,
                            rx,
                            None,
                            site_block,
                            site_index,
                            true,
                            mask,
                        );
                    (ok, None)
                }
                LowValueDefinition::Instruction { block: ab, index: ai } => {
                    let ok = low
                        .blocks
                        .get(ab as usize)
                        .and_then(|b| b.instructions.get(ai))
                        .is_some_and(|inst| {
                            is_fresh_alloc_instruction(inst, call_abis, mask)
                                && strictly_dominates(dominators, ab, ai, site_block, site_index)
                                && value_unescaped_between(
                                    low,
                                    predecessors,
                                    rx,
                                    Some((ab, ai)),
                                    site_block,
                                    site_index,
                                    true,
                                    mask,
                                )
                        });
                    (ok, Some((ab, ai)))
                }
                LowValueDefinition::ZeroInit | LowValueDefinition::BlockParam { .. } => {
                    (false, None)
                }
            };

            if is_unique {
                if let Some(non_alias) = find_may_not_alias(
                    low,
                    call_abis,
                    predecessors,
                    dominators,
                    rx,
                    &site.receiver,
                    value,
                    erased_i64_payload,
                    rx_alloc,
                    site_block,
                    site_index,
                    mask,
                ) {
                    out.unique = Some((
                        AcyclicWitnessReason::UniqueOwnedDisjoint { non_alias },
                        value.clone(),
                    ));
                }
            }

            out
        }
    }
}

// ---------------------------------------------------------------------------
// LowVerifier-aligned structural predicates
// ---------------------------------------------------------------------------

fn low_successors(terminator: &LowTerminator) -> Vec<BlockId> {
    match *terminator {
        LowTerminator::Goto(target) => vec![target],
        LowTerminator::Branch {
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
        LowTerminator::Return(_) | LowTerminator::ReturnVoid => Vec::new(),
    }
}

fn compute_low_cfg_and_dom(low: &LowFunction) -> (Vec<BTreeSet<BlockId>>, Vec<BTreeSet<BlockId>>) {
    let n = low.blocks.len();
    let mut predecessors = vec![BTreeSet::new(); n];
    for block in &low.blocks {
        for succ in low_successors(&block.terminator) {
            if let Some(slot) = predecessors.get_mut(succ as usize) {
                slot.insert(block.id);
            }
        }
    }

    let all: BTreeSet<BlockId> = (0..n as BlockId).collect();
    let mut dom = vec![all.clone(); n];
    dom[0] = BTreeSet::from([0]);
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..n {
            if predecessors[b].is_empty() {
                continue;
            }
            let mut next = all.clone();
            for &p in &predecessors[b] {
                next = next.intersection(&dom[p as usize]).copied().collect();
            }
            next.insert(b as BlockId);
            if next != dom[b] {
                dom[b] = next;
                changed = true;
            }
        }
    }

    (predecessors, dom)
}

fn strictly_dominates(
    dominators: &[BTreeSet<BlockId>],
    def_block: BlockId,
    def_index: usize,
    site_block: BlockId,
    site_index: usize,
) -> bool {
    if def_block == site_block {
        def_index < site_index
    } else {
        dominators
            .get(site_block as usize)
            .is_some_and(|set| set.contains(&def_block))
    }
}

fn operand_defined_strictly_before(
    low: &LowFunction,
    dominators: &[BTreeSet<BlockId>],
    operand: &LowOperand,
    ref_block: BlockId,
    ref_index: usize,
) -> bool {
    let LowOperandKind::Value(raw_id) = operand.kind else {
        return true;
    };
    let id = strip_copy_aliases(low, raw_id);
    let Some(val) = low.values.get(id as usize) else {
        return false;
    };
    match val.definition {
        LowValueDefinition::Parameter { .. } | LowValueDefinition::ZeroInit => true,
        LowValueDefinition::BlockParam { block } => dominators
            .get(ref_block as usize)
            .is_some_and(|set| set.contains(&block)),
        LowValueDefinition::Instruction { block, index } => {
            strictly_dominates(dominators, block, index, ref_block, ref_index)
        }
    }
}

fn source_ty<'a>(low: &'a LowFunction, operand: &LowOperand) -> Option<&'a TyKind> {
    match operand.kind {
        LowOperandKind::Value(id) => low.source_value_types.get(id as usize),
        LowOperandKind::ConstInt(_)
        | LowOperandKind::ConstFloat(_)
        | LowOperandKind::ConstBool(_) => None,
    }
}

fn is_null_operand(low: &LowFunction, operand: &LowOperand) -> bool {
    match operand.kind {
        LowOperandKind::ConstInt(0) => true,
        LowOperandKind::Value(id) => {
            operand.ty == LowType::Unit
                || low
                    .values
                    .get(id as usize)
                    .is_some_and(|val| matches!(val.definition, LowValueDefinition::ZeroInit))
        }
        _ => false,
    }
}

fn is_open_scc_type(low: &LowFunction, operand: &LowOperand) -> bool {
    if let Some(src) = source_ty(low, operand) {
        return ty_is_open_scc(src, &low.type_layouts);
    }
    matches!(
        operand.ty,
        LowType::Pointer(
            LowPointerKind::Opaque
                | LowPointerKind::Dict
                | LowPointerKind::Tuple
                | LowPointerKind::Closure
                | LowPointerKind::Iterator
                | LowPointerKind::Task
                | LowPointerKind::TaskFrame
                | LowPointerKind::PyObject
        )
    )
}

fn ty_is_open_scc(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    match ty.non_null() {
        TyKind::Any
        | TyKind::Object
        | TyKind::Dict
        | TyKind::Tuple
        | TyKind::Closure
        | TyKind::Func { .. }
        | TyKind::Iterator
        | TyKind::Task
        | TyKind::PyObject => true,
        TyKind::List(elem) => ty_is_open_scc(elem, layouts),
        TyKind::Class(name) | TyKind::Enum(name) => match layouts.get(name) {
            None => true,
            Some(layout) => (layout.flags & META_HAS_DYNAMIC_TAGS) != 0,
        },
        _ => false,
    }
}

fn operand_scc(low: &LowFunction, sccs: &TypeSccGraph, operand: &LowOperand) -> (SccId, bool) {
    if let Some(src) = source_ty(low, operand) {
        return sccs.scc_of_type(src);
    }
    match operand.ty {
        LowType::I1
        | LowType::F64
        | LowType::Unit
        | LowType::Pointer(
            LowPointerKind::String
            | LowPointerKind::Vector
            | LowPointerKind::Tensor
            | LowPointerKind::Weak
            | LowPointerKind::Exception,
        ) => sccs.scc_of_type(&TyKind::Int64),
        _ => (SCC_ID_UNIVERSAL, true),
    }
}

fn is_leaf_operand(low: &LowFunction, sccs: &TypeSccGraph, operand: &LowOperand) -> bool {
    if matches!(
        operand.kind,
        LowOperandKind::ConstInt(0)
            | LowOperandKind::ConstFloat(_)
            | LowOperandKind::ConstBool(_)
    ) || matches!(
        operand.ty,
        LowType::I1
            | LowType::F64
            | LowType::Unit
            | LowType::Pointer(
                LowPointerKind::String
                    | LowPointerKind::Vector
                    | LowPointerKind::Tensor
                    | LowPointerKind::Weak
                    | LowPointerKind::Exception
            )
    ) {
        return true;
    }
    if matches!(operand.kind, LowOperandKind::ConstInt(_)) {
        return operand.ty == LowType::I64;
    }
    let LowOperandKind::Value(id) = operand.kind else {
        return false;
    };
    if low
        .values
        .get(id as usize)
        .is_some_and(|val| matches!(val.definition, LowValueDefinition::ZeroInit))
    {
        return true;
    }
    source_ty(low, operand).is_some_and(|src| {
        sccs.is_leaf_ty(src) && layout_ty_is_leaf_strict(src, &low.type_layouts, &mut HashSet::new())
    })
}

/// Mirrors `low.rs::LowVerifier::ty_is_leaf` including the `META_MAY_CYCLE` flag check
/// so unsharpened synthetic test layouts never fail `LowVerifier::verify`.
fn layout_ty_is_leaf_strict(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
    active: &mut HashSet<String>,
) -> bool {
    match ty {
        TyKind::Int64
        | TyKind::Float64
        | TyKind::Bool
        | TyKind::String
        | TyKind::Exception
        | TyKind::Vector
        | TyKind::Tensor
        | TyKind::None
        | TyKind::Void => true,
        TyKind::Nullable(inner) | TyKind::List(inner) => {
            layout_ty_is_leaf_strict(inner, layouts, active)
        }
        TyKind::Any
        | TyKind::Object
        | TyKind::Dict
        | TyKind::Tuple
        | TyKind::Closure
        | TyKind::Func { .. }
        | TyKind::Iterator
        | TyKind::Task
        | TyKind::PyObject => false,
        TyKind::Class(name) | TyKind::Enum(name) => {
            if !active.insert(name.clone()) {
                return false;
            }
            let ok = layouts.get(name).is_some_and(|layout| {
                (layout.flags & META_MAY_CYCLE) == 0
                    && layout.fields.iter().all(|field| match &field.storage {
                        MirFieldStorageKind::ScalarI64
                        | MirFieldStorageKind::ScalarF64
                        | MirFieldStorageKind::ScalarBool
                        | MirFieldStorageKind::ScalarNullable
                        | MirFieldStorageKind::WeakPtr => true,
                        MirFieldStorageKind::DynamicAny => false,
                        MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                            layout_ty_is_leaf_strict(
                                &TyKind::Class(struct_name.clone()),
                                layouts,
                                active,
                            )
                        }
                        MirFieldStorageKind::ArcPtr { .. } => {
                            layout_ty_is_leaf_strict(&field.ty, layouts, active)
                        }
                        MirFieldStorageKind::EnumPayload { payload_tys } => payload_tys
                            .iter()
                            .all(|pty| layout_ty_is_leaf_strict(pty, layouts, active)),
                    })
            });
            active.remove(name);
            ok
        }
    }
}

fn is_borrowed_runtime_getter(name: &str) -> bool {
    matches!(
        name,
        "talqor_task_get_local_ptr" | "talqor_task_get_awaiting"
    )
}

fn is_known_allocator_runtime(name: &str) -> bool {
    matches!(
        name,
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
            | "talqor_intrinsic_struct_box"
    )
}

fn is_fresh_alloc_instruction(
    instruction: &LowInstruction,
    call_abis: Option<&ModuleCallAbiMap>,
    mask: WitnessAssumptionMask,
) -> bool {
    if matches!(instruction.op, LowOp::ImmortalStringLiteral(_)) {
        return false;
    }
    if matches!(instruction.effect, crate::mir::low::LowEffectKind::Allocate) {
        return true;
    }
    match &instruction.op {
        LowOp::Call { callee, abi, .. } => match callee {
            LowCallee::Runtime(name) => {
                !is_borrowed_runtime_getter(name)
                    && ((!mask.mask_returns_fresh
                        && abi.returns_fresh
                        && abi.return_ownership == ReturnOwnership::Fresh)
                        || (!mask.mask_allocator_whitelist && is_known_allocator_runtime(name)))
            }
            LowCallee::Direct(name) => {
                if mask.mask_returns_fresh {
                    return false;
                }
                // Require `abi` agreement so `LowVerifier` accepts without consulting the map.
                abi.returns_fresh
                    && abi.return_ownership == ReturnOwnership::Fresh
                    && call_abis
                        .and_then(|m| m.get(name))
                        .is_none_or(|s| s.return_ownership == ReturnOwnership::Fresh)
            }
            LowCallee::Closure(_) | LowCallee::Virtual { .. } => {
                !mask.mask_returns_fresh
                    && abi.returns_fresh
                    && abi.return_ownership == ReturnOwnership::Fresh
            }
        },
        _ => false,
    }
}

fn operand_exact_eq(left: &LowOperand, right: &LowOperand) -> bool {
    left.ty == right.ty && left.kind == right.kind
}

fn strip_copy_aliases(low: &LowFunction, mut id: LowValueId) -> LowValueId {
    let mut seen = HashSet::new();
    while seen.insert(id) {
        let Some(val) = low.values.get(id as usize) else {
            break;
        };
        let LowValueDefinition::Instruction { block, index } = val.definition else {
            break;
        };
        let Some(inst) = low
            .blocks
            .get(block as usize)
            .and_then(|b| b.instructions.get(index))
        else {
            break;
        };
        match inst.op {
            LowOp::Copy(LowOperand {
                kind: LowOperandKind::Value(src),
                ..
            }) => id = src,
            _ => break,
        }
    }
    id
}

fn may_copy_alias(low: &LowFunction, left: &LowOperand, right: &LowOperand) -> bool {
    if operand_exact_eq(left, right) {
        return true;
    }
    match (&left.kind, &right.kind) {
        (LowOperandKind::Value(a), LowOperandKind::Value(b)) => {
            strip_copy_aliases(low, *a) == strip_copy_aliases(low, *b)
        }
        _ => false,
    }
}

fn copy_alias_set(low: &LowFunction, root: LowValueId) -> HashSet<LowValueId> {
    let canonical = strip_copy_aliases(low, root);
    low.values
        .iter()
        .filter_map(|val| (strip_copy_aliases(low, val.id) == canonical).then_some(val.id))
        .collect()
}

fn operand_in_aliases(operand: &LowOperand, aliases: &HashSet<LowValueId>) -> bool {
    matches!(operand.kind, LowOperandKind::Value(id) if aliases.contains(&id))
}

fn inst_may_escape_or_alias_or_retain(
    instruction: &LowInstruction,
    aliases: &HashSet<LowValueId>,
    allow_write_in_place: bool,
    mask: WitnessAssumptionMask,
) -> bool {
    match &instruction.op {
        LowOp::Copy(_)
        | LowOp::Binary { .. }
        | LowOp::Unary { .. }
        | LowOp::Load { .. }
        | LowOp::Guard { .. }
        | LowOp::Assume { .. }
        | LowOp::SliceGuard { .. }
        | LowOp::SliceLoadUnchecked { .. }
        | LowOp::VectorGetChecked { .. }
        | LowOp::VectorLoadUnchecked { .. }
        | LowOp::ListGetChecked { .. }
        | LowOp::ListLoadUnchecked { .. }
        | LowOp::BufferLoadUnchecked { .. }
        | LowOp::BufferAlloc { .. }
        | LowOp::StackSlotAddr { .. }
        | LowOp::ReleaseStackSlot { .. }
        | LowOp::Text(TextOp::New { .. } | TextOp::Len { .. })
        | LowOp::Task(TaskOp::FrameLoad { .. })
        | LowOp::FunctionAddress(_)
        | LowOp::Print { .. }
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_) => false,
        LowOp::Store { address, value, .. } => {
            operand_in_aliases(value, aliases)
                || (!allow_write_in_place && operand_in_aliases(address, aliases))
        }
        LowOp::BufferPushUnchecked { buffer, value, .. } => {
            operand_in_aliases(value, aliases)
                || (!allow_write_in_place && operand_in_aliases(buffer, aliases))
        }
        LowOp::BufferMaterialize { buffer, .. } => operand_in_aliases(buffer, aliases),
        LowOp::Text(
            TextOp::AppendBytes { sink, .. } | TextOp::Clear { sink } | TextOp::Finish { sink },
        ) => operand_in_aliases(sink, aliases),
        LowOp::Text(
            TextOp::AppendInt { sink, value }
            | TextOp::AppendFloat { sink, value }
            | TextOp::AppendBool { sink, value },
        ) => operand_in_aliases(sink, aliases) || operand_in_aliases(value, aliases),
        LowOp::Task(TaskOp::ReadyValue { value }) => operand_in_aliases(value, aliases),
        LowOp::Task(TaskOp::Poll { task }) => operand_in_aliases(task, aliases),
        LowOp::Task(TaskOp::FrameStore { frame, value, .. }) => {
            operand_in_aliases(value, aliases)
                || (!allow_write_in_place && operand_in_aliases(frame, aliases))
        }
        LowOp::ArcRelease { value, .. } => operand_in_aliases(value, aliases),
        LowOp::StringFrom { value, .. } => operand_in_aliases(value, aliases),
        LowOp::StringConcat { left, right } | LowOp::Power { left, right, .. } => {
            operand_in_aliases(left, aliases) || operand_in_aliases(right, aliases)
        }
        LowOp::Call { callee, args, abi } => {
            if let LowCallee::Closure(closure) = callee {
                if operand_in_aliases(closure, aliases) {
                    return true;
                }
            }
            if let LowCallee::Virtual { receiver, .. } = callee {
                if operand_in_aliases(receiver, aliases) {
                    return true;
                }
            }
            if let LowCallee::Runtime(name) = callee {
                if matches!(
                    name.as_str(),
                    "talqor_arc_retain"
                        | "talqor_weak_downgrade"
                        | "talqor_arc_release"
                        | "talqor_obj_store_weak"
                        | "talqor_weak_store"
                ) && args.iter().any(|arg| operand_in_aliases(arg, aliases))
                {
                    return true;
                }
                // `i64`-erased intrinsic receiver slots matching `#43` §1 & `#44`:
                // exempt `args[0]` only (never `args[3]` `new_ptr` or `args[2]` `new_val`!).
                let is_readonly_recv_intrinsic = matches!(
                    name.as_str(),
                    "talqor_intrinsic_mem_load_i64"
                        | "talqor_intrinsic_mem_load_f64"
                        | "talqor_intrinsic_obj_load_ptr"
                        | "talqor_intrinsic_typed_list_load_i64"
                        | "talqor_intrinsic_typed_list_load_f64"
                        | "talqor_intrinsic_typed_list_load_ptr"
                );
                let is_write_recv_intrinsic = matches!(
                    name.as_str(),
                    "talqor_intrinsic_obj_store_ptr"
                        | "talqor_intrinsic_obj_store_any"
                        | "talqor_intrinsic_typed_list_store_ptr"
                        | "talqor_intrinsic_mem_store_i64"
                        | "talqor_intrinsic_mem_store_f64"
                        | "talqor_intrinsic_typed_list_store_i64"
                        | "talqor_intrinsic_typed_list_store_f64"
                        | "talqor_list_set"
                        | "talqor_list_set_f64"
                        | "talqor_tuple_set"
                );
                if is_readonly_recv_intrinsic || is_write_recv_intrinsic {
                    if args.iter().skip(1).any(|a| operand_in_aliases(a, aliases)) {
                        return true;
                    }
                    if is_write_recv_intrinsic
                        && !allow_write_in_place
                        && args.first().is_some_and(|a| operand_in_aliases(a, aliases))
                    {
                        return true;
                    }
                    return false;
                }
            }
            for (index, arg) in args.iter().enumerate() {
                if !operand_in_aliases(arg, aliases) {
                    continue;
                }
                let returns_borrowed_alias = matches!(
                    abi.return_ownership,
                    ReturnOwnership::Borrowed { param_index: None }
                ) || matches!(
                    abi.return_ownership,
                    ReturnOwnership::Borrowed { param_index: Some(ret_idx) } if ret_idx == index
                );
                if returns_borrowed_alias {
                    return true;
                }
                let access = if mask.mask_argument_access
                    && matches!(
                        callee,
                        LowCallee::Direct(_) | LowCallee::Virtual { .. } | LowCallee::Closure(_)
                    ) {
                    Some(ArgumentAccess::Capture)
                } else {
                    abi.argument_access.get(index).copied()
                };
                let ownership = abi.param_ownership.get(index).copied();
                let safe = match (ownership, access) {
                    (
                        Some(ParamOwnership::Borrowed),
                        Some(ArgumentAccess::None | ArgumentAccess::Read),
                    ) => true,
                    (
                        Some(ParamOwnership::Borrowed),
                        Some(ArgumentAccess::Write | ArgumentAccess::ReadWrite),
                    ) => allow_write_in_place,
                    _ => false,
                };
                if !safe {
                    return true;
                }
            }
            false
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn value_unescaped_between(
    low: &LowFunction,
    predecessors: &[BTreeSet<BlockId>],
    root: LowValueId,
    start: Option<(BlockId, usize)>,
    end_block: BlockId,
    end_index: usize,
    allow_write_in_place: bool,
    mask: WitnessAssumptionMask,
) -> bool {
    let aliases = copy_alias_set(low, root);
    let (sb, start_idx) = match start {
        Some((block, index)) => (block, index + 1),
        None => (0, 0),
    };
    if sb == end_block {
        return low.blocks[sb as usize]
            .instructions
            .get(start_idx..end_index)
            .is_some_and(|slice| {
                !slice.iter().any(|inst| {
                    inst_may_escape_or_alias_or_retain(inst, &aliases, allow_write_in_place, mask)
                })
            });
    }

    let mut forward = HashSet::new();
    let mut fq = VecDeque::new();
    for succ in low_successors(&low.blocks[sb as usize].terminator) {
        if succ != sb && forward.insert(succ) {
            fq.push_back(succ);
        }
    }
    while let Some(cur) = fq.pop_front() {
        for succ in low_successors(&low.blocks[cur as usize].terminator) {
            if succ != sb && forward.insert(succ) {
                fq.push_back(succ);
            }
        }
    }

    let mut backward = HashSet::new();
    let mut bq = VecDeque::new();
    for &pred in &predecessors[end_block as usize] {
        if pred != sb && backward.insert(pred) {
            bq.push_back(pred);
        }
    }
    while let Some(cur) = bq.pop_front() {
        for &pred in &predecessors[cur as usize] {
            if pred != sb && backward.insert(pred) {
                bq.push_back(pred);
            }
        }
    }

    let between: BTreeSet<BlockId> = forward
        .intersection(&backward)
        .copied()
        .filter(|&b| b != end_block)
        .collect();
    let eb_loops = backward.contains(&end_block);

    if low.blocks[sb as usize].instructions[start_idx..]
        .iter()
        .any(|inst| inst_may_escape_or_alias_or_retain(inst, &aliases, allow_write_in_place, mask))
    {
        return false;
    }
    for &b in &between {
        if low.blocks[b as usize]
            .instructions
            .iter()
            .any(|inst| {
                inst_may_escape_or_alias_or_retain(inst, &aliases, allow_write_in_place, mask)
            })
        {
            return false;
        }
    }
    let end_insts = &low.blocks[end_block as usize].instructions;
    let end_limit = if eb_loops { end_insts.len() } else { end_index };
    if end_insts[..end_limit]
        .iter()
        .any(|inst| inst_may_escape_or_alias_or_retain(inst, &aliases, allow_write_in_place, mask))
    {
        return false;
    }
    for target in between.iter().copied().chain(std::iter::once(end_block)) {
        for param in &low.blocks[target as usize].params {
            for (pred, operand) in &param.incoming {
                if (*pred == sb || between.contains(pred) || (eb_loops && *pred == end_block))
                    && operand_in_aliases(operand, &aliases)
                {
                    return false;
                }
            }
        }
    }
    true
}

fn concrete_type_discriminant(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> Option<u8> {
    if ty_is_open_scc(ty, layouts) {
        return None;
    }
    match ty.non_null() {
        TyKind::Int64 => Some(0),
        TyKind::Float64 => Some(1),
        TyKind::Bool => Some(2),
        TyKind::String => Some(3),
        TyKind::None => Some(4),
        TyKind::Void => Some(5),
        TyKind::Exception => Some(6),
        TyKind::Vector => Some(7),
        TyKind::Tensor => Some(8),
        TyKind::Class(_) => Some(9),
        TyKind::List(_) => Some(10),
        TyKind::Enum(_) => Some(11),
        _ => None,
    }
}

fn concrete_types_disjoint(
    left: &TyKind,
    right: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
) -> bool {
    let a = left.non_null();
    let b = right.non_null();
    let (Some(da), Some(db)) = (
        concrete_type_discriminant(a, layouts),
        concrete_type_discriminant(b, layouts),
    ) else {
        return false;
    };
    if da != db {
        return true;
    }
    match (a, b) {
        (TyKind::Class(na), TyKind::Class(nb)) => {
            !crate::mir::low::classes_may_overlap(na, nb, layouts)
        }
        (TyKind::Enum(na), TyKind::Enum(nb)) => na != nb,
        (TyKind::List(ea), TyKind::List(eb)) => concrete_types_disjoint(ea, eb, layouts),
        _ => false,
    }
}

fn inst_may_consume_aliases(instruction: &LowInstruction, aliases: &HashSet<LowValueId>) -> bool {
    if let LowOp::ArcRelease { value, .. } = &instruction.op {
        return operand_in_aliases(value, aliases);
    }
    let LowOp::Call { callee, args, abi } = &instruction.op else {
        return false;
    };
    if let LowCallee::Runtime(name) = callee {
        match name.as_str() {
            "talqor_arc_release" | "talqor_task_set_awaiting" => {
                if args.get(1).is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            "talqor_iter_from_list" => {
                if args.first().is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_typed_list_store_ptr" => {
                // Fail closed on non-constant store flags (`#71` #4).
                let moves = !matches!(
                    args.get(4).map(|a| &a.kind),
                    Some(LowOperandKind::ConstInt(f)) if (*f & 1) != 0
                );
                if moves && args.get(3).is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            "talqor_intrinsic_obj_store_any" => {
                // ABI: `(base, off, new_val, new_tag, store_flags, check_null)`; fail closed.
                let moves = !matches!(
                    args.get(4).map(|a| &a.kind),
                    Some(LowOperandKind::ConstInt(f)) if (*f & 1) != 0
                );
                if moves && args.get(2).is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            "talqor_typed_list_push_ptr" => {
                let moves = !matches!(
                    args.get(3).map(|a| &a.kind),
                    Some(LowOperandKind::ConstInt(f)) if (*f & 1) != 0
                );
                if moves && args.get(2).is_some_and(|a| operand_in_aliases(a, aliases)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    for (idx, arg) in args.iter().enumerate() {
        if operand_in_aliases(arg, aliases)
            && matches!(
                abi.param_ownership.get(idx).copied(),
                Some(ParamOwnership::Move | ParamOwnership::MoveUnique)
            )
        {
            return true;
        }
    }
    false
}

fn value_unconsumed_between(
    low: &LowFunction,
    predecessors: &[BTreeSet<BlockId>],
    root: LowValueId,
    start: Option<(BlockId, usize)>,
    end_block: BlockId,
    end_index: usize,
) -> bool {
    let aliases = copy_alias_set(low, root);
    let (sb, start_idx) = match start {
        Some((block, index)) => (block, index + 1),
        None => (0, 0),
    };
    if sb == end_block {
        return low.blocks[sb as usize]
            .instructions
            .get(start_idx..end_index)
            .is_some_and(|slice| !slice.iter().any(|i| inst_may_consume_aliases(i, &aliases)));
    }
    let mut forward = HashSet::new();
    let mut fq = VecDeque::new();
    for succ in low_successors(&low.blocks[sb as usize].terminator) {
        if succ != sb && forward.insert(succ) {
            fq.push_back(succ);
        }
    }
    while let Some(cur) = fq.pop_front() {
        for succ in low_successors(&low.blocks[cur as usize].terminator) {
            if succ != sb && forward.insert(succ) {
                fq.push_back(succ);
            }
        }
    }
    let mut backward = HashSet::new();
    let mut bq = VecDeque::new();
    for &pred in &predecessors[end_block as usize] {
        if pred != sb && backward.insert(pred) {
            bq.push_back(pred);
        }
    }
    while let Some(cur) = bq.pop_front() {
        for &pred in &predecessors[cur as usize] {
            if pred != sb && backward.insert(pred) {
                bq.push_back(pred);
            }
        }
    }
    let between: BTreeSet<BlockId> = forward
        .intersection(&backward)
        .copied()
        .filter(|&b| b != end_block)
        .collect();
    let eb_loops = backward.contains(&end_block);
    if low.blocks[sb as usize].instructions[start_idx..]
        .iter()
        .any(|i| inst_may_consume_aliases(i, &aliases))
    {
        return false;
    }
    for &b in &between {
        if low.blocks[b as usize]
            .instructions
            .iter()
            .any(|i| inst_may_consume_aliases(i, &aliases))
        {
            return false;
        }
    }
    let end_insts = &low.blocks[end_block as usize].instructions;
    let end_limit = if eb_loops { end_insts.len() } else { end_index };
    if end_insts[..end_limit]
        .iter()
        .any(|i| inst_may_consume_aliases(i, &aliases))
    {
        return false;
    }
    // Reject if `vx` (or a Copy alias) flows into a `BlockParam` phi along an intervening
    // edge, since the phi alias could be consumed before `end_block:end_index` (`#71` #4).
    for target in between.iter().copied().chain(std::iter::once(end_block)) {
        for param in &low.blocks[target as usize].params {
            for (pred, operand) in &param.incoming {
                if (*pred == sb || between.contains(pred) || (eb_loops && *pred == end_block))
                    && operand_in_aliases(operand, &aliases)
                {
                    return false;
                }
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn find_may_not_alias(
    low: &LowFunction,
    call_abis: Option<&ModuleCallAbiMap>,
    predecessors: &[BTreeSet<BlockId>],
    dominators: &[BTreeSet<BlockId>],
    rx_id: LowValueId,
    receiver: &LowOperand,
    value: &LowOperand,
    erased_i64_payload: bool,
    rx_alloc: Option<(BlockId, usize)>,
    site_block: BlockId,
    site_index: usize,
    mask: WitnessAssumptionMask,
) -> Option<MayNotAliasReason> {
    if may_copy_alias(low, receiver, value) {
        return None;
    }

    // Rule 1: NullOrDisjointTypes.
    if is_null_operand(low, value)
        || matches!(
            value.kind,
            LowOperandKind::ConstFloat(_) | LowOperandKind::ConstBool(_)
        )
    {
        return Some(MayNotAliasReason::NullOrDisjointTypes);
    }
    if !erased_i64_payload && !is_open_scc_type(low, receiver) && !is_open_scc_type(low, value) {
        if let (Some(r_ty), Some(v_ty)) = (source_ty(low, receiver), source_ty(low, value)) {
            if concrete_types_disjoint(r_ty, v_ty, &low.type_layouts) {
                return Some(MayNotAliasReason::NullOrDisjointTypes);
            }
        }
    }

    // Rule 2: ReceiverFreshAfterValue (`allow_write_in_place = true` per `#71` / `#73`,
    // matching `low.rs:3508`: writing outgoing fields of a unique `rx` with `rc == 1,
    // in_deg_heap == 0, has_weak == 0` cannot change `rx`'s allocation identity).
    if let Some((ab, ai)) = rx_alloc {
        if value_unescaped_between(
            low,
            predecessors,
            rx_id,
            Some((ab, ai)),
            site_block,
            site_index,
            true,
            mask,
        ) && operand_defined_strictly_before(low, dominators, value, ab, ai)
        {
            return Some(MayNotAliasReason::ReceiverFreshAfterValue);
        }
    }

    // Rule 3: ValueFreshAfterReceiver.
    if let LowOperandKind::Value(vx_raw) = value.kind {
        let vx = strip_copy_aliases(low, vx_raw);
        if let Some(val_info) = low.values.get(vx as usize) {
            if let LowValueDefinition::Instruction { block: vb, index: vi } = val_info.definition {
                if let Some(def_inst) = low
                    .blocks
                    .get(vb as usize)
                    .and_then(|b| b.instructions.get(vi))
                {
                    if is_fresh_alloc_instruction(def_inst, call_abis, mask)
                        && strictly_dominates(dominators, vb, vi, site_block, site_index)
                        && value_unescaped_between(
                            low,
                            predecessors,
                            vx,
                            Some((vb, vi)),
                            site_block,
                            site_index,
                            false,
                            mask,
                        )
                        && operand_defined_strictly_before(low, dominators, receiver, vb, vi)
                    {
                        return Some(MayNotAliasReason::ValueFreshAfterReceiver);
                    }
                }
            }
        }

        // Rule 4: UniqueReceiverDistinctOwner (with R8 unconsumed check).
        if let Some(val_info) = low.values.get(vx as usize) {
            let distinct_start = match val_info.definition {
                LowValueDefinition::Parameter { index } => matches!(
                    low.signature.param_ownership.get(index).copied(),
                    Some(ParamOwnership::Move | ParamOwnership::MoveUnique)
                )
                .then_some(None),
                LowValueDefinition::Instruction { block: vb, index: vi } => low
                    .blocks
                    .get(vb as usize)
                    .and_then(|b| b.instructions.get(vi))
                    .is_some_and(|def_inst| {
                        is_fresh_alloc_instruction(def_inst, call_abis, mask)
                            || matches!(
                                &def_inst.op,
                                LowOp::Call { callee, abi, .. }
                                    if !matches!(
                                        callee,
                                        LowCallee::Runtime(name) if is_borrowed_runtime_getter(name)
                                    ) && matches!(
                                        abi.return_ownership,
                                        ReturnOwnership::Owned | ReturnOwnership::Fresh
                                    )
                            )
                    })
                    .then_some(Some((vb, vi))),
                LowValueDefinition::ZeroInit | LowValueDefinition::BlockParam { .. } => None,
            };
            if let Some(start) = distinct_start {
                if value_unconsumed_between(low, predecessors, vx, start, site_block, site_index) {
                    return Some(MayNotAliasReason::UniqueReceiverDistinctOwner);
                }
            }
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Phase 7B per-site TCB audit & fallback re-verification
// ---------------------------------------------------------------------------

fn clone_with_assumption_mask(base: &LowFunction, mask: WitnessAssumptionMask) -> LowFunction {
    let mut cloned = base.clone();
    if mask.mask_param_move_unique {
        for own in &mut cloned.signature.param_ownership {
            if *own == ParamOwnership::MoveUnique {
                *own = ParamOwnership::Move;
            }
        }
    }
    if mask.mask_argument_access || mask.mask_returns_fresh {
        for block in &mut cloned.blocks {
            for inst in &mut block.instructions {
                if let LowOp::Call { callee, abi, .. } = &mut inst.op {
                    let is_interproc = matches!(
                        callee,
                        LowCallee::Direct(_) | LowCallee::Virtual { .. } | LowCallee::Closure(_)
                    );
                    if !is_interproc {
                        continue;
                    }
                    if mask.mask_argument_access {
                        for acc in &mut abi.argument_access {
                            *acc = ArgumentAccess::Capture;
                        }
                    }
                    if mask.mask_returns_fresh {
                        abi.returns_fresh = false;
                        if abi.return_ownership == ReturnOwnership::Fresh {
                            abi.return_ownership = ReturnOwnership::Owned;
                        }
                    }
                }
            }
        }
    }
    cloned
}

fn verify_candidate_witness(
    low: &mut LowFunction,
    site_block: BlockId,
    site_index: usize,
    receiver: LowOperand,
    value: LowOperand,
    effect_token: crate::mir::mid::MidEffectId,
    reason: AcyclicWitnessReason,
) -> bool {
    let orig_len = low.proofs.len();
    let proof = LowProof {
        id: 0 as LowProofId,
        kind: LowProofKind::AcyclicStoreWitness {
            receiver,
            value,
            effect_token,
            reason,
        },
        definition: LowProofDefinition {
            block: site_block,
            instruction: site_index,
        },
    };
    let ok = low.attach_verified_proofs(vec![proof]).is_ok();
    low.proofs.truncate(orig_len);
    ok
}

fn verified_rule_mask_for_site(
    low_for_verify: &mut LowFunction,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    predecessors: &[BTreeSet<BlockId>],
    dominators: &[BTreeSet<BlockId>],
    site_block: BlockId,
    site_index: usize,
    site: &StoreSiteInfo,
    effect_token: crate::mir::mid::MidEffectId,
    mask: WitnessAssumptionMask,
) -> u8 {
    let candidates = classify_witness_all_rules(
        low_for_verify,
        sccs,
        call_abis,
        predecessors,
        dominators,
        site_block,
        site_index,
        site,
        mask,
    );
    let mut verified_mask: u8 = 0;
    if let Some((reason, val)) = candidates.leaf {
        if verify_candidate_witness(
            low_for_verify,
            site_block,
            site_index,
            site.receiver.clone(),
            val,
            effect_token,
            reason,
        ) {
            verified_mask |= RULE_BIT_LEAF;
        }
    }
    if let Some((reason, val)) = candidates.diffscc {
        if verify_candidate_witness(
            low_for_verify,
            site_block,
            site_index,
            site.receiver.clone(),
            val,
            effect_token,
            reason,
        ) {
            verified_mask |= RULE_BIT_DIFFSCC;
        }
    }
    if let Some((reason, val)) = candidates.fresh {
        if verify_candidate_witness(
            low_for_verify,
            site_block,
            site_index,
            site.receiver.clone(),
            val,
            effect_token,
            reason,
        ) {
            verified_mask |= RULE_BIT_FRESH;
        }
    }
    if let Some((reason, val)) = candidates.unique {
        if verify_candidate_witness(
            low_for_verify,
            site_block,
            site_index,
            site.receiver.clone(),
            val,
            effect_token,
            reason,
        ) {
            verified_mask |= RULE_BIT_UNIQUE;
        }
    }
    verified_mask
}

fn winning_rule_leaf_first(rule_mask: u8) -> Option<&'static str> {
    if (rule_mask & RULE_BIT_LEAF) != 0 {
        Some("leaf")
    } else if (rule_mask & RULE_BIT_DIFFSCC) != 0 {
        Some("diffscc")
    } else if (rule_mask & RULE_BIT_FRESH) != 0 {
        Some("fresh")
    } else if (rule_mask & RULE_BIT_UNIQUE) != 0 {
        Some("unique")
    } else {
        None
    }
}

fn winning_rule_diffscc_first(rule_mask: u8) -> Option<&'static str> {
    if (rule_mask & RULE_BIT_DIFFSCC) != 0 {
        Some("diffscc")
    } else if (rule_mask & RULE_BIT_LEAF) != 0 {
        Some("leaf")
    } else if (rule_mask & RULE_BIT_FRESH) != 0 {
        Some("fresh")
    } else if (rule_mask & RULE_BIT_UNIQUE) != 0 {
        Some("unique")
    } else {
        None
    }
}

/// Runs the Phase 7B counterfactual TCB & 4-rule intersection audit over every
/// mutable strong-reference store site in `base_low` (which must already have
/// `site_id_by_inst` indexed with `collect_all = true` and zero witness proofs).
pub fn audit_function_tcb(
    base_low: &LowFunction,
    sccs: &TypeSccGraph,
    call_abis: Option<&ModuleCallAbiMap>,
    witness_sites: &[crate::mir::low::LowWitnessSiteDesc],
    out: &mut Vec<SiteTcbAudit>,
) {
    if base_low.blocks.is_empty() {
        return;
    }
    let (predecessors, dominators) = compute_low_cfg_and_dom(base_low);

    // Lazily constructed masked clones for `low.verify()` counterfactual checks.
    let mut masked_lows: [Option<LowFunction>; 8] = Default::default();
    let mut low_no_param_mu: Option<LowFunction> = None;

    let mask_from_bits = |bits: usize| WitnessAssumptionMask {
        mask_argument_access: (bits & 1) != 0,
        mask_returns_fresh: (bits & 2) != 0,
        mask_allocator_whitelist: (bits & 4) != 0,
        mask_param_move_unique: false,
    };

    for block in &base_low.blocks {
        for (inst_idx, instruction) in block.instructions.iter().enumerate() {
            let Some(site) = classify_store_site(base_low, sccs, instruction) else {
                continue;
            };

            let site_id = base_low
                .site_id_by_inst
                .get(&(block.id, inst_idx))
                .copied()
                .or_else(|| {
                    base_low
                        .inline_struct_barriers
                        .get(&(block.id, inst_idx))
                        .and_then(|bs| {
                            bs.iter()
                                .find(|b| b.arg_index == 0)
                                .and_then(|b| b.site_id)
                        })
                });
            let (owner_type, field_or_op, is_inline_struct) = site_id
                .and_then(|sid| witness_sites.get(sid as usize))
                .map(|d| (d.owner_type.clone(), d.field_or_op.clone(), d.is_inline_struct))
                .unwrap_or_else(|| (None, format!("{:?}", instruction.op), false));

            let eligible_receiver = site.receiver.ty != LowType::Void
                && matches!(
                    site.receiver.ty,
                    LowType::Pointer(kind)
                        if !matches!(kind, LowPointerKind::StructSlot | LowPointerKind::Weak)
                );
            let eligible_for_proof = eligible_receiver && instruction.effect_flow.is_some();

            if !eligible_for_proof {
                out.push(SiteTcbAudit {
                    site_id,
                    function: base_low.name.clone(),
                    block_id: block.id,
                    inst_idx,
                    owner_type,
                    field_or_op,
                    is_inline_struct,
                    eligible_for_proof: false,
                    rule_mask: 0,
                    arm_c_rule_mask: 0,
                    arm_a_rule: "emitted",
                    arm_b_rule: "emitted",
                    arm_b_rule_diffscc_first: "emitted",
                    arm_c_rule: "emitted",
                    arm_d_rule: "emitted",
                    arm_d_rule_diffscc_first: "emitted",
                    tier_diffscc_elided: false,
                    tier_leaf_elided: false,
                    tier_fresh_elided: false,
                    tier_full_elided: false,
                    requires_argument_access: false,
                    requires_returns_fresh: false,
                    requires_allocator_whitelist: false,
                    requires_interproc: false,
                    requires_param_move_unique: false,
                    fallback_without_argument_access: None,
                    fallback_without_returns_fresh: None,
                    fallback_without_allocator_whitelist: None,
                    fallback_without_interproc: None,
                    fallback_without_param_move_unique: None,
                    tcb_mask_verified_rules: [None; 8],
                });
                continue;
            }

            let effect_token = instruction.effect_flow.unwrap().input;

            // Mask 0: production Arm D (all assumptions active).
            let low0 = masked_lows[0]
                .get_or_insert_with(|| clone_with_assumption_mask(base_low, mask_from_bits(0)));
            let rule_mask = verified_rule_mask_for_site(
                low0,
                sccs,
                call_abis,
                &predecessors,
                &dominators,
                block.id,
                inst_idx,
                &site,
                effect_token,
                mask_from_bits(0),
            );

            let type_mask = rule_mask & (RULE_BIT_LEAF | RULE_BIT_DIFFSCC);
            let arm_b_rule = winning_rule_leaf_first(type_mask).unwrap_or("emitted");
            let arm_b_rule_diffscc_first =
                winning_rule_diffscc_first(type_mask).unwrap_or("emitted");
            let arm_d_rule = winning_rule_leaf_first(rule_mask).unwrap_or("emitted");
            let arm_d_rule_diffscc_first =
                winning_rule_diffscc_first(rule_mask).unwrap_or("emitted");
            let tier_diffscc_elided = (rule_mask & RULE_BIT_DIFFSCC) != 0;
            let tier_leaf_elided = type_mask != 0;
            let tier_fresh_elided = (rule_mask & (RULE_BIT_LEAF | RULE_BIT_DIFFSCC | RULE_BIT_FRESH)) != 0;
            let tier_full_elided = rule_mask != 0;

            // Arm C (`type-local-ownership`, mask bits = 0b011 = 3: arg_access + returns_fresh).
            let arm_c_rule_mask = if type_mask != 0 || rule_mask == 0 {
                // Pure-type proofs do not depend on inter-procedural call summaries, and
                // un-elided sites in Arm D cannot gain proofs when masking summaries.
                if rule_mask == 0 {
                    0
                } else {
                    let low3 = masked_lows[3].get_or_insert_with(|| {
                        clone_with_assumption_mask(base_low, mask_from_bits(3))
                    });
                    verified_rule_mask_for_site(
                        low3,
                        sccs,
                        call_abis,
                        &predecessors,
                        &dominators,
                        block.id,
                        inst_idx,
                        &site,
                        effect_token,
                        mask_from_bits(3),
                    )
                }
            } else {
                let low3 = masked_lows[3].get_or_insert_with(|| {
                    clone_with_assumption_mask(base_low, mask_from_bits(3))
                });
                verified_rule_mask_for_site(
                    low3,
                    sccs,
                    call_abis,
                    &predecessors,
                    &dominators,
                    block.id,
                    inst_idx,
                    &site,
                    effect_token,
                    mask_from_bits(3),
                )
            };
            let arm_c_rule = winning_rule_leaf_first(arm_c_rule_mask).unwrap_or("emitted");

            let is_ownership_elided_d = matches!(arm_d_rule, "fresh" | "unique");
            let mut tcb_mask_verified_rules = [None; 8];
            tcb_mask_verified_rules[0] = winning_rule_leaf_first(rule_mask);
            tcb_mask_verified_rules[3] = winning_rule_leaf_first(arm_c_rule_mask);

            let (
                fallback_without_argument_access,
                fallback_without_returns_fresh,
                fallback_without_allocator_whitelist,
                fallback_without_interproc,
                fallback_without_param_move_unique,
                requires_argument_access,
                requires_returns_fresh,
                requires_allocator_whitelist,
                requires_interproc,
                requires_param_move_unique,
            ) = if is_ownership_elided_d {
                for bits in 1..8usize {
                    if bits == 3 {
                        continue;
                    }
                    let m = mask_from_bits(bits);
                    let low_m = masked_lows[bits]
                        .get_or_insert_with(|| clone_with_assumption_mask(base_low, m));
                    let rm = verified_rule_mask_for_site(
                        low_m,
                        sccs,
                        call_abis,
                        &predecessors,
                        &dominators,
                        block.id,
                        inst_idx,
                        &site,
                        effect_token,
                        m,
                    );
                    tcb_mask_verified_rules[bits] = winning_rule_leaf_first(rm);
                }
                let pm_mask = WitnessAssumptionMask {
                    mask_param_move_unique: true,
                    ..WitnessAssumptionMask::PRODUCTION
                };
                let low_pm = low_no_param_mu
                    .get_or_insert_with(|| clone_with_assumption_mask(base_low, pm_mask));
                let pm_rm = verified_rule_mask_for_site(
                    low_pm,
                    sccs,
                    call_abis,
                    &predecessors,
                    &dominators,
                    block.id,
                    inst_idx,
                    &site,
                    effect_token,
                    pm_mask,
                );
                let fb_arg = tcb_mask_verified_rules[1];
                let fb_fresh = tcb_mask_verified_rules[2];
                let fb_interproc = tcb_mask_verified_rules[3];
                let fb_alloc = tcb_mask_verified_rules[4];
                let fb_pm = winning_rule_leaf_first(pm_rm);
                (
                    fb_arg,
                    fb_fresh,
                    fb_alloc,
                    fb_interproc,
                    fb_pm,
                    fb_arg.is_none(),
                    fb_fresh.is_none(),
                    fb_alloc.is_none(),
                    fb_interproc.is_none(),
                    fb_pm.is_none(),
                )
            } else {
                // Type-elided or emitted sites: type proofs survive all ownership masks;
                // emitted sites remain emitted.
                let fixed_rule = winning_rule_leaf_first(type_mask);
                for slot in &mut tcb_mask_verified_rules {
                    *slot = fixed_rule;
                }
                (
                    fixed_rule,
                    fixed_rule,
                    fixed_rule,
                    fixed_rule,
                    fixed_rule,
                    false,
                    false,
                    false,
                    false,
                    false,
                )
            };

            out.push(SiteTcbAudit {
                site_id,
                function: base_low.name.clone(),
                block_id: block.id,
                inst_idx,
                owner_type,
                field_or_op,
                is_inline_struct,
                eligible_for_proof: true,
                rule_mask,
                arm_c_rule_mask,
                arm_a_rule: "emitted",
                arm_b_rule,
                arm_b_rule_diffscc_first,
                arm_c_rule,
                arm_d_rule,
                arm_d_rule_diffscc_first,
                tier_diffscc_elided,
                tier_leaf_elided,
                tier_fresh_elided,
                tier_full_elided,
                requires_argument_access,
                requires_returns_fresh,
                requires_allocator_whitelist,
                requires_interproc,
                requires_param_move_unique,
                fallback_without_argument_access,
                fallback_without_returns_fresh,
                fallback_without_allocator_whitelist,
                fallback_without_interproc,
                fallback_without_param_move_unique,
                tcb_mask_verified_rules,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::opt::type_scc::compute_type_sccs;
    use crate::mir::{
        LocalId, MirBlock, MirFieldLayout, MirFuncSig, MirFunction, MirLocal, MirOperand,
        MirRValue, MirStmt, MirTerminator,
    };
    use crate::runtime::TAG_OBJECT;
    use std::collections::HashSet;

    fn local(id: LocalId, name: &str, ty: TyKind) -> MirLocal {
        MirLocal {
            id,
            name: name.to_string(),
            ty,
        }
    }

    fn node_layouts() -> BTreeMap<String, MirTypeLayout> {
        let node_ty = TyKind::Class("Node".to_string());
        let mut layouts = BTreeMap::new();
        layouts.insert(
            "Node".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Node".to_string(),
                type_id: 1,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: META_MAY_CYCLE,
                slot_tags: vec![TAG_OBJECT],
                fields: vec![MirFieldLayout {
                    name: "next".to_string(),
                    ty: TyKind::nullable(node_ty.clone()),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 24,
                    storage: MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                }],
            },
        );
        layouts.insert(
            "Tree".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Tree".to_string(),
                type_id: 2,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: 0,
                slot_tags: vec![TAG_OBJECT],
                fields: vec![MirFieldLayout {
                    name: "root".to_string(),
                    ty: TyKind::nullable(node_ty),
                    field_idx: 0,
                    slot_offset: 0,
                    num_slots: 1,
                    byte_offset: 24,
                    storage: MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
                }],
            },
        );
        layouts
    }

    fn store_stmt(dst: LocalId, recv: MirOperand, val: MirOperand) -> MirStmt {
        MirStmt::Assign(
            dst,
            MirRValue::RuntimeCall {
                func: "talqor_intrinsic_obj_store_ptr".to_string(),
                args: vec![
                    recv,
                    MirOperand::ConstInt(24),
                    MirOperand::ConstInt(TAG_OBJECT),
                    val,
                    MirOperand::ConstInt(1),
                    MirOperand::ConstInt(2),
                ],
                arg_types: vec![TyKind::Int64; 6],
                ret_ty: TyKind::Void,
            },
        )
    }

    #[test]
    fn emits_verified_leaf_diffscc_fresh_and_unique_and_respects_guardrails() {
        let layouts = node_layouts();
        let sccs = compute_type_sccs(&layouts);
        let node_ty = TyKind::Class("Node".to_string());
        let tree_ty = TyKind::Class("Tree".to_string());

        let func = MirFunction {
            name: "stores".to_string(),
            sig: MirFuncSig {
                params: vec![tree_ty.clone(), node_ty.clone()],
                return_ty: TyKind::Void,
            },
            locals: vec![
                local(0, "tree", tree_ty),
                local(1, "param_node", node_ty.clone()),
                local(2, "fresh_a", node_ty.clone()),
                local(3, "fresh_b", node_ty.clone()),
                local(4, "alias_a", node_ty.clone()),
                local(5, "tmp", TyKind::Void),
                local(6, "fresh_c", node_ty),
                local(7, "weak_cb", TyKind::Int64),
                local(8, "int_list", TyKind::list_of(TyKind::Int64)),
                local(9, "any_val", TyKind::Any),
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    // 1. LeafVal: param_node.next = none
                    store_stmt(5, MirOperand::Local(1), MirOperand::ConstInt(0)),
                    // 2. DiffScc: tree.root = param_node
                    store_stmt(5, MirOperand::Local(0), MirOperand::Local(1)),
                    // 3. Emitted (Guardrail A): borrowed param_node.next = param_node
                    store_stmt(5, MirOperand::Local(1), MirOperand::Local(1)),
                    // Allocate fresh_a
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(32)],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    // 4. FreshDisjoint: fresh_a.next = param_node (ReceiverFreshAfterValue)
                    store_stmt(5, MirOperand::Local(2), MirOperand::Local(1)),
                    // 5. Emitted (Guardrail B): Copy-aliased self-store `alias_a = fresh_a; fresh_a.next = alias_a`
                    MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(2))),
                    store_stmt(5, MirOperand::Local(2), MirOperand::Local(4)),
                    // Allocate fresh_b: first store is FreshDisjoint, second (storing newer fresh_c) is UniqueOwnedDisjoint
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(32)],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    store_stmt(5, MirOperand::Local(3), MirOperand::Local(1)),
                    MirStmt::Assign(
                        6,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(32)],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    store_stmt(5, MirOperand::Local(3), MirOperand::Local(6)),
                    // 8. Weak downgrade invalidates freshness/uniqueness -> emitted
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_weak_downgrade".to_string(),
                            args: vec![MirOperand::Local(3)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    store_stmt(5, MirOperand::Local(3), MirOperand::Local(1)),
                    // 9. Split tag-commit with compile-time leaf tag -> LeafVal
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".to_string(),
                            args: vec![
                                MirOperand::Local(3),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(TAG_INT),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    // 10. Split tag-commit with cycle-capable tag -> emitted
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".to_string(),
                            args: vec![
                                MirOperand::Local(3),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(TAG_OBJECT),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    // 11. Universal/Any value (non-ZeroInit) vs closed cyclic receiver -> emitted (never DiffScc, `#71` #1)
                    MirStmt::Assign(
                        9,
                        MirRValue::Call {
                            func: "ext_any".to_string(),
                            args: vec![],
                            ret_ty: TyKind::Any,
                        },
                    ),
                    store_stmt(5, MirOperand::Local(1), MirOperand::Local(9)),
                    // Scalar list[int] fill is skipped (not a strong pointer store).
                    MirStmt::Assign(
                        8,
                        MirRValue::RuntimeCall {
                            func: "talqor_typed_list_fill_i64".to_string(),
                            args: vec![
                                MirOperand::ConstInt(TAG_INT),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(4),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::list_of(TyKind::Int64),
                        },
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mid = MidFunction::from_mir(&func).expect("mid");
        let mut low = LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low");
        let stats = analyze_and_attach_witnesses(
            &mut low,
            &mid,
            &sccs,
            None,
            SsccElisionMode::Full,
        )
        .expect("witnesses must pass LowVerifier");

        assert_eq!(stats.eliminated_leaf, 2);
        assert_eq!(stats.eliminated_diffscc, 1);
        assert_eq!(stats.eliminated_fresh, 2);
        assert_eq!(stats.eliminated_unique, 1);
        assert_eq!(stats.emitted, 5);
        assert_eq!(stats.total(), 11);

        // With `SsccElisionMode::TypeSccLeafFresh` (`--sscc-elision=type-scc-leaf-fresh`),
        // `LeafVal`, `DiffScc`, and `FreshDisjoint` fire, omitting `UniqueOwnedDisjoint`.
        let mut low_fresh =
            LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low_fresh");
        let stats_fresh = analyze_and_attach_witnesses(
            &mut low_fresh,
            &mid,
            &sccs,
            None,
            SsccElisionMode::TypeSccLeafFresh,
        )
        .expect("type-scc-leaf-fresh witnesses must pass LowVerifier");
        assert_eq!(stats_fresh.eliminated_leaf, 2, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_diffscc, 1, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_fresh, 2, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_unique, 0, "{stats_fresh:?}");
        assert_eq!(stats_fresh.emitted, 6, "{stats_fresh:?}");
        assert_eq!(stats_fresh.total(), 11);
        assert_eq!(low_fresh.proofs.len(), 5);
        assert!(low_fresh.proofs.iter().all(|p| !matches!(
            p.kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::UniqueOwnedDisjoint { .. },
                ..
            }
        )));

        // With `SsccElisionMode::TypeSccLeaf` (`--sscc-elision=type-scc-leaf`), only the
        // pure type layer (`DiffScc + LeafVal`) fires, omitting both ownership rules.
        let mut low_leaf = LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low_leaf");
        let stats_leaf = analyze_and_attach_witnesses(
            &mut low_leaf,
            &mid,
            &sccs,
            None,
            SsccElisionMode::TypeSccLeaf,
        )
        .expect("type-scc-leaf witnesses must pass LowVerifier");
        assert_eq!(stats_leaf.eliminated_leaf, 2, "{stats_leaf:?}");
        assert_eq!(stats_leaf.eliminated_diffscc, 1, "{stats_leaf:?}");
        assert_eq!(stats_leaf.eliminated_fresh, 0, "{stats_leaf:?}");
        assert_eq!(stats_leaf.eliminated_unique, 0, "{stats_leaf:?}");
        assert_eq!(stats_leaf.emitted, 8, "{stats_leaf:?}");
        assert_eq!(stats_leaf.total(), 11);
        assert_eq!(low_leaf.proofs.len(), 3);
        assert!(low_leaf.proofs.iter().all(|p| matches!(
            p.kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::LeafVal | AcyclicWitnessReason::DiffScc { .. },
                ..
            }
        )));

        // With `SsccElisionMode::TypeSccOnly` (`--sscc-elision=type-scc`), only DiffScc fires.
        let mut low_scc = LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low_scc");
        let stats_scc = analyze_and_attach_witnesses(
            &mut low_scc,
            &mid,
            &sccs,
            None,
            SsccElisionMode::TypeSccOnly,
        )
        .expect("type-scc-only witnesses must pass LowVerifier");
        assert_eq!(stats_scc.eliminated_leaf, 0, "{stats_scc:?}");
        assert_eq!(stats_scc.eliminated_diffscc, 1, "{stats_scc:?}");
        assert_eq!(stats_scc.eliminated_fresh, 0, "{stats_scc:?}");
        assert_eq!(stats_scc.eliminated_unique, 0, "{stats_scc:?}");
        assert_eq!(stats_scc.emitted, 10, "{stats_scc:?}");
        assert_eq!(stats_scc.total(), 11);
        assert_eq!(low_scc.proofs.len(), 1);
        assert!(matches!(
            low_scc.proofs[0].kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::DiffScc { .. },
                ..
            }
        ));

        // With `SsccElisionMode::Off` (`--no-sscc-elision`), all 11 count as emitted with 0 proofs.
        let mut low_off = LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low_off");
        let stats_off = analyze_and_attach_witnesses(
            &mut low_off,
            &mid,
            &sccs,
            None,
            SsccElisionMode::Off,
        )
        .expect("stats_off");
        assert_eq!(stats_off.emitted, 11);
        assert_eq!(stats_off.total(), 11);
        assert!(low_off.proofs.is_empty());
    }

    #[test]
    fn handles_obj_store_any_erased_i64_and_skips_split_value_setters() {
        let layouts = node_layouts();
        let sccs = compute_type_sccs(&layouts);
        let node_ty = TyKind::Class("Node".to_string());
        let any_store = |recv: MirOperand, val: MirOperand, tag: MirOperand| {
            MirStmt::Assign(
                4,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_obj_store_any".to_string(),
                    args: vec![
                        recv,
                        MirOperand::ConstInt(24),
                        val,
                        tag,
                        MirOperand::ConstInt(1),
                        MirOperand::ConstInt(0),
                    ],
                    arg_types: vec![TyKind::Int64; 6],
                    ret_ty: TyKind::Void,
                },
            )
        };
        let func = MirFunction {
            name: "any_stores".to_string(),
            sig: MirFuncSig {
                params: vec![node_ty.clone(), TyKind::Int64, TyKind::Int64, TyKind::Any],
                return_ty: TyKind::Void,
            },
            locals: vec![
                local(0, "node", node_ty.clone()),
                local(1, "erased_val", TyKind::Int64),
                local(2, "dyn_tag", TyKind::Int64),
                local(3, "any_val", TyKind::Any),
                local(4, "tmp", TyKind::Void),
                local(5, "fresh_node", node_ty),
                local(6, "erased_after", TyKind::Int64),
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    // Skipped (`#126` C1): split value setters must not register witness sites.
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(0),
                                MirOperand::Local(1),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env".to_string(),
                            args: vec![
                                MirOperand::Local(0),
                                MirOperand::ConstInt(0),
                                MirOperand::Local(1),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    // 1. LeafVal: const scalar leaf tag.
                    any_store(
                        MirOperand::Local(0),
                        MirOperand::ConstInt(42),
                        MirOperand::ConstInt(TAG_INT),
                    ),
                    // 2. LeafVal: const leaf tag overrides static `TyKind::Any` (`#161`).
                    any_store(
                        MirOperand::Local(0),
                        MirOperand::Local(3),
                        MirOperand::ConstInt(TAG_STRING),
                    ),
                    // 3. LeafVal: null payload regardless of dynamic tag.
                    any_store(
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        MirOperand::Local(2),
                    ),
                    // 4. Emitted: erased `Int64` + dynamic tag (must NOT emit `DiffScc`).
                    any_store(
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::Local(2),
                    ),
                    // 5. Emitted: erased `Int64` + cycle-capable const tag.
                    any_store(
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(TAG_OBJECT),
                    ),
                    // 6. Emitted: erased `Int64` loaded after `fresh_node` (must NOT emit
                    //    `NullOrDisjointTypes` against `Class("Node")`).
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            args: vec![MirOperand::ConstInt(1), MirOperand::ConstInt(32)],
                            arg_types: vec![TyKind::Int64; 2],
                            ret_ty: TyKind::Int64,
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
                    any_store(
                        MirOperand::Local(5),
                        MirOperand::Local(6),
                        MirOperand::Local(2),
                    ),
                ],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let mid = MidFunction::from_mir(&func).expect("mid");
        let mut low = LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low");
        let stats = analyze_and_attach_witnesses(
            &mut low,
            &mid,
            &sccs,
            None,
            SsccElisionMode::Full,
        )
        .expect("any-store witnesses must pass LowVerifier");

        assert_eq!(stats.eliminated_leaf, 3);
        assert_eq!(stats.eliminated_diffscc, 0);
        assert_eq!(stats.eliminated_fresh, 0);
        assert_eq!(stats.eliminated_unique, 0);
        assert_eq!(stats.emitted, 3);
        assert_eq!(stats.total(), 6);
    }

    #[test]
    fn obj_alloc_meta_fresh_and_recursive_call_witness_elision() {
        let layouts = node_layouts();
        let sccs = compute_type_sccs(&layouts);
        let node_ty = TyKind::Class("Node".to_string());
        let nullable_node = TyKind::nullable(node_ty.clone());

        // Pattern: `e = talqor_obj_alloc_meta(...); e.val = n; e.next = 0; e_copy = e;
        //           nxt = make_list(n - 1); nxt_copy = nxt; e_copy.next = nxt_copy`
        let make_fn = |self_store: bool| MirFunction {
            name: "make_list".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
                return_ty: nullable_node.clone(),
            },
            locals: vec![
                local(0, "n", TyKind::Int64),
                local(1, "e", node_ty.clone()),
                local(2, "e_copy", node_ty.clone()),
                local(3, "nxt", nullable_node.clone()),
                local(4, "nxt_copy", nullable_node.clone()),
                local(5, "tmp", TyKind::Void),
                local(6, "filled", TyKind::untyped_list()),
                local(7, "fresh_b", node_ty.clone()),
                local(8, "fresh_b_copy", node_ty.clone()),
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_alloc_meta".to_string(),
                            args: vec![MirOperand::ConstInt(1)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: node_ty.clone(),
                        },
                    ),
                    // Scalar field init + null pointer init on fresh `e`.
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_mem_store_i64".to_string(),
                            args: vec![
                                MirOperand::Local(1),
                                MirOperand::ConstInt(24),
                                MirOperand::Local(0),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64; 4],
                            ret_ty: TyKind::Void,
                        },
                    ),
                    store_stmt(5, MirOperand::Local(1), MirOperand::ConstInt(0)),
                    MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1))),
                    // Recursive/helper call does NOT receive `e`; `e` stays unique & unescaped.
                    MirStmt::Assign(
                        3,
                        MirRValue::Call {
                            func: "make_list".to_string(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: nullable_node.clone(),
                        },
                    ),
                    MirStmt::Assign(4, MirRValue::Use(MirOperand::Local(3))),
                    if self_store {
                        // Guardrail B: Copy-aliased self-store must STILL be emitted (never elided).
                        store_stmt(5, MirOperand::Local(2), MirOperand::Local(1))
                    } else {
                        // `e_copy.next = nxt_copy` -> UniqueOwnedDisjoint
                        store_stmt(5, MirOperand::Local(2), MirOperand::Local(4))
                    },
                    // Fresh `talqor_obj_alloc_meta` with no prior writes + Copy alias -> FreshDisjoint.
                    MirStmt::Assign(
                        7,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_alloc_meta".to_string(),
                            args: vec![MirOperand::ConstInt(1)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: node_ty.clone(),
                        },
                    ),
                    MirStmt::Assign(8, MirRValue::Use(MirOperand::Local(7))),
                    store_stmt(5, MirOperand::Local(8), MirOperand::Local(4)),
                    // Fresh filled open-SCC pointer list followed by store of pre-existing `nxt_copy` -> FreshDisjoint.
                    MirStmt::Assign(
                        6,
                        MirRValue::RuntimeCall {
                            func: "talqor_typed_list_fill_i64".to_string(),
                            args: vec![
                                MirOperand::ConstInt(TAG_OBJECT),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(4),
                            ],
                            arg_types: vec![TyKind::Int64; 3],
                            ret_ty: TyKind::untyped_list(),
                        },
                    ),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_typed_list_store_ptr".to_string(),
                            args: vec![
                                MirOperand::Local(6),
                                MirOperand::ConstInt(0),
                                MirOperand::ConstInt(TAG_OBJECT),
                                MirOperand::Local(4),
                                MirOperand::ConstInt(1),
                                MirOperand::ConstInt(2),
                            ],
                            arg_types: vec![TyKind::Int64; 6],
                            ret_ty: TyKind::Void,
                        },
                    ),
                ],
                terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        // 1. Callee returns `ReturnOwnership::Fresh` -> `ValueFreshAfterReceiver`, 0 barriers emitted.
        let func_fresh = make_fn(false);
        let mid_fresh = MidFunction::from_mir(&func_fresh).expect("mid_fresh");
        let mut abis_fresh = ModuleCallAbiMap::new();
        abis_fresh.insert(
            "make_list".to_string(),
            crate::mir::low::FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Read],
                param_ownership: vec![ParamOwnership::None],
                param_no_header_writes: vec![true],
                return_ownership: ReturnOwnership::Fresh,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        let mut low_fresh =
            LowFunction::from_mid_with_abis(&mid_fresh, &layouts, Some(&abis_fresh))
                .expect("low_fresh");
        let stats_fresh = analyze_and_attach_witnesses(
            &mut low_fresh,
            &mid_fresh,
            &sccs,
            Some(&abis_fresh),
            SsccElisionMode::Full,
        )
        .expect("fresh-callee obj_alloc_meta witnesses must pass LowVerifier");
        assert_eq!(stats_fresh.emitted, 0, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_leaf, 2, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_diffscc, 0, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_fresh, 2, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_unique, 1, "{stats_fresh:?}");

        // 2. Callee returns `ReturnOwnership::Owned` -> `UniqueReceiverDistinctOwner`, 0 barriers emitted.
        let mut low_owned =
            LowFunction::from_mid_with_abis(&mid_fresh, &layouts, None).expect("low_owned");
        let stats_owned = analyze_and_attach_witnesses(
            &mut low_owned,
            &mid_fresh,
            &sccs,
            None,
            SsccElisionMode::Full,
        )
        .expect("owned-callee obj_alloc_meta witnesses must pass LowVerifier");
        assert_eq!(stats_owned.emitted, 0, "{stats_owned:?}");
        assert_eq!(stats_owned.eliminated_leaf, 2, "{stats_owned:?}");
        assert_eq!(stats_owned.eliminated_diffscc, 0, "{stats_owned:?}");
        assert_eq!(stats_owned.eliminated_fresh, 2, "{stats_owned:?}");
        assert_eq!(stats_owned.eliminated_unique, 1, "{stats_owned:?}");

        // 3. Guardrail B: Copy-aliased self-store `e_copy.next = e` stays emitted.
        let func_self = make_fn(true);
        let mid_self = MidFunction::from_mir(&func_self).expect("mid_self");
        let mut low_self =
            LowFunction::from_mid_with_abis(&mid_self, &layouts, None).expect("low_self");
        let stats_self = analyze_and_attach_witnesses(
            &mut low_self,
            &mid_self,
            &sccs,
            None,
            SsccElisionMode::Full,
        )
        .expect("self-store witness pass must verify");
        assert_eq!(stats_self.emitted, 1, "{stats_self:?}");
        assert_eq!(stats_self.eliminated_fresh, 2, "{stats_self:?}");
    }

    #[test]
    fn dynamic_list_set_loop_proves_unique_owned_disjoint_and_rejects_self_store() {
        let layouts: BTreeMap<String, MirTypeLayout> = BTreeMap::new();
        let sccs = compute_type_sccs(&layouts);
        let list_ty = TyKind::untyped_list();

        let make_fn = |self_store: bool| MirFunction {
            name: "build_tree".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Int64],
                return_ty: list_ty.clone(),
            },
            locals: vec![
                local(0, "depth", TyKind::Int64),
                local(1, "arr", list_ty.clone()),
                local(2, "i", TyKind::Int64),
                local(3, "cond", TyKind::Bool),
                local(4, "child", list_ty.clone()),
                local(5, "dummy", TyKind::Int64),
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_fill_dynamic".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(TAG_NONE),
                                    MirOperand::ConstInt(0),
                                    MirOperand::ConstInt(4),
                                ],
                                arg_types: vec![TyKind::Int64; 3],
                                ret_ty: list_ty.clone(),
                            },
                        ),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(0))),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            crate::ast::BinaryOp::Lt,
                            MirOperand::Local(2),
                            MirOperand::ConstInt(4),
                            TyKind::Bool,
                        ),
                    )],
                    terminator: Some(MirTerminator::Branch {
                        cond: MirOperand::Local(3),
                        then_block: 2,
                        else_block: 3,
                    }),
                },
                MirBlock {
                    id: 2,
                    stmts: vec![
                        MirStmt::Assign(
                            4,
                            MirRValue::Call {
                                func: "build_tree".to_string(),
                                args: vec![MirOperand::Local(0)],
                                ret_ty: list_ty.clone(),
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_set".to_string(),
                                args: vec![
                                    MirOperand::Local(1),
                                    MirOperand::Local(2),
                                    MirOperand::ConstInt(crate::runtime::TAG_LIST),
                                    if self_store {
                                        MirOperand::Local(1)
                                    } else {
                                        MirOperand::Local(4)
                                    },
                                ],
                                arg_types: vec![TyKind::Int64; 4],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            5,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_release".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_LIST),
                                    MirOperand::Local(4),
                                ],
                                arg_types: vec![TyKind::Int64; 2],
                                ret_ty: TyKind::Void,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::BinaryOp(
                                crate::ast::BinaryOp::Add,
                                MirOperand::Local(2),
                                MirOperand::ConstInt(1),
                                TyKind::Int64,
                            ),
                        ),
                    ],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 3,
                    stmts: Vec::new(),
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        // 1. Fresh recursive callee -> `UniqueOwnedDisjoint { ValueFreshAfterReceiver }`, 0 barriers emitted.
        let func = make_fn(false);
        let mid = MidFunction::from_mir(&func).expect("mid");
        let mut abis_fresh = ModuleCallAbiMap::new();
        abis_fresh.insert(
            "build_tree".to_string(),
            crate::mir::low::FunctionCallAbiSummary {
                param_access: vec![ArgumentAccess::Read],
                param_ownership: vec![ParamOwnership::None],
                param_no_header_writes: vec![true],
                return_ownership: ReturnOwnership::Fresh,
                is_internal_direct_only: true,
                field_writes: crate::mir::opt::FieldWriteSummary::UNANALYZED,
            },
        );
        let mut low_fresh =
            LowFunction::from_mid_with_abis(&mid, &layouts, Some(&abis_fresh)).expect("low_fresh");
        let stats_fresh = analyze_and_attach_witnesses(
            &mut low_fresh,
            &mid,
            &sccs,
            Some(&abis_fresh),
            SsccElisionMode::Full,
        )
        .expect("fresh dynamic list_set loop must pass LowVerifier");
        assert_eq!(stats_fresh.emitted, 0, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_leaf, 1, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_diffscc, 0, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_fresh, 0, "{stats_fresh:?}");
        assert_eq!(stats_fresh.eliminated_unique, 1, "{stats_fresh:?}");
        assert!(
            low_fresh.proofs.iter().any(|p| matches!(
                p.kind,
                LowProofKind::AcyclicStoreWitness {
                    reason: AcyclicWitnessReason::UniqueOwnedDisjoint {
                        non_alias: MayNotAliasReason::ValueFreshAfterReceiver,
                    },
                    ..
                }
            )),
            "expected UniqueOwnedDisjoint(ValueFreshAfterReceiver), got {:?}",
            low_fresh.proofs
        );

        // 2. Owned callee (without Fresh ABI) -> `UniqueOwnedDisjoint { UniqueReceiverDistinctOwner }`, 0 barriers emitted.
        let mut low_owned =
            LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low_owned");
        let stats_owned = analyze_and_attach_witnesses(
            &mut low_owned,
            &mid,
            &sccs,
            None,
            SsccElisionMode::Full,
        )
        .expect("owned dynamic list_set loop must pass LowVerifier");
        assert_eq!(stats_owned.emitted, 0, "{stats_owned:?}");
        assert_eq!(stats_owned.eliminated_leaf, 1, "{stats_owned:?}");
        assert_eq!(stats_owned.eliminated_unique, 1, "{stats_owned:?}");
        assert!(
            low_owned.proofs.iter().any(|p| matches!(
                p.kind,
                LowProofKind::AcyclicStoreWitness {
                    reason: AcyclicWitnessReason::UniqueOwnedDisjoint {
                        non_alias: MayNotAliasReason::UniqueReceiverDistinctOwner,
                    },
                    ..
                }
            )),
            "expected UniqueOwnedDisjoint(UniqueReceiverDistinctOwner), got {:?}",
            low_owned.proofs
        );

        // 3. Guardrail B: self-store `talqor_list_set(arr, i, TAG_LIST, arr)` emits a barrier
        //    and `LowVerifier` rejects a forged `UniqueOwnedDisjoint` witness on it.
        let func_self = make_fn(true);
        let mid_self = MidFunction::from_mir(&func_self).expect("mid_self");
        let mut low_self =
            LowFunction::from_mid_with_abis(&mid_self, &layouts, None).expect("low_self");
        let stats_self = analyze_and_attach_witnesses(
            &mut low_self,
            &mid_self,
            &sccs,
            None,
            SsccElisionMode::Full,
        )
        .expect("self-store dynamic list_set pass must verify");
        assert_eq!(stats_self.emitted, 1, "{stats_self:?}");
        assert_eq!(stats_self.eliminated_leaf, 1, "{stats_self:?}");
        assert_eq!(stats_self.eliminated_unique, 0, "{stats_self:?}");

        let mut low_forged =
            LowFunction::from_mid_with_abis(&mid_self, &layouts, None).expect("low_forged");
        let (set_blk, set_idx, rx_op, val_op, eff_tok) = low_forged
            .blocks
            .iter()
            .find_map(|b| {
                b.instructions.iter().enumerate().find_map(|(idx, inst)| {
                    if let LowOp::Call {
                        callee: LowCallee::Runtime(name),
                        args,
                        ..
                    } = &inst.op
                    {
                        if name == "talqor_list_set" {
                            return Some((
                                b.id,
                                idx,
                                args[0].clone(),
                                args[3].clone(),
                                inst.effect_flow.expect("effect_flow").input,
                            ));
                        }
                    }
                    None
                })
            })
            .expect("missing talqor_list_set site");
        let forged = LowProof {
            id: 0 as LowProofId,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: rx_op,
                value: val_op,
                effect_token: eff_tok,
                reason: AcyclicWitnessReason::UniqueOwnedDisjoint {
                    non_alias: MayNotAliasReason::UniqueReceiverDistinctOwner,
                },
            },
            definition: LowProofDefinition {
                block: set_blk,
                instruction: set_idx,
            },
        };
        assert!(
            low_forged.attach_verified_proofs(vec![forged]).is_err(),
            "LowVerifier must reject forged UniqueOwnedDisjoint on talqor_list_set(arr, i, TAG_LIST, arr)"
        );
    }

    #[test]
    fn subtype_soundness_rejects_base_sub_diffscc_and_disjoint_types_bypass() {
        // ADR 0015 §5.1 / #95 #1 critical counterexample:
        //   class Base { next: Sub? }
        //   class Sub : Base {}
        //   fn make_cycle(a: Base, b: Sub) { a.next = b }  // called with make_cycle(s, s)
        // One-way `(v_Base, v_Sub)` puts `Base` in an acyclic SCC and `Sub` in a cyclic SCC,
        // so both `acyclic_witness` and `LowVerifier` MUST reject `DiffScc` AND
        // `NullOrDisjointTypes` on `a.next = b`.
        let base_ty = TyKind::Class("Base".to_string());
        let sub_ty = TyKind::Class("Sub".to_string());
        let mut layouts = BTreeMap::new();
        let next_field = MirFieldLayout {
            name: "next".to_string(),
            ty: TyKind::nullable(sub_ty.clone()),
            field_idx: 0,
            slot_offset: 0,
            num_slots: 1,
            byte_offset: 24,
            storage: MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
        };
        layouts.insert(
            "Base".to_string(),
            MirTypeLayout {
                super_class: None,
                vtable_slots: Vec::new(),
                name: "Base".to_string(),
                type_id: 1,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: 0,
                slot_tags: vec![TAG_OBJECT],
                fields: vec![next_field.clone()],
            },
        );
        layouts.insert(
            "Sub".to_string(),
            MirTypeLayout {
                super_class: Some("Base".to_string()),
                vtable_slots: Vec::new(),
                name: "Sub".to_string(),
                type_id: 2,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: META_MAY_CYCLE,
                slot_tags: vec![TAG_OBJECT],
                fields: vec![next_field],
            },
        );
        let sccs = compute_type_sccs(&layouts);
        // Confirm the preconditions of the #95 #1 counterexample:
        assert!(!sccs.scc_of_class("Base").1);
        assert!(sccs.scc_of_class("Sub").1);
        assert_ne!(sccs.scc_of_class("Base").0, sccs.scc_of_class("Sub").0);

        let func = MirFunction {
            name: "make_cycle".to_string(),
            sig: MirFuncSig {
                params: vec![base_ty.clone(), sub_ty.clone()],
                return_ty: TyKind::Void,
            },
            locals: vec![
                local(0, "a", base_ty.clone()),
                local(1, "b", sub_ty.clone()),
                local(2, "dummy", TyKind::Void),
            ],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![store_stmt(2, MirOperand::Local(0), MirOperand::Local(1))],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };
        let mid = MidFunction::from_mir(&func).expect("mid");
        let mut low = LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low");
        let stats = analyze_and_attach_witnesses(
            &mut low,
            &mid,
            &sccs,
            None,
            SsccElisionMode::Full,
        )
        .expect("acyclic witness pass must verify");
        assert_eq!(
            stats.eliminated_diffscc, 0,
            "DiffScc MUST NOT fire on `a: Base; a.next = b: Sub`: {stats:?}"
        );
        assert_eq!(
            stats.eliminated_leaf, 0,
            "Leaf MUST NOT fire when value is cyclic Sub: {stats:?}"
        );
        assert_eq!(stats.emitted, 1, "barrier must remain emitted: {stats:?}");

        // Now forge BOTH `DiffScc` and `NullOrDisjointTypes` witnesses and verify
        // `LowVerifier` rejects BOTH!
        let (store_blk, store_idx, rx_op, val_op, eff_tok) = low
            .blocks
            .iter()
            .find_map(|b| {
                b.instructions.iter().enumerate().find_map(|(idx, inst)| {
                    if let LowOp::Call {
                        callee: LowCallee::Runtime(name),
                        args,
                        ..
                    } = &inst.op
                    {
                        if name == "talqor_intrinsic_obj_store_ptr" {
                            return Some((
                                b.id,
                                idx,
                                args[0].clone(),
                                args[3].clone(),
                                inst.effect_flow.expect("effect_flow").input,
                            ));
                        }
                    }
                    None
                })
            })
            .expect("missing talqor_intrinsic_obj_store_ptr");

        let mut low_forged_diffscc =
            LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low_forged_diffscc");
        let (base_scc, base_cyc) = sccs.scc_of_class("Base");
        let (sub_scc, sub_cyc) = sccs.scc_of_class("Sub");
        let forged_diffscc = LowProof {
            id: 0 as LowProofId,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: rx_op.clone(),
                value: val_op.clone(),
                effect_token: eff_tok,
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc: base_scc,
                    receiver_cyclic: base_cyc,
                    value_scc: sub_scc,
                    value_cyclic: sub_cyc,
                },
            },
            definition: LowProofDefinition {
                block: store_blk,
                instruction: store_idx,
            },
        };
        assert!(
            low_forged_diffscc
                .attach_verified_proofs(vec![forged_diffscc])
                .is_err(),
            "LowVerifier R2 must reject forged DiffScc on `Base.next = Sub`"
        );

        let mut low_forged_disjoint =
            LowFunction::from_mid_with_abis(&mid, &layouts, None).expect("low_forged_disjoint");
        let forged_disjoint = LowProof {
            id: 0 as LowProofId,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: rx_op,
                value: val_op,
                effect_token: eff_tok,
                reason: AcyclicWitnessReason::UniqueOwnedDisjoint {
                    non_alias: MayNotAliasReason::NullOrDisjointTypes,
                },
            },
            definition: LowProofDefinition {
                block: store_blk,
                instruction: store_idx,
            },
        };
        assert!(
            low_forged_disjoint
                .attach_verified_proofs(vec![forged_disjoint])
                .is_err(),
            "LowVerifier must reject forged NullOrDisjointTypes on `Base` vs `Sub`"
        );
    }
}
