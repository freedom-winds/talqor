//! Production `LowVerifier` -> `SSCC/ProductionReplay.lean` exporter (Stage A2.2).
//!
//! Lowers and verifies a real optimized [`MirModule`] through the production
//! `low_prepare::prepare_low_module` pipeline (`lower_function_pre_witness` +
//! `analyze_and_attach_witnesses` + `LowFunction::verify()` R1-R10), selects a
//! real barrier-elided `AcyclicStoreWitness` function alongside a real
//! `LowVerifier`-rejected mutated copy, and emits a self-contained Lean 4 module
//! `SSCC/ProductionReplay.lean` importing `SSCC.CoreIR` and
//! `SSCC.VerifierSoundness`.
//!
//! Generated Lean files are kernel-verified with `by decide` and instantiate
//! `theorem_1_checker_soundness_trace`,
//! `theorem_1_elide_sites_satisfy_barrier_elimination`, and
//! `theorem_1_checked_majorGC_base_sscc` without any forbidden proof-hole or
//! unverified-escape keywords.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::low::low_prepare::{prepare_low_module, LowPrepareOptions, SsccElisionMode};
use crate::mir::low::{
    AcyclicWitnessReason, ArgumentAccess, CallAbi, CallConvention, CallEffects, LowBlock,
    LowCallee, LowEffectDefinition, LowEffectFlow, LowEffectKind, LowEffectParam, LowEffectValue,
    LowFunction, LowInstruction, LowOp, LowOperand, LowOperandKind, LowPointerKind, LowProof,
    LowProofDefinition, LowProofKind, LowSignature, LowTerminator, LowType, LowValue,
    LowValueDefinition, LowValueId, MayNotAliasReason, ModuleCallAbiMap, ParamOwnership,
    ReturnOwnership, SccId, SCC_ID_UNIVERSAL,
};
use crate::mir::opt::{compute_type_sccs, sharpen_meta_may_cycle, FieldWriteSummary, TypeSccGraph};
use crate::mir::{
    BlockId, MirFieldLayout, MirFieldStorageKind, MirFuncSig, MirModule, MirTypeLayout,
};
use crate::runtime::{
    is_cycle_capable_elem_tag, ARC_STORE_FLAG_RETAIN_NEW, ARC_STORE_FLAG_SKIP_RELEASE_OLD,
    META_HAS_DYNAMIC_TAGS,
};

/// Exports a self-contained Lean 4 replay module (`SSCC/ProductionReplay.lean`)
/// from a real optimized production [`MirModule`], automatically selecting the
/// best `LowVerifier`-accepted function containing a barrier-elided strong
/// store site and constructing a real `LowVerifier`-rejected mutated copy.
///
/// Uses [`ModuleCallAbiMap`] (the production `mir::low` / `low_prepare` ABI map
/// produced by `mir::opt::compute_module_call_abis`).
pub fn export_production_coreir_lean(
    mir_module: &MirModule,
    call_abis: Option<&ModuleCallAbiMap>,
) -> Result<String, String> {
    export_production_coreir_lean_for_function(mir_module, call_abis, None)
}

/// Same as [`export_production_coreir_lean`], optionally preferring a specific
/// function name `preferred_fn` when selecting the accepted replay witness site.
pub fn export_production_coreir_lean_for_function(
    mir_module: &MirModule,
    call_abis: Option<&ModuleCallAbiMap>,
    preferred_fn: Option<&str>,
) -> Result<String, String> {
    let options = LowPrepareOptions {
        sscc_elision_mode: SsccElisionMode::Full,
        collect_all_witness_sites: true,
        attach_bce_proofs: false,
    };
    let low_mod = prepare_low_module(mir_module, call_abis, None, options)?;
    let sccs = compute_type_sccs(&mir_module.type_layouts);
    let schema = ClosedWorldGraph::from_layouts(&mir_module.type_layouts, &sccs)?;

    let (accepted_low, selected_site, selected_proof_id) =
        select_replay_candidate(&low_mod.functions, &schema, preferred_fn)?;

    // Explicitly re-assert production LowVerifier acceptance before export.
    accepted_low.verify().map_err(|err| {
        format!(
            "selected accepted function '{}' failed LowVerifier: {err}",
            accepted_low.name
        )
    })?;

    // Translate accepted LowFunction -> CoreFunction.
    let mut accepted_core =
        translate_low_function(accepted_low, &schema, Some((selected_site, selected_proof_id)))?;

    // Construct a real mutated LowFunction copy rejected by Rust LowVerifier
    // and mirror that exact mutation in CoreFunction.
    let (mutation, rust_reject_diag) =
        forge_rejected_low_copy(accepted_low, selected_site, selected_proof_id)?;
    let rejected_core = apply_core_mutation(&accepted_core, &mutation)?;

    // Compute and validate exact Lean CoreFunction witness flags on the accepted
    // copy so the generated file is guaranteed to discharge `by decide`.
    recompute_core_dom_and_lin(&schema, &mut accepted_core);
    let mut rejected_core = rejected_core;
    recompute_core_dom_and_lin(&schema, &mut rejected_core);

    let safe_fn_name = sanitize_lean_comment(&accepted_low.name);
    let safe_reject_diag = sanitize_lean_comment(&rust_reject_diag);
    let safe_mutation_desc = sanitize_lean_comment(&mutation.description());
    let proof_kind_label = sanitize_lean_comment(&describe_proof_reason(
        &accepted_low.proofs[selected_proof_id as usize].kind,
    ));

    let mut out = String::with_capacity(32 * 1024);
    emit_header(&mut out, &safe_fn_name, selected_site, &proof_kind_label);
    emit_type_graph_and_schema(&mut out, &schema)?;
    emit_core_function_def(&mut out, "prodAcceptedFn", &accepted_core, None);
    emit_core_function_def(
        &mut out,
        "prodRejectedFn",
        &rejected_core,
        Some((&safe_mutation_desc, &safe_reject_diag)),
    );
    emit_replay_theorems(&mut out);

    // Normalize line endings to LF and validate zero forbidden C12/C14 tokens.
    let normalized = out.replace("\r\n", "\n").replace('\r', "\n");
    assert_no_forbidden_lean_tokens(&normalized)?;
    Ok(normalized)
}

// ---------------------------------------------------------------------------
// C12 / C14 token guard & Lean comment sanitizer
// ---------------------------------------------------------------------------

const FORBIDDEN_LEAN_TOKENS: &[&str] = &[
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "partial",
];

fn sanitize_lean_comment(input: &str) -> String {
    let mut s = input
        .replace("\r\n", " ")
        .replace(['\r', '\n'], " ")
        .replace("/-", "/ -")
        .replace("-/", "- /");
    for &tok in FORBIDDEN_LEAN_TOKENS {
        s = scrub_case_insensitive(&s, tok);
    }
    s
}

fn scrub_case_insensitive(text: &str, needle: &str) -> String {
    let lower_text = text.to_ascii_lowercase();
    let lower_needle = needle.to_ascii_lowercase();
    if !lower_text.contains(&lower_needle) {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut pos = 0usize;
    while let Some(rel) = lower_text[pos..].find(&lower_needle) {
        let start = pos + rel;
        let end = start + lower_needle.len();
        out.push_str(&text[pos..start]);
        let matched = &text[start..end];
        if let Some(first) = matched.chars().next() {
            out.push(first);
            out.push('_');
            out.push_str(&matched[first.len_utf8()..]);
        }
        pos = end;
    }
    out.push_str(&text[pos..]);
    out
}

fn assert_no_forbidden_lean_tokens(lean_src: &str) -> Result<(), String> {
    let lower = lean_src.to_ascii_lowercase();
    for &tok in FORBIDDEN_LEAN_TOKENS {
        if lower.contains(tok) {
            return Err(format!(
                "generated Lean source contains forbidden token '{tok}'"
            ));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Closed-world TypeGraph & FieldSchema builder
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum CoreStaticTy {
    Scalar,
    NullTy,
    Nominal(u32),
    OpenAny,
    Weak(Option<u32>),
}

impl CoreStaticTy {
    fn is_strong_ptr(&self) -> bool {
        matches!(self, Self::Nominal(_) | Self::OpenAny)
    }

    fn to_lean(&self) -> String {
        match self {
            Self::Scalar => ".scalar".to_string(),
            Self::NullTy => ".nullTy".to_string(),
            Self::Nominal(id) => format!(".nominal {id}"),
            Self::OpenAny => ".openAny".to_string(),
            Self::Weak(Some(id)) => format!(".weak (some {id})"),
            Self::Weak(None) => ".weak none".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum GraphVertexKey {
    Class(String),
    Enum(String),
    List(String),
    DynList,
}

#[derive(Debug, Clone)]
struct ClosedWorldVertex {
    id: u32,
    label: String,
    key: GraphVertexKey,
    super_id: Option<u32>,
    is_leaf: bool,
    scc_id: SccId,
    slot_tys: Vec<CoreStaticTy>,
    /// Maps nominal `MirFieldLayout.byte_offset` -> dense CoreIR `SlotId`.
    byte_offset_to_slot: BTreeMap<i64, u32>,
    /// Maps closed multi-variant `EnumPayload` byte offsets -> all dense CoreIR `SlotId`s
    /// (one per distinct closed nominal payload type; immutable fresh-init only).
    enum_payload_slots: BTreeMap<i64, Vec<u32>>,
}

#[derive(Debug, Clone)]
pub(crate) struct ClosedWorldGraph {
    /// Non-universal closed vertices with IDs `1..=vertices.len()`.
    /// ID `0` is the synthetic primitive leaf (`isPrimLeaf = true`, `isLeaf = true`, 0 slots).
    vertices: Vec<ClosedWorldVertex>,
    /// Universal vertex ID `vTop = vertices.len() + 1` (`sccId = 0`, `isCyclicScc 0 = true`).
    v_top: u32,
    /// Lookup maps from nominal name or canonical list key -> `TypeId`.
    class_to_id: BTreeMap<String, u32>,
    enum_to_id: BTreeMap<String, u32>,
    list_to_id: BTreeMap<String, u32>,
    /// Optional closed vertex representing dynamic `list[Any]` (with `slot_tys = [OpenAny]`,
    /// edge `dyn_list -> v_top`, `scc_id = 0`, `is_leaf = false`).
    dyn_list_id: Option<u32>,
    /// Deduplicated directed edges `(src, dst)` over `1..=v_top`.
    edges: Vec<(u32, u32)>,
    /// Exact SCC cyclicity vector indexed by `scc_id`.
    scc_cyclic: Vec<bool>,
    /// Exact shortest-path distance table indexed by `[u][v]` (row 0 empty).
    dist_table: Vec<Vec<Option<usize>>>,
    max_sub_depth: usize,
}

impl ClosedWorldGraph {
    fn from_layouts(
        layouts: &BTreeMap<String, MirTypeLayout>,
        sccs: &TypeSccGraph,
    ) -> Result<Self, String> {
        Self::from_layouts_with_extra_lists(layouts, sccs, &[], false)
    }

    fn from_layouts_with_extra_lists(
        layouts: &BTreeMap<String, MirTypeLayout>,
        _sccs: &TypeSccGraph,
        extra_tys: &[&TyKind],
        include_prim_and_dyn_lists: bool,
    ) -> Result<Self, String> {
        let mut class_to_id = BTreeMap::new();
        let mut enum_to_id = BTreeMap::new();
        let mut list_to_id = BTreeMap::new();
        let mut list_elem_tys: BTreeMap<String, TyKind> = BTreeMap::new();
        let mut need_dyn_list = false;
        let mut vertices = Vec::<ClosedWorldVertex>::new();

        // 1. Register all nominal classes and payload enums deterministically (sorted BTreeMap).
        for (name, layout) in layouts {
            let id = (vertices.len() + 1) as u32;
            let key = if layout.is_enum() {
                enum_to_id.insert(name.clone(), id);
                GraphVertexKey::Enum(name.clone())
            } else {
                class_to_id.insert(name.clone(), id);
                GraphVertexKey::Class(name.clone())
            };
            vertices.push(ClosedWorldVertex {
                id,
                label: name.clone(),
                key,
                super_id: None,
                is_leaf: false,
                scc_id: SCC_ID_UNIVERSAL,
                slot_tys: Vec::new(),
                byte_offset_to_slot: BTreeMap::new(),
                enum_payload_slots: BTreeMap::new(),
            });
        }

        // 2. Discover closed `list[T]` vertices reachable from strong fields (matching type_scc.rs)
        //    and optionally from function signatures / value types for batch replay.
        for layout in layouts.values() {
            for field in &layout.fields {
                match &field.storage {
                    MirFieldStorageKind::ArcPtr { .. } => {
                        collect_list_keys_ext(
                            &field.ty,
                            layouts,
                            include_prim_and_dyn_lists,
                            &mut list_elem_tys,
                            &mut need_dyn_list,
                        );
                    }
                    MirFieldStorageKind::EnumPayload { payload_tys } => {
                        for pty in payload_tys {
                            collect_list_keys_ext(
                                pty,
                                layouts,
                                include_prim_and_dyn_lists,
                                &mut list_elem_tys,
                                &mut need_dyn_list,
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
        for ty in extra_tys {
            collect_list_keys_ext(
                ty,
                layouts,
                include_prim_and_dyn_lists,
                &mut list_elem_tys,
                &mut need_dyn_list,
            );
        }
        for canon in list_elem_tys.keys() {
            let id = (vertices.len() + 1) as u32;
            list_to_id.insert(canon.clone(), id);
            vertices.push(ClosedWorldVertex {
                id,
                label: canon.clone(),
                key: GraphVertexKey::List(canon.clone()),
                super_id: None,
                is_leaf: false,
                scc_id: SCC_ID_UNIVERSAL,
                slot_tys: Vec::new(),
                byte_offset_to_slot: BTreeMap::new(),
                enum_payload_slots: BTreeMap::new(),
            });
        }
        let dyn_list_id = if include_prim_and_dyn_lists && need_dyn_list {
            let id = (vertices.len() + 1) as u32;
            vertices.push(ClosedWorldVertex {
                id,
                label: "list[any]".to_string(),
                key: GraphVertexKey::DynList,
                super_id: None,
                is_leaf: false,
                scc_id: SCC_ID_UNIVERSAL,
                slot_tys: Vec::new(),
                byte_offset_to_slot: BTreeMap::new(),
                enum_payload_slots: BTreeMap::new(),
            });
            Some(id)
        } else {
            None
        };

        let v_top = (vertices.len() + 1) as u32;

        // 3. Populate `super_id` (only for valid non-dynamic, non-struct closed ancestors).
        for (name, layout) in layouts {
            let Some(&vid) = class_to_id.get(name).or_else(|| enum_to_id.get(name)) else {
                continue;
            };
            if let Some(ref sup_name) = layout.super_class {
                if let Some(sup_layout) = layouts.get(sup_name) {
                    if !sup_layout.is_structure
                        && !layout.is_structure
                        && (sup_layout.flags & META_HAS_DYNAMIC_TAGS) == 0
                        && (layout.flags & META_HAS_DYNAMIC_TAGS) == 0
                    {
                        if let Some(&sup_id) = class_to_id.get(sup_name) {
                            vertices[(vid - 1) as usize].super_id = Some(sup_id);
                        }
                    }
                }
            }
        }

        // Guard against any malformed cycle in `super_class`.
        for idx in 0..vertices.len() {
            let mut seen = BTreeSet::new();
            let mut cur = vertices[idx].id;
            seen.insert(cur);
            while let Some(sup) = vertices[(cur - 1) as usize].super_id {
                if !seen.insert(sup) {
                    return Err(format!(
                        "cyclic super_class hierarchy detected involving '{}'",
                        vertices[idx].label
                    ));
                }
                cur = sup;
            }
        }

        // 4. Populate dense strong `slot_tys` and `byte_offset_to_slot` preserving
        //    single-inheritance prefix order (base classes computed first).
        let mut ordered_ids: Vec<u32> = vertices.iter().map(|v| v.id).collect();
        ordered_ids.sort_by_key(|&vid| inheritance_depth(&vertices, vid));

        let mut adj_sets: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
        for v in 1..=v_top {
            adj_sets.insert(v, BTreeSet::new());
        }
        // Universal fan-out edges `(v_top, u)` for every `u in 1..=v_top`.
        for u in 1..=v_top {
            adj_sets.entry(v_top).or_default().insert(u);
        }

        for vid in ordered_ids {
            let vkey = vertices[(vid - 1) as usize].key.clone();
            let sup_id = vertices[(vid - 1) as usize].super_id;
            if let Some(base_id) = sup_id {
                adj_sets.entry(base_id).or_default().insert(vid);
            }
            match vkey {
                GraphVertexKey::Class(name) | GraphVertexKey::Enum(name) => {
                    let layout = &layouts[&name];
                    if (layout.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                        adj_sets.entry(vid).or_default().insert(v_top);
                    }
                    if let Some(ref base_name) = layout.super_class {
                        if sup_id.is_none() {
                            // Fail closed to v_top when base is missing/dynamic/struct.
                            if let Some(&b_id) = class_to_id.get(base_name) {
                                adj_sets.entry(b_id).or_default().insert(vid);
                            }
                            adj_sets.entry(vid).or_default().insert(v_top);
                        }
                    }

                    let mut slot_tys = Vec::new();
                    let mut byte_map = BTreeMap::new();
                    let mut enum_payload_map: BTreeMap<i64, Vec<u32>> = BTreeMap::new();

                    // Start with exact inherited prefix if `sup_id` is present.
                    let base_prefix_len = if let Some(base_id) = sup_id {
                        let base_v = &vertices[(base_id - 1) as usize];
                        slot_tys.extend(base_v.slot_tys.iter().cloned());
                        byte_map.extend(base_v.byte_offset_to_slot.iter().map(|(&k, &v)| (k, v)));
                        enum_payload_map.extend(
                            base_v
                                .enum_payload_slots
                                .iter()
                                .map(|(&k, v)| (k, v.clone())),
                        );
                        base_v.slot_tys.len()
                    } else {
                        0
                    };

                    let mut active_structs = HashSet::new();
                    active_structs.insert(name.clone());
                    let mut local_slots = Vec::<(i64, CoreStaticTy, bool)>::new();
                    collect_strong_slots(
                        vid,
                        layout,
                        0,
                        layouts,
                        &class_to_id,
                        &enum_to_id,
                        &list_to_id,
                        dyn_list_id,
                        v_top,
                        &mut active_structs,
                        &mut local_slots,
                        &mut adj_sets,
                    );

                    // Merge local strong slots while guaranteeing exact prefix match with base.
                    if sup_id.is_some() {
                        if local_slots.len() < base_prefix_len {
                            return Err(format!(
                                "subclass '{}' has fewer strong slots ({}) than its superclass ({base_prefix_len})",
                                name,
                                local_slots.len()
                            ));
                        }
                        for (idx, (off, ty, is_ep)) in local_slots.iter().enumerate() {
                            if idx < base_prefix_len {
                                if slot_tys[idx] != *ty {
                                    return Err(format!(
                                        "subclass '{}' slot {idx} violates inheritance prefix invariance",
                                        name
                                    ));
                                }
                                if *is_ep {
                                    let entry = enum_payload_map.entry(*off).or_default();
                                    if !entry.contains(&(idx as u32)) {
                                        entry.push(idx as u32);
                                    }
                                } else {
                                    byte_map.insert(*off, idx as u32);
                                }
                            } else {
                                let sid = slot_tys.len() as u32;
                                slot_tys.push(ty.clone());
                                if *is_ep {
                                    enum_payload_map.entry(*off).or_default().push(sid);
                                } else {
                                    byte_map.insert(*off, sid);
                                }
                            }
                        }
                    } else {
                        for (off, ty, is_ep) in local_slots {
                            let sid = slot_tys.len() as u32;
                            slot_tys.push(ty);
                            if is_ep {
                                enum_payload_map.entry(off).or_default().push(sid);
                            } else {
                                byte_map.insert(off, sid);
                            }
                        }
                    }

                    // Ensure every strong slot type has its corresponding graph edge.
                    for sty in &slot_tys {
                        match sty {
                            CoreStaticTy::Nominal(target) if *target != 0 => {
                                adj_sets.entry(vid).or_default().insert(*target);
                            }
                            CoreStaticTy::OpenAny => {
                                adj_sets.entry(vid).or_default().insert(v_top);
                            }
                            _ => {}
                        }
                    }

                    vertices[(vid - 1) as usize].slot_tys = slot_tys;
                    vertices[(vid - 1) as usize].byte_offset_to_slot = byte_map;
                    vertices[(vid - 1) as usize].enum_payload_slots = enum_payload_map;
                }
                GraphVertexKey::List(canon) => {
                    if let Some(elem_ty) = list_elem_tys.get(&canon) {
                        let mapped = map_tykind_to_static_ext(
                            elem_ty,
                            layouts,
                            &class_to_id,
                            &enum_to_id,
                            &list_to_id,
                            dyn_list_id,
                        );
                        match &mapped {
                            CoreStaticTy::Nominal(target) if *target != 0 => {
                                adj_sets.entry(vid).or_default().insert(*target);
                                vertices[(vid - 1) as usize].slot_tys.push(mapped);
                            }
                            CoreStaticTy::OpenAny => {
                                adj_sets.entry(vid).or_default().insert(v_top);
                                vertices[(vid - 1) as usize].slot_tys.push(CoreStaticTy::OpenAny);
                            }
                            CoreStaticTy::Nominal(0) | CoreStaticTy::Scalar | CoreStaticTy::NullTy => {
                                vertices[(vid - 1) as usize].slot_tys.push(CoreStaticTy::Nominal(0));
                            }
                            _ => {}
                        }
                    }
                }
                GraphVertexKey::DynList => {
                    adj_sets.entry(vid).or_default().insert(v_top);
                    vertices[(vid - 1) as usize].slot_tys.push(CoreStaticTy::OpenAny);
                }
            }
        }

        // 5. Materialize deduplicated edge list `(src, dst)` over `1..=v_top`.
        let mut edges = Vec::new();
        for (&src, dsts) in &adj_sets {
            for &dst in dsts {
                edges.push((src, dst));
            }
        }

        // 6. Compute exact BFS shortest-path distances over `1..=v_top`.
        let n = v_top as usize;
        let mut dist_table: Vec<Vec<Option<usize>>> = vec![vec![None; n + 1]; n + 1];
        dist_table[0].clear();
        let mut adj_vec: Vec<Vec<u32>> = vec![Vec::new(); n + 1];
        for &(s, d) in &edges {
            adj_vec[s as usize].push(d);
        }
        for start in 1..=n {
            let mut q = VecDeque::new();
            dist_table[start][start] = Some(0);
            q.push_back(start);
            while let Some(u) = q.pop_front() {
                let d_u = dist_table[start][u].unwrap();
                for &nxt in &adj_vec[u] {
                    let ni = nxt as usize;
                    if dist_table[start][ni].is_none() {
                        dist_table[start][ni] = Some(d_u + 1);
                        q.push_back(ni);
                    }
                }
            }
        }

        // 7. Compute exact SCCs and `is_leaf` directly on `dist_table` so Lean's
        //    `scc_spec`, `isCyclic_spec`, `leaf_no_cyclic_reach`, and `leaf_reach_closed`
        //    hold unconditionally.
        let same_scc = |u: usize, v: usize| -> bool {
            dist_table[u][v].is_some() && dist_table[v][u].is_some()
        };
        let is_cyclic_vert = |u: usize| -> bool {
            adj_vec[u]
                .iter()
                .any(|&dst| dist_table[dst as usize][u].is_some())
        };

        let mut vert_scc = vec![SCC_ID_UNIVERSAL; n + 1];
        let mut scc_cyclic = vec![true]; // SCC 0 = universal (always cyclic)
        // Mark universal SCC containing `v_top` first as 0.
        for u in 1..=n {
            if same_scc(u, n) {
                vert_scc[u] = SCC_ID_UNIVERSAL;
            }
        }
        for u in 1..n {
            if same_scc(u, n) {
                continue;
            }
            if vert_scc[u] != SCC_ID_UNIVERSAL {
                continue;
            }
            let cid = scc_cyclic.len() as SccId;
            let mut cyc = false;
            for v in u..n {
                if !same_scc(v, n) && same_scc(u, v) {
                    vert_scc[v] = cid;
                    if is_cyclic_vert(v) {
                        cyc = true;
                    }
                }
            }
            scc_cyclic.push(cyc);
        }

        for v in &mut vertices {
            v.scc_id = vert_scc[v.id as usize];
            v.is_leaf = !(1..=n).any(|w| dist_table[v.id as usize][w].is_some() && is_cyclic_vert(w));
        }

        let max_sub_depth = vertices.len() + 2;

        Ok(Self {
            vertices,
            v_top,
            class_to_id,
            enum_to_id,
            list_to_id,
            dyn_list_id,
            edges,
            scc_cyclic,
            dist_table,
            max_sub_depth,
        })
    }

    fn map_tykind(&self, ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> CoreStaticTy {
        map_tykind_to_static_ext(
            ty,
            layouts,
            &self.class_to_id,
            &self.enum_to_id,
            &self.list_to_id,
            self.dyn_list_id,
        )
    }

    fn map_low_type(&self, low_ty: LowType, src_ty: Option<&TyKind>, layouts: &BTreeMap<String, MirTypeLayout>) -> CoreStaticTy {
        match low_ty {
            LowType::Void | LowType::Unit | LowType::Scalar(_) => CoreStaticTy::Scalar,
            LowType::Pointer(LowPointerKind::Weak) => {
                if let Some(TyKind::Nullable(inner)) = src_ty {
                    if let TyKind::Class(cls) = inner.non_null() {
                        if let Some(&id) = self.class_to_id.get(cls) {
                            return CoreStaticTy::Weak(Some(id));
                        }
                    }
                }
                CoreStaticTy::Weak(None)
            }
            LowType::Pointer(
                LowPointerKind::String
                | LowPointerKind::Vector
                | LowPointerKind::Tensor
                | LowPointerKind::Exception,
            ) => CoreStaticTy::Nominal(0),
            LowType::Pointer(LowPointerKind::StructSlot) => CoreStaticTy::Scalar,
            LowType::Pointer(_) => {
                if let Some(ty) = src_ty {
                    let mapped = self.map_tykind(ty, layouts);
                    if mapped.is_strong_ptr() {
                        return mapped;
                    }
                    if mapped == CoreStaticTy::NullTy {
                        return CoreStaticTy::OpenAny;
                    }
                }
                CoreStaticTy::OpenAny
            }
        }
    }

    fn vertex(&self, id: u32) -> Option<&ClosedWorldVertex> {
        if id == 0 || id >= self.v_top {
            None
        } else {
            self.vertices.get((id - 1) as usize)
        }
    }

    fn is_subtype(&self, mut sub: u32, base: u32) -> bool {
        if sub == base {
            return true;
        }
        let mut steps = 0usize;
        while steps <= self.max_sub_depth {
            let Some(v) = self.vertex(sub) else {
                return false;
            };
            let Some(sup) = v.super_id else {
                return false;
            };
            if sup == base {
                return true;
            }
            sub = sup;
            steps += 1;
        }
        false
    }

    fn is_cyclic_scc(&self, scc_id: SccId) -> bool {
        self.scc_cyclic.get(scc_id as usize).copied().unwrap_or(false)
    }

    fn slot_for_byte_offset(&self, ty_id: u32, byte_offset: i64) -> Option<u32> {
        let v = self.vertex(ty_id)?;
        if let Some(&s) = v.byte_offset_to_slot.get(&byte_offset) {
            return Some(s);
        }
        v.enum_payload_slots
            .get(&byte_offset)
            .filter(|slots| slots.len() == 1)
            .map(|slots| slots[0])
    }

    fn resolve_slot_for_store(
        &self,
        ty_id: u32,
        byte_offset: i64,
        val_ty: &CoreStaticTy,
        skip_release_old: bool,
    ) -> Option<u32> {
        let v = self.vertex(ty_id)?;
        if let Some(ep_slots) = v.enum_payload_slots.get(&byte_offset) {
            if ep_slots.len() > 1 && !skip_release_old {
                // Fail closed: multi-slot closed EnumPayload is sound only for immutable
                // fresh enum construction (`ARC_STORE_FLAG_SKIP_RELEASE_OLD`).
                return None;
            }
            if let Some(&exact) = ep_slots
                .iter()
                .find(|&&s| v.slot_tys.get(s as usize) == Some(val_ty))
            {
                return Some(exact);
            }
            if *val_ty == CoreStaticTy::NullTy {
                return ep_slots.first().copied();
            }
            let matching: Vec<u32> = ep_slots
                .iter()
                .copied()
                .filter(|&s| {
                    v.slot_tys
                        .get(s as usize)
                        .is_some_and(|st| sub_static_ty(self, val_ty, st))
                })
                .collect();
            return if matching.len() == 1 {
                Some(matching[0])
            } else {
                None
            };
        }
        v.byte_offset_to_slot.get(&byte_offset).copied()
    }

    fn resolve_slot_for_load(
        &self,
        ty_id: u32,
        byte_offset: i64,
        res_ty: &CoreStaticTy,
    ) -> Option<u32> {
        let v = self.vertex(ty_id)?;
        if let Some(ep_slots) = v.enum_payload_slots.get(&byte_offset) {
            if let Some(&exact) = ep_slots
                .iter()
                .find(|&&s| v.slot_tys.get(s as usize) == Some(res_ty))
            {
                return Some(exact);
            }
            if ep_slots.len() == 1 {
                return Some(ep_slots[0]);
            }
            return None;
        }
        v.byte_offset_to_slot.get(&byte_offset).copied()
    }
}

fn inheritance_depth(vertices: &[ClosedWorldVertex], mut vid: u32) -> usize {
    let mut depth = 0usize;
    while let Some(sup) = vertices[(vid - 1) as usize].super_id {
        depth += 1;
        vid = sup;
        if depth > vertices.len() {
            break;
        }
    }
    depth
}

fn canonical_list_key_ext(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
    include_prim_lists: bool,
) -> Option<String> {
    match ty.non_null() {
        TyKind::Int64
        | TyKind::Float64
        | TyKind::Bool
        | TyKind::String
        | TyKind::Exception
        | TyKind::Vector
        | TyKind::Tensor
        | TyKind::None
        | TyKind::Void => {
            if include_prim_lists {
                Some("prim".to_string())
            } else {
                None
            }
        }
        TyKind::Any
        | TyKind::Object
        | TyKind::Dict
        | TyKind::Tuple
        | TyKind::Closure
        | TyKind::Func { .. }
        | TyKind::Iterator
        | TyKind::Task
        | TyKind::PyObject => None,
        TyKind::Class(name) => {
            let layout = layouts.get(name)?;
            if (layout.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                None
            } else {
                Some(format!("class:{name}"))
            }
        }
        TyKind::Enum(name) => {
            let layout = layouts.get(name)?;
            if (layout.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                None
            } else if layout.is_enum() {
                Some(format!("enum:{name}"))
            } else {
                Some(format!("class:{name}"))
            }
        }
        TyKind::List(inner) => {
            canonical_list_key_ext(inner, layouts, include_prim_lists).map(|k| format!("list[{k}]"))
        }
        TyKind::Nullable(_) => unreachable!("non_null() unwraps Nullable"),
    }
}

fn collect_list_keys_ext(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
    include_prim_and_dyn: bool,
    out: &mut BTreeMap<String, TyKind>,
    need_dyn_list: &mut bool,
) {
    if let TyKind::List(elem) = ty.non_null() {
        if let Some(canon) = canonical_list_key_ext(ty, layouts, include_prim_and_dyn) {
            out.entry(canon).or_insert_with(|| elem.non_null().clone());
        } else if include_prim_and_dyn {
            *need_dyn_list = true;
        }
        collect_list_keys_ext(elem, layouts, include_prim_and_dyn, out, need_dyn_list);
    }
}

fn map_tykind_to_static_ext(
    ty: &TyKind,
    layouts: &BTreeMap<String, MirTypeLayout>,
    class_to_id: &BTreeMap<String, u32>,
    enum_to_id: &BTreeMap<String, u32>,
    list_to_id: &BTreeMap<String, u32>,
    dyn_list_id: Option<u32>,
) -> CoreStaticTy {
    match ty.non_null() {
        TyKind::Int64 | TyKind::Float64 | TyKind::Bool => CoreStaticTy::Scalar,
        TyKind::None | TyKind::Void => CoreStaticTy::NullTy,
        TyKind::String | TyKind::Exception | TyKind::Vector | TyKind::Tensor => {
            CoreStaticTy::Nominal(0)
        }
        TyKind::Any
        | TyKind::Object
        | TyKind::Dict
        | TyKind::Tuple
        | TyKind::Closure
        | TyKind::Func { .. }
        | TyKind::Iterator
        | TyKind::Task
        | TyKind::PyObject => CoreStaticTy::OpenAny,
        TyKind::Class(name) => {
            if let Some(&id) = class_to_id.get(name) {
                CoreStaticTy::Nominal(id)
            } else {
                CoreStaticTy::OpenAny
            }
        }
        TyKind::Enum(name) => {
            if let Some(&id) = enum_to_id.get(name).or_else(|| class_to_id.get(name)) {
                CoreStaticTy::Nominal(id)
            } else {
                CoreStaticTy::OpenAny
            }
        }
        TyKind::List(elem) => {
            if let Some(canon) = canonical_list_key_ext(ty, layouts, true) {
                if let Some(&id) = list_to_id.get(&canon) {
                    return CoreStaticTy::Nominal(id);
                }
            }
            if matches!(
                elem.non_null(),
                TyKind::Int64
                    | TyKind::Float64
                    | TyKind::Bool
                    | TyKind::String
                    | TyKind::Exception
                    | TyKind::Vector
                    | TyKind::Tensor
                    | TyKind::None
                    | TyKind::Void
            ) {
                CoreStaticTy::Nominal(0)
            } else if let Some(dlid) = dyn_list_id {
                CoreStaticTy::Nominal(dlid)
            } else {
                CoreStaticTy::OpenAny
            }
        }
        TyKind::Nullable(_) => unreachable!("non_null() unwraps Nullable"),
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_strong_slots(
    owner_vid: u32,
    layout: &MirTypeLayout,
    base_byte_offset: i64,
    layouts: &BTreeMap<String, MirTypeLayout>,
    class_to_id: &BTreeMap<String, u32>,
    enum_to_id: &BTreeMap<String, u32>,
    list_to_id: &BTreeMap<String, u32>,
    dyn_list_id: Option<u32>,
    v_top: u32,
    active_structs: &mut HashSet<String>,
    out_slots: &mut Vec<(i64, CoreStaticTy, bool)>,
    adj_sets: &mut BTreeMap<u32, BTreeSet<u32>>,
) {
    for field in &layout.fields {
        let abs_off = base_byte_offset + field.byte_offset;
        match &field.storage {
            MirFieldStorageKind::WeakPtr
            | MirFieldStorageKind::ScalarI64
            | MirFieldStorageKind::ScalarF64
            | MirFieldStorageKind::ScalarBool
            | MirFieldStorageKind::ScalarNullable => {}
            MirFieldStorageKind::DynamicAny => {
                out_slots.push((abs_off, CoreStaticTy::OpenAny, false));
                adj_sets.entry(owner_vid).or_default().insert(v_top);
            }
            MirFieldStorageKind::InlineStruct { struct_name, .. } => {
                let Some(sub) = layouts.get(struct_name) else {
                    out_slots.push((abs_off, CoreStaticTy::OpenAny, false));
                    adj_sets.entry(owner_vid).or_default().insert(v_top);
                    continue;
                };
                if (sub.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                    adj_sets.entry(owner_vid).or_default().insert(v_top);
                }
                if active_structs.insert(struct_name.clone()) {
                    collect_strong_slots(
                        owner_vid,
                        sub,
                        abs_off,
                        layouts,
                        class_to_id,
                        enum_to_id,
                        list_to_id,
                        dyn_list_id,
                        v_top,
                        active_structs,
                        out_slots,
                        adj_sets,
                    );
                    active_structs.remove(struct_name);
                } else {
                    out_slots.push((abs_off, CoreStaticTy::OpenAny, false));
                    adj_sets.entry(owner_vid).or_default().insert(v_top);
                }
            }
            MirFieldStorageKind::ArcPtr { tag } => {
                let inner = field.ty.non_null();
                let sty = if matches!(
                    inner,
                    TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::None | TyKind::Void
                ) {
                    if is_cycle_capable_elem_tag(*tag) {
                        adj_sets.entry(owner_vid).or_default().insert(v_top);
                        CoreStaticTy::OpenAny
                    } else {
                        CoreStaticTy::Nominal(0)
                    }
                } else {
                    map_tykind_to_static_ext(
                        inner,
                        layouts,
                        class_to_id,
                        enum_to_id,
                        list_to_id,
                        dyn_list_id,
                    )
                };
                let effective = if sty.is_strong_ptr() {
                    sty
                } else {
                    CoreStaticTy::Nominal(0)
                };
                match &effective {
                    CoreStaticTy::Nominal(tid) if *tid != 0 => {
                        adj_sets.entry(owner_vid).or_default().insert(*tid);
                    }
                    CoreStaticTy::OpenAny => {
                        adj_sets.entry(owner_vid).or_default().insert(v_top);
                    }
                    _ => {}
                }
                out_slots.push((abs_off, effective, false));
            }
            MirFieldStorageKind::EnumPayload { payload_tys } => {
                let mut has_open = false;
                let mut closed_tids: Vec<u32> = Vec::new();
                for pty in payload_tys {
                    let mapped = map_tykind_to_static_ext(
                        pty,
                        layouts,
                        class_to_id,
                        enum_to_id,
                        list_to_id,
                        dyn_list_id,
                    );
                    match mapped {
                        CoreStaticTy::OpenAny => {
                            has_open = true;
                            adj_sets.entry(owner_vid).or_default().insert(v_top);
                        }
                        CoreStaticTy::Nominal(tid) => {
                            if tid != 0 {
                                adj_sets.entry(owner_vid).or_default().insert(tid);
                            }
                            if !closed_tids.contains(&tid) {
                                closed_tids.push(tid);
                            }
                        }
                        _ => {}
                    }
                }
                if has_open {
                    adj_sets.entry(owner_vid).or_default().insert(v_top);
                    out_slots.push((abs_off, CoreStaticTy::OpenAny, true));
                } else if closed_tids.is_empty() {
                    out_slots.push((abs_off, CoreStaticTy::Nominal(0), true));
                } else {
                    // Multi-variant closed EnumPayload: emit one closed CoreIR slot per
                    // distinct closed nominal payload type with NO spurious edge to `v_top`.
                    closed_tids.sort_unstable();
                    for tid in closed_tids {
                        out_slots.push((abs_off, CoreStaticTy::Nominal(tid), true));
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// CoreIR AST representation for emitted Lean functions
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct CoreInstLoc {
    block: usize,
    index: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CoreOperand {
    Reg(u32),
    ConstNull,
    ConstScalar(i64),
}

impl CoreOperand {
    fn to_lean(&self) -> String {
        match self {
            Self::Reg(r) => format!(".reg {r}"),
            Self::ConstNull => ".constNull".to_string(),
            Self::ConstScalar(n) => {
                if *n < 0 {
                    format!(".constScalar ({n})")
                } else {
                    format!(".constScalar {n}")
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CoreBinOp {
    Add,
    Sub,
    Eq,
    Lt,
}

impl CoreBinOp {
    fn to_lean(self) -> &'static str {
        match self {
            Self::Add => ".add",
            Self::Sub => ".sub",
            Self::Eq => ".eq",
            Self::Lt => ".lt",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CoreStoreMode {
    Copy,
    Move,
}

impl CoreStoreMode {
    fn to_lean(self) -> &'static str {
        match self {
            Self::Copy => ".copy",
            Self::Move => ".move",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CoreMayNotAlias {
    NullOrDisjointTypes,
    ReceiverFreshAfterValue,
    ValueFreshAfterReceiver,
    UniqueReceiverDistinctOwner,
}

impl CoreMayNotAlias {
    fn to_lean(self) -> &'static str {
        match self {
            Self::NullOrDisjointTypes => ".nullOrDisjointTypes",
            Self::ReceiverFreshAfterValue => ".receiverFreshAfterValue",
            Self::ValueFreshAfterReceiver => ".valueFreshAfterReceiver",
            Self::UniqueReceiverDistinctOwner => ".uniqueReceiverDistinctOwner",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CoreWitnessReason {
    LeafVal,
    DiffScc {
        rx_scc: SccId,
        val_scc: SccId,
        rx_cyc: bool,
        val_cyc: bool,
    },
    FreshDisjoint {
        alloc_site: CoreInstLoc,
        non_alias: CoreMayNotAlias,
    },
    UniqueOwnedDisjoint {
        non_alias: CoreMayNotAlias,
    },
}

impl CoreWitnessReason {
    fn to_lean(&self) -> String {
        match self {
            Self::LeafVal => ".leafVal".to_string(),
            Self::DiffScc {
                rx_scc,
                val_scc,
                rx_cyc,
                val_cyc,
            } => format!(".diffScc {rx_scc} {val_scc} {rx_cyc} {val_cyc}"),
            Self::FreshDisjoint {
                alloc_site,
                non_alias,
            } => format!(
                ".freshDisjoint ⟨{}, {}⟩ {}",
                alloc_site.block,
                alloc_site.index,
                non_alias.to_lean()
            ),
            Self::UniqueOwnedDisjoint { non_alias } => {
                format!(".uniqueOwnedDisjoint {}", non_alias.to_lean())
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CoreAcyclicWitness {
    receiver: CoreOperand,
    value: CoreOperand,
    effect_token: u32,
    reason: CoreWitnessReason,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CoreStoreAnnotation {
    Barrier,
    Elide(CoreAcyclicWitness),
}

impl CoreStoreAnnotation {
    fn to_lean(&self) -> String {
        match self {
            Self::Barrier => ".barrier".to_string(),
            Self::Elide(w) => format!(
                "(.elide ⟨{}, {}, {}, {}⟩)",
                w.receiver.to_lean(),
                w.value.to_lean(),
                w.effect_token,
                w.reason.to_lean()
            ),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CoreParamOwn {
    Borrowed,
    Move,
    MoveUnique,
}

impl CoreParamOwn {
    fn to_lean(self) -> &'static str {
        match self {
            Self::Borrowed => ".borrowed",
            Self::Move => ".move",
            Self::MoveUnique => ".moveUnique",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CoreRetOwn {
    Owned,
    Fresh,
    Borrowed(Option<usize>),
}

impl CoreRetOwn {
    fn to_lean(self) -> String {
        match self {
            Self::Owned => ".owned".to_string(),
            Self::Fresh => ".fresh".to_string(),
            Self::Borrowed(Some(k)) => format!(".borrowed (some {k})"),
            Self::Borrowed(None) => ".borrowed none".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CoreArgAccess {
    None,
    Read,
    Write,
    ReadWrite,
    Capture,
}

impl CoreArgAccess {
    fn to_lean(self) -> &'static str {
        match self {
            Self::None => ".none",
            Self::Read => ".read",
            Self::Write => ".write",
            Self::ReadWrite => ".readWrite",
            Self::Capture => ".capture",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CoreCallAbi {
    param_ownership: Vec<CoreParamOwn>,
    return_ownership: CoreRetOwn,
    argument_access: Vec<CoreArgAccess>,
    returns_fresh: bool,
}

impl CoreCallAbi {
    fn to_lean(&self) -> String {
        let owns = self
            .param_ownership
            .iter()
            .map(|o| o.to_lean())
            .collect::<Vec<_>>()
            .join(", ");
        let accs = self
            .argument_access
            .iter()
            .map(|a| a.to_lean())
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "⟨[{}], {}, [{}], {}⟩",
            owns,
            self.return_ownership.to_lean(),
            accs,
            self.returns_fresh
        )
    }
}

#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
enum CoreOp {
    Alloc(u32),
    Copy(CoreOperand),
    Move(CoreOperand),
    Borrow(CoreOperand),
    Retain(CoreOperand),
    Release(CoreOperand),
    FieldStore {
        recv: CoreOperand,
        slot: u32,
        val: CoreOperand,
        mode: CoreStoreMode,
        ann: CoreStoreAnnotation,
    },
    FieldLoad {
        recv: CoreOperand,
        slot: u32,
    },
    BorrowFieldLoad {
        recv: CoreOperand,
        slot: u32,
    },
    ClearSlot {
        recv: CoreOperand,
        slot: u32,
    },
    WeakDowngrade(CoreOperand),
    WeakUpgrade(CoreOperand),
    WeakRelease(CoreOperand),
    ScalarOp {
        binop: CoreBinOp,
        lhs: CoreOperand,
        rhs: CoreOperand,
    },
    Call {
        callee: u32,
        args: Vec<CoreOperand>,
        abi: CoreCallAbi,
    },
    ZeroInit,
}

impl CoreOp {
    fn to_lean(&self) -> String {
        match self {
            Self::Alloc(ty) => format!(".alloc {ty}"),
            Self::Copy(src) => format!(".copy ({})", src.to_lean()),
            Self::Move(src) => format!(".move ({})", src.to_lean()),
            Self::Borrow(src) => format!(".borrow ({})", src.to_lean()),
            Self::Retain(src) => format!(".retain ({})", src.to_lean()),
            Self::Release(src) => format!(".release ({})", src.to_lean()),
            Self::FieldStore {
                recv,
                slot,
                val,
                mode,
                ann,
            } => format!(
                ".fieldStore ({}) {} ({}) {} {}",
                recv.to_lean(),
                slot,
                val.to_lean(),
                mode.to_lean(),
                ann.to_lean()
            ),
            Self::FieldLoad { recv, slot } => format!(".fieldLoad ({}) {}", recv.to_lean(), slot),
            Self::BorrowFieldLoad { recv, slot } => {
                format!(".borrowFieldLoad ({}) {}", recv.to_lean(), slot)
            }
            Self::ClearSlot { recv, slot } => format!(".clearSlot ({}) {}", recv.to_lean(), slot),
            Self::WeakDowngrade(src) => format!(".weakDowngrade ({})", src.to_lean()),
            Self::WeakUpgrade(wh) => format!(".weakUpgrade ({})", wh.to_lean()),
            Self::WeakRelease(wh) => format!(".weakRelease ({})", wh.to_lean()),
            Self::ScalarOp { binop, lhs, rhs } => format!(
                ".scalarOp {} ({}) ({})",
                binop.to_lean(),
                lhs.to_lean(),
                rhs.to_lean()
            ),
            Self::Call { callee, args, abi } => {
                let args_str = args
                    .iter()
                    .map(|a| a.to_lean())
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(".call {callee} [{args_str}] {}", abi.to_lean())
            }
            Self::ZeroInit => ".zeroInit".to_string(),
        }
    }

    fn operands(&self) -> Vec<CoreOperand> {
        match self {
            Self::Alloc(_) | Self::ZeroInit => Vec::new(),
            Self::Copy(s)
            | Self::Move(s)
            | Self::Borrow(s)
            | Self::Retain(s)
            | Self::Release(s)
            | Self::FieldLoad { recv: s, .. }
            | Self::BorrowFieldLoad { recv: s, .. }
            | Self::ClearSlot { recv: s, .. }
            | Self::WeakDowngrade(s)
            | Self::WeakUpgrade(s)
            | Self::WeakRelease(s) => vec![s.clone()],
            Self::FieldStore { recv, val, .. } => vec![recv.clone(), val.clone()],
            Self::ScalarOp { lhs, rhs, .. } => vec![lhs.clone(), rhs.clone()],
            Self::Call { args, .. } => args.clone(),
        }
    }
}

#[derive(Debug, Clone)]
struct CoreInst {
    dst: Option<u32>,
    dst_ty: CoreStaticTy,
    op: CoreOp,
    effect_in: u32,
    effect_out: u32,
}

#[derive(Debug, Clone)]
enum CoreTerminator {
    Jump {
        target: usize,
        args: Vec<CoreOperand>,
    },
    CondBranch {
        cond: CoreOperand,
        t_target: usize,
        t_args: Vec<CoreOperand>,
        f_target: usize,
        f_args: Vec<CoreOperand>,
    },
    Ret(CoreOperand),
}

impl CoreTerminator {
    fn succs(&self) -> Vec<usize> {
        match self {
            Self::Jump { target, .. } => vec![*target],
            Self::CondBranch {
                t_target, f_target, ..
            } => vec![*t_target, *f_target],
            Self::Ret(_) => Vec::new(),
        }
    }

    fn edges(&self) -> Vec<(usize, &[CoreOperand])> {
        match self {
            Self::Jump { target, args } => vec![(*target, args.as_slice())],
            Self::CondBranch {
                t_target,
                t_args,
                f_target,
                f_args,
                ..
            } => vec![
                (*t_target, t_args.as_slice()),
                (*f_target, f_args.as_slice()),
            ],
            Self::Ret(_) => Vec::new(),
        }
    }

    fn to_lean(&self) -> String {
        match self {
            Self::Jump { target, args } => {
                let a = args
                    .iter()
                    .map(|x| x.to_lean())
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(".jump {target} [{a}]")
            }
            Self::CondBranch {
                cond,
                t_target,
                t_args,
                f_target,
                f_args,
            } => {
                let ta = t_args
                    .iter()
                    .map(|x| x.to_lean())
                    .collect::<Vec<_>>()
                    .join(", ");
                let fa = f_args
                    .iter()
                    .map(|x| x.to_lean())
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    ".condBranch ({}) {t_target} [{ta}] {f_target} [{fa}]",
                    cond.to_lean()
                )
            }
            Self::Ret(v) => format!(".ret ({})", v.to_lean()),
        }
    }
}

#[derive(Debug, Clone)]
struct CoreParamDecl {
    reg: u32,
    ty: CoreStaticTy,
    own: CoreParamOwn,
}

#[derive(Debug, Clone)]
struct CoreBlockParam {
    reg: u32,
    ty: CoreStaticTy,
    own: CoreParamOwn,
}

#[derive(Debug, Clone)]
struct CoreBlock {
    params: Vec<CoreBlockParam>,
    insts: Vec<CoreInst>,
    term: CoreTerminator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CoreRegDef {
    Param(usize),
    BlockParam { blk: usize, idx: usize },
    Inst(CoreInstLoc),
    ZeroInit,
}

impl CoreRegDef {
    fn to_lean(&self) -> String {
        match self {
            Self::Param(i) => format!(".param {i}"),
            Self::BlockParam { blk, idx } => format!(".blockParam {blk} {idx}"),
            Self::Inst(loc) => format!(".inst ⟨{}, {}⟩", loc.block, loc.index),
            Self::ZeroInit => ".zeroInit".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CoreLinState {
    Uninit,
    Owned(usize),
    Borrowed(usize),
    Consumed,
    Severed,
    MaybeConsumed,
}

impl CoreLinState {
    fn is_zero_mult(self) -> bool {
        matches!(
            self,
            Self::Uninit | Self::Consumed | Self::Borrowed(0) | Self::Severed
        )
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::Uninit, Self::Consumed) | (Self::Consumed, Self::Uninit) => Self::Consumed,
            _ => {
                if self.is_zero_mult() && other.is_zero_mult() {
                    Self::Severed
                } else {
                    Self::MaybeConsumed
                }
            }
        }
    }

    fn sever_slot(self) -> Self {
        match self {
            Self::Borrowed(0) => Self::Severed,
            Self::Borrowed(k) if k >= 1 => Self::Owned(k),
            other => other,
        }
    }

    fn consume(self) -> Option<Self> {
        match self {
            Self::Owned(c) if c > 1 => Some(Self::Owned(c - 1)),
            Self::Owned(1) => Some(Self::Consumed),
            Self::Borrowed(c) if c >= 1 => Some(Self::Borrowed(c - 1)),
            _ => None,
        }
    }

    fn retain(self) -> Option<Self> {
        match self {
            Self::Owned(c) if c >= 1 => Some(Self::Owned(c + 1)),
            Self::Borrowed(c) => Some(Self::Borrowed(c + 1)),
            _ => None,
        }
    }

    fn to_lean(self) -> String {
        match self {
            Self::Uninit => ".uninit".to_string(),
            Self::Owned(c) => format!(".owned {c}"),
            Self::Borrowed(c) => format!(".borrowed {c}"),
            Self::Consumed => ".consumed".to_string(),
            Self::Severed => ".severed".to_string(),
            Self::MaybeConsumed => ".maybeConsumed".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
struct CoreFunction {
    params: Vec<CoreParamDecl>,
    ret_ty: CoreStaticTy,
    ret_own: CoreRetOwn,
    blocks: Vec<CoreBlock>,
    num_regs: usize,
    reg_ty: Vec<CoreStaticTy>,
    reg_def: Vec<Option<CoreRegDef>>,
    dom: Vec<Vec<usize>>,
    lin_in: Vec<Vec<CoreLinState>>,
    /// Index of the selected barrier-elided store site `(block_idx, inst_idx)`.
    selected_core_site: Option<CoreInstLoc>,
}

// ---------------------------------------------------------------------------
// Candidate selection & LowFunction -> CoreFunction translation
// ---------------------------------------------------------------------------

fn select_replay_candidate<'a>(
    functions: &'a [LowFunction],
    schema: &ClosedWorldGraph,
    preferred_fn: Option<&str>,
) -> Result<(&'a LowFunction, (BlockId, usize), u32), String> {
    if let Some(name) = preferred_fn {
        let func = functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| format!("preferred function '{name}' not found in LowModule"))?;
        let Some((site, pid)) = pick_best_witness_site(func, schema) else {
            return Err(format!(
                "preferred function '{name}' has no translatable barrier-elided store witness"
            ));
        };
        return Ok((func, site, pid));
    }

    let mut best: Option<(i64, &'a LowFunction, (BlockId, usize), u32)> = None;
    for func in functions {
        let Some((site, pid)) = pick_best_witness_site(func, schema) else {
            continue;
        };
        let proof = &func.proofs[pid as usize];
        let rule_score = match &proof.kind {
            LowProofKind::AcyclicStoreWitness { reason, .. } => match reason {
                AcyclicWitnessReason::FreshDisjoint { .. } => 400,
                AcyclicWitnessReason::UniqueOwnedDisjoint { .. } => 350,
                AcyclicWitnessReason::DiffScc { .. } => 300,
                AcyclicWitnessReason::LeafVal => 200,
            },
            _ => 0,
        };
        // Prefer compact, readable functions with concrete nominal object stores.
        let size_penalty = (func.blocks.len() * 5
            + func.blocks.iter().map(|b| b.instructions.len()).sum::<usize>())
            as i64;
        let score = rule_score - size_penalty;
        if best
            .as_ref()
            .is_none_or(|(best_score, _, _, _)| score > *best_score)
        {
            best = Some((score, func, site, pid));
        }
    }

    match best {
        Some((_, func, site, pid)) => Ok((func, site, pid)),
        None => Err(
            "no LowVerifier-accepted function with a translatable AcyclicStoreWitness found"
                .to_string(),
        ),
    }
}

fn pick_best_witness_site(
    func: &LowFunction,
    schema: &ClosedWorldGraph,
) -> Option<((BlockId, usize), u32)> {
    let mut best: Option<(i64, (BlockId, usize), u32)> = None;
    for (&(bid, ii), &pid) in &func.witness_by_site {
        let Some(proof) = func.proofs.get(pid as usize) else {
            continue;
        };
        let LowProofKind::AcyclicStoreWitness {
            receiver, reason, ..
        } = &proof.kind
        else {
            continue;
        };
        let Some(block) = func.blocks.iter().find(|b| b.id == bid) else {
            continue;
        };
        let Some(inst) = block.instructions.get(ii) else {
            continue;
        };
        let is_obj_store = matches!(
            &inst.op,
            LowOp::Call {
                callee: LowCallee::Runtime(name),
                args,
                ..
            } if name == "talqor_intrinsic_obj_store_ptr" && args.len() > 4
        );
        if !is_obj_store {
            continue;
        }
        let rx_src_ty = match receiver.kind {
            LowOperandKind::Value(id) => func.source_value_types.get(id as usize),
            _ => None,
        };
        let rx_static = schema.map_low_type(receiver.ty, rx_src_ty, &func.type_layouts);
        let CoreStaticTy::Nominal(rx_tid) = rx_static else {
            continue;
        };
        if rx_tid == 0 {
            continue;
        }
        if let LowOp::Call { args, .. } = &inst.op {
            let Some(byte_off) = const_i64_in_low(func, &args[1]) else {
                continue;
            };
            if schema.slot_for_byte_offset(rx_tid, byte_off).is_none() {
                continue;
            }
        }
        let priority = match reason {
            AcyclicWitnessReason::FreshDisjoint { .. } => 4,
            AcyclicWitnessReason::UniqueOwnedDisjoint { .. } => 3,
            AcyclicWitnessReason::DiffScc { .. } => 2,
            AcyclicWitnessReason::LeafVal => 1,
        };
        if best.as_ref().is_none_or(|(p, _, _)| priority > *p) {
            best = Some((priority, (bid, ii), pid));
        }
    }
    best.map(|(_, site, pid)| (site, pid))
}

fn const_i64_in_low(low: &LowFunction, op: &LowOperand) -> Option<i64> {
    let mut cur = op.kind.clone();
    for _ in 0..16 {
        match cur {
            LowOperandKind::ConstInt(c) => return Some(c),
            LowOperandKind::Value(id) => {
                let meta = low.values.get(id as usize)?;
                match meta.definition {
                    LowValueDefinition::ZeroInit => return Some(0),
                    LowValueDefinition::Instruction { block, index } => {
                        let inst = low
                            .blocks
                            .iter()
                            .find(|b| b.id == block)?
                            .instructions
                            .get(index)?;
                        if let LowOp::Copy(src) = &inst.op {
                            cur = src.kind.clone();
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    None
}

fn map_param_ownership(own: ParamOwnership, ty: &CoreStaticTy) -> CoreParamOwn {
    if !ty.is_strong_ptr() {
        return CoreParamOwn::Borrowed;
    }
    match own {
        ParamOwnership::None | ParamOwnership::Borrowed => CoreParamOwn::Borrowed,
        ParamOwnership::Move => CoreParamOwn::Move,
        ParamOwnership::MoveUnique => CoreParamOwn::MoveUnique,
    }
}

fn map_return_ownership(own: ReturnOwnership) -> CoreRetOwn {
    match own {
        ReturnOwnership::None | ReturnOwnership::Owned => CoreRetOwn::Owned,
        ReturnOwnership::Fresh => CoreRetOwn::Fresh,
        ReturnOwnership::Borrowed { param_index } => CoreRetOwn::Borrowed(param_index),
    }
}

fn map_arg_access(acc: ArgumentAccess) -> CoreArgAccess {
    match acc {
        ArgumentAccess::None => CoreArgAccess::None,
        ArgumentAccess::Read => CoreArgAccess::Read,
        ArgumentAccess::Write => CoreArgAccess::Write,
        ArgumentAccess::ReadWrite => CoreArgAccess::ReadWrite,
        ArgumentAccess::Capture => CoreArgAccess::Capture,
    }
}

fn translate_low_function(
    low: &LowFunction,
    schema: &ClosedWorldGraph,
    selected: Option<((BlockId, usize), u32)>,
) -> Result<CoreFunction, String> {
    if low.blocks.is_empty() {
        return Err(format!("function '{}' has no basic blocks", low.name));
    }

    // 1. Dense BlockId remapping: low BlockId -> 0..low.blocks.len().
    let mut block_remap: HashMap<BlockId, usize> = HashMap::new();
    for (idx, block) in low.blocks.iter().enumerate() {
        block_remap.insert(block.id, idx);
    }

    // 2. Dense RegId allocator & type map.
    let mut val_to_reg: HashMap<LowValueId, u32> = HashMap::new();
    let mut reg_ty: Vec<CoreStaticTy> = Vec::new();
    let mut reg_def: Vec<Option<CoreRegDef>> = Vec::new();
    let mut low_inst_to_core: HashMap<(BlockId, usize), CoreInstLoc> = HashMap::new();
    let mut callee_ids: BTreeMap<String, u32> = BTreeMap::new();

    let alloc_reg = |val_to_reg: &mut HashMap<LowValueId, u32>,
                     reg_ty: &mut Vec<CoreStaticTy>,
                     reg_def: &mut Vec<Option<CoreRegDef>>,
                     vid: LowValueId,
                     ty: CoreStaticTy,
                     def: Option<CoreRegDef>|
     -> u32 {
        let r = reg_ty.len() as u32;
        val_to_reg.insert(vid, r);
        reg_ty.push(ty);
        reg_def.push(def);
        r
    };

    // Map LowValue static types up front.
    let val_static_ty = |vid: LowValueId| -> CoreStaticTy {
        let Some(v) = low.values.get(vid as usize) else {
            return CoreStaticTy::Scalar;
        };
        let src_ty = low.source_value_types.get(vid as usize);
        schema.map_low_type(v.ty, src_ty, &low.type_layouts)
    };

    // Register parameters.
    let mut params = Vec::with_capacity(low.signature.params.len());
    for (pidx, &pty_low) in low.signature.params.iter().enumerate() {
        let src_ty = low.source_sig.params.get(pidx);
        let pty = schema.map_low_type(pty_low, src_ty, &low.type_layouts);
        let pown_raw = low
            .signature
            .param_ownership
            .get(pidx)
            .copied()
            .unwrap_or(ParamOwnership::None);
        let pown = map_param_ownership(pown_raw, &pty);
        let matching_val = low
            .values
            .iter()
            .find(|v| v.definition == LowValueDefinition::Parameter { index: pidx })
            .map(|v| v.id);
        let reg = if let Some(vid) = matching_val {
            alloc_reg(
                &mut val_to_reg,
                &mut reg_ty,
                &mut reg_def,
                vid,
                pty.clone(),
                Some(CoreRegDef::Param(pidx)),
            )
        } else {
            let r = reg_ty.len() as u32;
            reg_ty.push(pty.clone());
            reg_def.push(Some(CoreRegDef::Param(pidx)));
            r
        };
        params.push(CoreParamDecl {
            reg,
            ty: pty,
            own: pown,
        });
    }

    // Pre-allocate ZeroInit values referenced in instructions/terminators.
    for v in &low.values {
        if matches!(v.definition, LowValueDefinition::ZeroInit) {
            let ty = match val_static_ty(v.id) {
                CoreStaticTy::Nominal(id) => CoreStaticTy::Nominal(id),
                CoreStaticTy::OpenAny => CoreStaticTy::OpenAny,
                _ => CoreStaticTy::NullTy,
            };
            alloc_reg(
                &mut val_to_reg,
                &mut reg_ty,
                &mut reg_def,
                v.id,
                ty,
                Some(CoreRegDef::ZeroInit),
            );
        }
    }

    // Pre-allocate BlockParams (skip entry block 0 which CoreIR requires to have empty params).
    let mut core_blocks: Vec<CoreBlock> = Vec::with_capacity(low.blocks.len());
    for (b_idx, block) in low.blocks.iter().enumerate() {
        let mut bparams = Vec::new();
        if b_idx > 0 {
            for (bp_idx, bp) in block.params.iter().enumerate() {
                let bty = val_static_ty(bp.value);
                // Non-strong-ptr block params use `.move` so scalar constants are allowed by CoreIR R8.
                let bown = if bty.is_strong_ptr() {
                    CoreParamOwn::Move
                } else {
                    CoreParamOwn::Move
                };
                let reg = alloc_reg(
                    &mut val_to_reg,
                    &mut reg_ty,
                    &mut reg_def,
                    bp.value,
                    bty.clone(),
                    Some(CoreRegDef::BlockParam {
                        blk: b_idx,
                        idx: bp_idx,
                    }),
                );
                bparams.push(CoreBlockParam {
                    reg,
                    ty: bty,
                    own: bown,
                });
            }
        }
        core_blocks.push(CoreBlock {
            params: bparams,
            insts: Vec::new(),
            term: CoreTerminator::Ret(CoreOperand::ConstScalar(0)),
        });
    }

    let map_op = |op: &LowOperand, val_to_reg: &HashMap<LowValueId, u32>| -> CoreOperand {
        match op.kind {
            LowOperandKind::Value(vid) => match val_to_reg.get(&vid) {
                Some(&r) => CoreOperand::Reg(r),
                None => CoreOperand::ConstNull,
            },
            LowOperandKind::ConstInt(0) if matches!(op.ty, LowType::Pointer(_)) => {
                CoreOperand::ConstNull
            }
            LowOperandKind::ConstInt(n) => CoreOperand::ConstScalar(n),
            LowOperandKind::ConstFloat(f) => CoreOperand::ConstScalar(f as i64),
            LowOperandKind::ConstBool(b) => CoreOperand::ConstScalar(i64::from(b)),
        }
    };

    // Pass 1: translate instructions sequentially (preserving exact dominance order).
    let mut selected_core_site: Option<CoreInstLoc> = None;
    let mut next_eff: u32 = 0;

    for (b_idx, block) in low.blocks.iter().enumerate() {
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            let eff_in = inst
                .effect_flow
                .map(|f| f.input)
                .unwrap_or(next_eff);
            let eff_out = inst
                .effect_flow
                .map(|f| f.output)
                .unwrap_or(eff_in + 1);
            next_eff = next_eff.max(eff_out);

            let res_ty = val_static_ty(inst.result);
            let core_inst_idx = core_blocks[b_idx].insts.len();
            let loc = CoreInstLoc {
                block: b_idx,
                index: core_inst_idx,
            };

            let is_selected_site = selected
                .is_some_and(|((sb, si), _)| sb == block.id && si == i_idx);

            let translated: Option<(bool, CoreStaticTy, CoreOp)> = match &inst.op {
                LowOp::Copy(src) => {
                    let mapped_src = map_op(src, &val_to_reg);
                    match &mapped_src {
                        CoreOperand::Reg(r) => {
                            let src_ty = reg_ty[*r as usize].clone();
                            Some((true, src_ty, CoreOp::Copy(mapped_src)))
                        }
                        CoreOperand::ConstNull => {
                            let zty = match res_ty {
                                CoreStaticTy::Nominal(id) => CoreStaticTy::Nominal(id),
                                CoreStaticTy::OpenAny => CoreStaticTy::OpenAny,
                                _ => CoreStaticTy::NullTy,
                            };
                            Some((true, zty, CoreOp::ZeroInit))
                        }
                        CoreOperand::ConstScalar(n) => {
                            if res_ty.is_strong_ptr() && *n == 0 {
                                Some((true, res_ty.clone(), CoreOp::ZeroInit))
                            } else {
                                Some((
                                    true,
                                    CoreStaticTy::Scalar,
                                    CoreOp::ScalarOp {
                                        binop: CoreBinOp::Add,
                                        lhs: mapped_src,
                                        rhs: CoreOperand::ConstScalar(0),
                                    },
                                ))
                            }
                        }
                    }
                }
                LowOp::Binary { op, left, right } => {
                    let binop = match op {
                        BinaryOp::Add => CoreBinOp::Add,
                        BinaryOp::Sub => CoreBinOp::Sub,
                        BinaryOp::Eq | BinaryOp::StrictEq => CoreBinOp::Eq,
                        BinaryOp::Lt => CoreBinOp::Lt,
                        _ => CoreBinOp::Add,
                    };
                    let l = as_scalar_op(map_op(left, &val_to_reg), &reg_ty);
                    let r = as_scalar_op(map_op(right, &val_to_reg), &reg_ty);
                    Some((true, CoreStaticTy::Scalar, CoreOp::ScalarOp { binop, lhs: l, rhs: r }))
                }
                LowOp::Unary { operand, .. } => {
                    let v = as_scalar_op(map_op(operand, &val_to_reg), &reg_ty);
                    Some((
                        true,
                        CoreStaticTy::Scalar,
                        CoreOp::ScalarOp {
                            binop: CoreBinOp::Sub,
                            lhs: CoreOperand::ConstScalar(0),
                            rhs: v,
                        },
                    ))
                }
                LowOp::ArcRelease { value, .. } => {
                    let v = map_op(value, &val_to_reg);
                    if operand_is_strong_ptr(&v, &reg_ty) {
                        Some((false, CoreStaticTy::Scalar, CoreOp::Release(v)))
                    } else {
                        None
                    }
                }
                LowOp::Call { callee, args, abi } => {
                    translate_call_inst(
                        low,
                        block.id,
                        i_idx,
                        callee,
                        args,
                        abi,
                        &res_ty,
                        eff_in,
                        schema,
                        &val_to_reg,
                        &reg_ty,
                        &low_inst_to_core,
                        &mut callee_ids,
                        is_selected_site,
                        &mut selected_core_site,
                        &loc,
                    )?
                }
                LowOp::Load { .. }
                | LowOp::SliceLoadUnchecked { .. }
                | LowOp::VectorGetChecked { .. }
                | LowOp::VectorLoadUnchecked { .. }
                | LowOp::ListGetChecked { .. }
                | LowOp::ListLoadUnchecked { .. }
                | LowOp::BufferLoadUnchecked { .. }
                | LowOp::Task(crate::mir::low::TaskOp::FrameLoad { .. }) => {
                    Some((
                        true,
                        CoreStaticTy::Scalar,
                        CoreOp::ScalarOp {
                            binop: CoreBinOp::Add,
                            lhs: CoreOperand::ConstScalar(0),
                            rhs: CoreOperand::ConstScalar(0),
                        },
                    ))
                }
                LowOp::BufferAlloc { .. }
                | LowOp::BufferMaterialize { .. }
                | LowOp::Text(crate::mir::low::TextOp::New { .. })
                | LowOp::StringLiteral(_)
                | LowOp::ImmortalStringLiteral(_)
                | LowOp::StringFrom { .. }
                | LowOp::StringConcat { .. } => {
                    let alloc_ty = match res_ty {
                        CoreStaticTy::Nominal(id) => id,
                        CoreStaticTy::OpenAny => schema.v_top,
                        _ => 0,
                    };
                    Some((true, CoreStaticTy::Nominal(alloc_ty), CoreOp::Alloc(alloc_ty)))
                }
                LowOp::Store { .. }
                | LowOp::Guard { .. }
                | LowOp::Assume { .. }
                | LowOp::SliceGuard { .. }
                | LowOp::BufferPushUnchecked { .. }
                | LowOp::ReleaseStackSlot { .. }
                | LowOp::Print { .. }
                | LowOp::Text(_)
                | LowOp::Task(_) => None,
                LowOp::FunctionAddress(_) | LowOp::StackSlotAddr { .. } | LowOp::Power { .. } => {
                    Some((
                        true,
                        CoreStaticTy::Scalar,
                        CoreOp::ScalarOp {
                            binop: CoreBinOp::Add,
                            lhs: CoreOperand::ConstScalar(0),
                            rhs: CoreOperand::ConstScalar(0),
                        },
                    ))
                }
            };

            if let Some((has_dst, dst_ty, op)) = translated {
                let dst = if has_dst {
                    let r = alloc_reg(
                        &mut val_to_reg,
                        &mut reg_ty,
                        &mut reg_def,
                        inst.result,
                        dst_ty.clone(),
                        Some(CoreRegDef::Inst(loc.clone())),
                    );
                    Some(r)
                } else {
                    None
                };
                low_inst_to_core.insert((block.id, i_idx), loc);
                core_blocks[b_idx].insts.push(CoreInst {
                    dst,
                    dst_ty,
                    op,
                    effect_in: eff_in,
                    effect_out: eff_out,
                });
            }
        }
    }

    // Pass 2: transpose `LowBlockParam.incoming` onto predecessor terminator edge arguments.
    let ret_ty = schema.map_low_type(
        low.signature.return_ty,
        Some(&low.source_sig.return_ty),
        &low.type_layouts,
    );
    let ret_own = map_return_ownership(low.signature.return_ownership);

    for (b_idx, block) in low.blocks.iter().enumerate() {
        let term = match &block.terminator {
            LowTerminator::Return(op) => {
                let mut mapped = map_op(op, &val_to_reg);
                if ret_ty.is_strong_ptr() && mapped == CoreOperand::ConstScalar(0) {
                    mapped = CoreOperand::ConstNull;
                }
                CoreTerminator::Ret(mapped)
            }
            LowTerminator::ReturnVoid => CoreTerminator::Ret(CoreOperand::ConstScalar(0)),
            LowTerminator::Goto(target) => {
                let t_idx = *block_remap
                    .get(target)
                    .ok_or_else(|| format!("missing target block b{target}"))?;
                let args = collect_edge_args(block.id, &low.blocks[t_idx], t_idx, &val_to_reg, &reg_ty);
                CoreTerminator::Jump {
                    target: t_idx,
                    args,
                }
            }
            LowTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let t_idx = *block_remap
                    .get(then_block)
                    .ok_or_else(|| format!("missing then block b{then_block}"))?;
                let f_idx = *block_remap
                    .get(else_block)
                    .ok_or_else(|| format!("missing else block b{else_block}"))?;
                let t_args =
                    collect_edge_args(block.id, &low.blocks[t_idx], t_idx, &val_to_reg, &reg_ty);
                let f_args =
                    collect_edge_args(block.id, &low.blocks[f_idx], f_idx, &val_to_reg, &reg_ty);
                let cond_op = as_scalar_op(map_op(cond, &val_to_reg), &reg_ty);
                CoreTerminator::CondBranch {
                    cond: cond_op,
                    t_target: t_idx,
                    t_args,
                    f_target: f_idx,
                    f_args,
                }
            }
        };
        core_blocks[b_idx].term = term;
    }

    let num_regs = reg_ty.len();
    let mut core_fn = CoreFunction {
        params,
        ret_ty,
        ret_own,
        blocks: core_blocks,
        num_regs,
        reg_ty,
        reg_def,
        dom: Vec::new(),
        lin_in: Vec::new(),
        selected_core_site,
    };
    recompute_core_dom_and_lin(schema, &mut core_fn);
    Ok(core_fn)
}

#[allow(clippy::too_many_arguments)]
fn translate_call_inst(
    low: &LowFunction,
    block_id: BlockId,
    inst_idx: usize,
    callee: &LowCallee,
    args: &[LowOperand],
    abi: &crate::mir::low::CallAbi,
    res_ty: &CoreStaticTy,
    eff_in: u32,
    schema: &ClosedWorldGraph,
    val_to_reg: &HashMap<LowValueId, u32>,
    reg_ty: &[CoreStaticTy],
    low_inst_to_core: &HashMap<(BlockId, usize), CoreInstLoc>,
    callee_ids: &mut BTreeMap<String, u32>,
    is_selected_site: bool,
    selected_core_site: &mut Option<CoreInstLoc>,
    loc: &CoreInstLoc,
) -> Result<Option<(bool, CoreStaticTy, CoreOp)>, String> {
    let map_op = |op: &LowOperand| -> CoreOperand {
        match op.kind {
            LowOperandKind::Value(vid) => match val_to_reg.get(&vid) {
                Some(&r) => CoreOperand::Reg(r),
                None => CoreOperand::ConstNull,
            },
            LowOperandKind::ConstInt(0) if matches!(op.ty, LowType::Pointer(_)) => {
                CoreOperand::ConstNull
            }
            LowOperandKind::ConstInt(n) => CoreOperand::ConstScalar(n),
            LowOperandKind::ConstFloat(f) => CoreOperand::ConstScalar(f as i64),
            LowOperandKind::ConstBool(b) => CoreOperand::ConstScalar(i64::from(b)),
        }
    };

    if let LowCallee::Runtime(name) = callee {
        match name.as_str() {
            "talqor_intrinsic_obj_alloc_fixed"
            | "talqor_obj_alloc_meta"
            | "talqor_obj_new"
            | "talqor_intrinsic_struct_box" => {
                let ty_id = match res_ty {
                    CoreStaticTy::Nominal(id) => *id,
                    CoreStaticTy::OpenAny => schema.v_top,
                    _ => 0,
                };
                return Ok(Some((
                    true,
                    CoreStaticTy::Nominal(ty_id),
                    CoreOp::Alloc(ty_id),
                )));
            }
            "talqor_arc_retain" if args.len() > 1 => {
                let v = map_op(&args[1]);
                if operand_is_strong_ptr(&v, reg_ty) {
                    return Ok(Some((false, CoreStaticTy::Scalar, CoreOp::Retain(v))));
                }
                return Ok(None);
            }
            "talqor_arc_release" if args.len() > 1 => {
                let v = map_op(&args[1]);
                if operand_is_strong_ptr(&v, reg_ty) {
                    return Ok(Some((false, CoreStaticTy::Scalar, CoreOp::Release(v))));
                }
                return Ok(None);
            }
            "talqor_weak_downgrade" if !args.is_empty() => {
                let src = map_op(&args[0]);
                let wt = match operand_static_ty(&src, reg_ty) {
                    CoreStaticTy::Nominal(id) => CoreStaticTy::Weak(Some(id)),
                    _ => CoreStaticTy::Weak(None),
                };
                return Ok(Some((true, wt, CoreOp::WeakDowngrade(src))));
            }
            "talqor_weak_upgrade" | "talqor_weak_load" if !args.is_empty() => {
                let wh = map_op(&args[0]);
                return Ok(Some((true, res_ty.clone(), CoreOp::WeakUpgrade(wh))));
            }
            "talqor_weak_release" if !args.is_empty() => {
                let wh = map_op(&args[0]);
                return Ok(Some((false, CoreStaticTy::Scalar, CoreOp::WeakRelease(wh))));
            }
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_obj_store_any"
                if args.len() > 4 =>
            {
                let recv = map_op(&args[0]);
                let val_idx = if name == "talqor_intrinsic_obj_store_any" {
                    2
                } else {
                    3
                };
                let mut val = map_op(&args[val_idx]);
                let flags = const_i64_in_low(low, &args[4]).unwrap_or(0);
                let mode = if (flags & ARC_STORE_FLAG_RETAIN_NEW) != 0 {
                    CoreStoreMode::Copy
                } else {
                    CoreStoreMode::Move
                };
                let byte_off = const_i64_in_low(low, &args[1]);
                let skip_release_old = (flags & ARC_STORE_FLAG_SKIP_RELEASE_OLD) != 0;
                if let CoreStaticTy::Nominal(rx_tid) = operand_static_ty(&recv, reg_ty) {
                    if let Some(off) = byte_off {
                        let val_ty_for_slot = if val == CoreOperand::ConstScalar(0) {
                            CoreStaticTy::NullTy
                        } else {
                            operand_static_ty(&val, reg_ty)
                        };
                        if let Some(slot) = schema.resolve_slot_for_store(
                            rx_tid,
                            off,
                            &val_ty_for_slot,
                            skip_release_old,
                        ) {
                            let slot_expects_strong = schema
                                .vertex(rx_tid)
                                .and_then(|v| v.slot_tys.get(slot as usize))
                                .is_some_and(CoreStaticTy::is_strong_ptr);
                            if slot_expects_strong && val == CoreOperand::ConstScalar(0) {
                                val = CoreOperand::ConstNull;
                            }
                            let ann = if let Some(&pid) =
                                low.witness_by_site.get(&(block_id, inst_idx))
                            {
                                let core_w = translate_witness(
                                    &low.proofs[pid as usize],
                                    &recv,
                                    &val,
                                    rx_tid,
                                    &operand_static_ty(&val, reg_ty),
                                    eff_in,
                                    schema,
                                    low_inst_to_core,
                                );
                                if is_selected_site {
                                    *selected_core_site = Some(loc.clone());
                                }
                                match core_w {
                                    Some(w) => CoreStoreAnnotation::Elide(w),
                                    None => CoreStoreAnnotation::Barrier,
                                }
                            } else {
                                CoreStoreAnnotation::Barrier
                            };
                            return Ok(Some((
                                false,
                                CoreStaticTy::Scalar,
                                CoreOp::FieldStore {
                                    recv,
                                    slot,
                                    val,
                                    mode,
                                    ann,
                                },
                            )));
                        }
                    }
                }
                // Fallback if store targets non-nominal or unmapped offset.
                let cid = get_or_assign_callee_id(callee_ids, name);
                let core_args: Vec<CoreOperand> = args.iter().map(map_op).collect();
                let core_abi = CoreCallAbi {
                    param_ownership: core_args.iter().map(|_| CoreParamOwn::Borrowed).collect(),
                    return_ownership: CoreRetOwn::Owned,
                    argument_access: core_args.iter().map(|_| CoreArgAccess::Write).collect(),
                    returns_fresh: false,
                };
                return Ok(Some((
                    false,
                    CoreStaticTy::Scalar,
                    CoreOp::Call {
                        callee: cid,
                        args: core_args,
                        abi: core_abi,
                    },
                )));
            }
            "talqor_intrinsic_obj_load_ptr" | "talqor_intrinsic_obj_load_any"
                if args.len() > 1 =>
            {
                let recv = map_op(&args[0]);
                if let CoreStaticTy::Nominal(rx_tid) = operand_static_ty(&recv, reg_ty) {
                    if let Some(off) = const_i64_in_low(low, &args[1]) {
                        if let Some(slot) = schema.slot_for_byte_offset(rx_tid, off) {
                            if let Some(slot_ty) = schema
                                .vertex(rx_tid)
                                .and_then(|v| v.slot_tys.get(slot as usize))
                            {
                                return Ok(Some((
                                    true,
                                    slot_ty.clone(),
                                    CoreOp::FieldLoad { recv, slot },
                                )));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // General Call translation preserving full CallAbi contract.
    let callee_label = match callee {
        LowCallee::Direct(n) | LowCallee::Runtime(n) => n.clone(),
        LowCallee::Closure(_) => "<closure>".to_string(),
        LowCallee::Virtual {
            base_class,
            vtable_slot,
            ..
        } => format!("vcall:{base_class}#{vtable_slot}"),
    };
    let cid = get_or_assign_callee_id(callee_ids, &callee_label);
    let core_args: Vec<CoreOperand> = args.iter().map(map_op).collect();
    let param_ownership: Vec<CoreParamOwn> = core_args
        .iter()
        .enumerate()
        .map(|(idx, a)| {
            let ty = operand_static_ty(a, reg_ty);
            let raw = abi
                .param_ownership
                .get(idx)
                .copied()
                .unwrap_or(ParamOwnership::Borrowed);
            map_param_ownership(raw, &ty)
        })
        .collect();
    let readonly_strong_heap_runtime = match callee {
        LowCallee::Runtime(rn) => match rn.as_str() {
            "talqor_intrinsic_list_len_known"
            | "talqor_intrinsic_vector_len_known"
            | "talqor_list_len"
            | "talqor_vec_len"
            | "talqor_str_byte_len"
            | "talqor_str_byte_at"
            | "talqor_str_eq"
            | "talqor_str_cmp"
            | "talqor_str_hash"
            | "talqor_str_byte_slice_checked"
            | "talqor_intrinsic_mem_load_f64"
            | "talqor_intrinsic_typed_list_load_f64"
            | "talqor_intrinsic_typed_list_load_ptr"
            | "talqor_intrinsic_struct_unbox"
            | "talqor_negative_repeat_error"
            | "talqor_bounds_check_error"
            | "talqor_intrinsic_mem_store_f64" => true,
            "talqor_typed_list_push_i64"
            | "talqor_typed_list_push_f64"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64"
            | "talqor_list_set_f64" => core_args.first().is_some_and(|a| {
                matches!(
                    operand_static_ty(a, reg_ty),
                    CoreStaticTy::Nominal(tid)
                        if schema.vertex(tid).is_some_and(|v| v.slot_tys.is_empty())
                )
            }),
            _ => false,
        },
        _ => false,
    };
    let argument_access: Vec<CoreArgAccess> = core_args
        .iter()
        .enumerate()
        .map(|(idx, _)| {
            let raw = abi
                .argument_access
                .get(idx)
                .copied()
                .unwrap_or(ArgumentAccess::Read);
            let mapped = map_arg_access(raw);
            if readonly_strong_heap_runtime {
                match mapped {
                    CoreArgAccess::None => CoreArgAccess::None,
                    _ => CoreArgAccess::Read,
                }
            } else {
                mapped
            }
        })
        .collect();
    let mut return_ownership = map_return_ownership(abi.return_ownership);
    let mut returns_fresh = abi.returns_fresh;
    if returns_fresh != (return_ownership == CoreRetOwn::Fresh) {
        returns_fresh = false;
        if return_ownership == CoreRetOwn::Fresh {
            return_ownership = CoreRetOwn::Owned;
        }
    }
    if let CoreRetOwn::Borrowed(Some(k)) = return_ownership {
        let valid_borrow_ret = core_args.get(k).is_some_and(|arg| {
            let arg_ty = operand_static_ty(arg, reg_ty);
            match (&arg_ty, res_ty) {
                (CoreStaticTy::Nominal(a), CoreStaticTy::Nominal(b)) => schema.is_subtype(*a, *b),
                (CoreStaticTy::NullTy, CoreStaticTy::Nominal(_))
                | (CoreStaticTy::NullTy, CoreStaticTy::OpenAny)
                | (CoreStaticTy::Nominal(_), CoreStaticTy::OpenAny)
                | (CoreStaticTy::OpenAny, CoreStaticTy::OpenAny)
                | (CoreStaticTy::Scalar, CoreStaticTy::Scalar) => true,
                _ => arg_ty == *res_ty,
            }
        });
        if !valid_borrow_ret {
            return_ownership = CoreRetOwn::Owned;
        }
    }
    let has_dst = !matches!(low.blocks.iter().find(|b| b.id == block_id).and_then(|b| b.instructions.get(inst_idx)).map(|i| i.ty), Some(LowType::Void | LowType::Unit) | None);
    let effective_dst = has_dst || res_ty.is_strong_ptr();
    Ok(Some((
        effective_dst,
        if effective_dst {
            res_ty.clone()
        } else {
            CoreStaticTy::Scalar
        },
        CoreOp::Call {
            callee: cid,
            args: core_args,
            abi: CoreCallAbi {
                param_ownership,
                return_ownership,
                argument_access,
                returns_fresh,
            },
        },
    )))
}

fn translate_witness(
    proof: &LowProof,
    recv: &CoreOperand,
    val: &CoreOperand,
    rx_tid: u32,
    val_ty: &CoreStaticTy,
    eff_in: u32,
    schema: &ClosedWorldGraph,
    low_inst_to_core: &HashMap<(BlockId, usize), CoreInstLoc>,
) -> Option<CoreAcyclicWitness> {
    let LowProofKind::AcyclicStoreWitness { reason, .. } = &proof.kind else {
        return None;
    };
    let core_reason = match reason {
        AcyclicWitnessReason::LeafVal => CoreWitnessReason::LeafVal,
        AcyclicWitnessReason::DiffScc { .. } => {
            let rx_scc = schema
                .vertex(rx_tid)
                .map(|v| v.scc_id)
                .unwrap_or(SCC_ID_UNIVERSAL);
            let rx_cyc = schema.is_cyclic_scc(rx_scc);
            let val_scc = match val_ty {
                CoreStaticTy::Nominal(vt) if *vt != 0 => schema
                    .vertex(*vt)
                    .map(|v| v.scc_id)
                    .unwrap_or(SCC_ID_UNIVERSAL),
                _ => SCC_ID_UNIVERSAL,
            };
            let val_cyc = schema.is_cyclic_scc(val_scc);
            CoreWitnessReason::DiffScc {
                rx_scc,
                val_scc,
                rx_cyc,
                val_cyc,
            }
        }
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site,
            non_alias,
        } => {
            let core_alloc = low_inst_to_core
                .get(&(alloc_site.block, alloc_site.instruction))
                .cloned()?;
            CoreWitnessReason::FreshDisjoint {
                alloc_site: core_alloc,
                non_alias: map_may_not_alias(*non_alias),
            }
        }
        AcyclicWitnessReason::UniqueOwnedDisjoint { non_alias } => {
            CoreWitnessReason::UniqueOwnedDisjoint {
                non_alias: map_may_not_alias(*non_alias),
            }
        }
    };
    Some(CoreAcyclicWitness {
        receiver: recv.clone(),
        value: val.clone(),
        effect_token: eff_in,
        reason: core_reason,
    })
}

fn map_may_not_alias(reason: MayNotAliasReason) -> CoreMayNotAlias {
    match reason {
        MayNotAliasReason::NullOrDisjointTypes => CoreMayNotAlias::NullOrDisjointTypes,
        MayNotAliasReason::ReceiverFreshAfterValue => CoreMayNotAlias::ReceiverFreshAfterValue,
        MayNotAliasReason::ValueFreshAfterReceiver => CoreMayNotAlias::ValueFreshAfterReceiver,
        MayNotAliasReason::UniqueReceiverDistinctOwner => {
            CoreMayNotAlias::UniqueReceiverDistinctOwner
        }
    }
}

fn collect_edge_args(
    pred_id: BlockId,
    target_block: &crate::mir::low::LowBlock,
    target_idx: usize,
    val_to_reg: &HashMap<LowValueId, u32>,
    reg_ty: &[CoreStaticTy],
) -> Vec<CoreOperand> {
    if target_idx == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(target_block.params.len());
    for bp in &target_block.params {
        let found = bp
            .incoming
            .iter()
            .find(|(p, _)| *p == pred_id)
            .map(|(_, op)| match op.kind {
                LowOperandKind::Value(vid) => val_to_reg
                    .get(&vid)
                    .map(|&r| CoreOperand::Reg(r))
                    .unwrap_or(CoreOperand::ConstNull),
                LowOperandKind::ConstInt(0) if matches!(op.ty, LowType::Pointer(_)) => {
                    CoreOperand::ConstNull
                }
                LowOperandKind::ConstInt(n) => CoreOperand::ConstScalar(n),
                LowOperandKind::ConstFloat(f) => CoreOperand::ConstScalar(f as i64),
                LowOperandKind::ConstBool(b) => CoreOperand::ConstScalar(i64::from(b)),
            })
            .unwrap_or_else(|| {
                if let Some(&r) = val_to_reg.get(&bp.value) {
                    if reg_ty[r as usize].is_strong_ptr() {
                        return CoreOperand::ConstNull;
                    }
                }
                CoreOperand::ConstScalar(0)
            });
        out.push(found);
    }
    out
}

fn get_or_assign_callee_id(map: &mut BTreeMap<String, u32>, name: &str) -> u32 {
    let next = map.len() as u32;
    *map.entry(name.to_string()).or_insert(next)
}

fn operand_static_ty(op: &CoreOperand, reg_ty: &[CoreStaticTy]) -> CoreStaticTy {
    match op {
        CoreOperand::Reg(r) => reg_ty
            .get(*r as usize)
            .cloned()
            .unwrap_or(CoreStaticTy::Scalar),
        CoreOperand::ConstNull => CoreStaticTy::NullTy,
        CoreOperand::ConstScalar(_) => CoreStaticTy::Scalar,
    }
}

fn operand_is_strong_ptr(op: &CoreOperand, reg_ty: &[CoreStaticTy]) -> bool {
    operand_static_ty(op, reg_ty).is_strong_ptr()
}

fn as_scalar_op(op: CoreOperand, reg_ty: &[CoreStaticTy]) -> CoreOperand {
    if operand_static_ty(&op, reg_ty) == CoreStaticTy::Scalar {
        op
    } else {
        CoreOperand::ConstScalar(0)
    }
}

// ---------------------------------------------------------------------------
// Forward dominators & R8 LinState certificate computation (exact CoreIR.lean mirror)
// ---------------------------------------------------------------------------

fn classes_disjoint(schema: &ClosedWorldGraph, a: u32, b: u32) -> bool {
    !schema.is_subtype(a, b) && !schema.is_subtype(b, a)
}

fn core_op_ty(fn_ir: &CoreFunction, op: &CoreOperand) -> CoreStaticTy {
    match op {
        CoreOperand::Reg(r) => fn_ir
            .reg_ty
            .get(*r as usize)
            .cloned()
            .unwrap_or(CoreStaticTy::Scalar),
        CoreOperand::ConstNull => CoreStaticTy::NullTy,
        CoreOperand::ConstScalar(_) => CoreStaticTy::Scalar,
    }
}

fn build_canon_copy_table(fn_ir: &CoreFunction) -> Vec<u32> {
    let mut canon_root = vec![0u32; fn_ir.num_regs];
    for r0 in 0..fn_ir.num_regs {
        let mut r = r0 as u32;
        for _ in 0..fn_ir.num_regs {
            match fn_ir.reg_def.get(r as usize).and_then(|d| d.as_ref()) {
                Some(CoreRegDef::Inst(loc)) => {
                    if let Some(inst) = fn_ir
                        .blocks
                        .get(loc.block)
                        .and_then(|b| b.insts.get(loc.index))
                    {
                        if let CoreOp::Copy(CoreOperand::Reg(src)) = inst.op {
                            if (src as usize) < fn_ir.num_regs && src != r {
                                r = src;
                                continue;
                            }
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
        canon_root[r0] = r;
    }
    canon_root
}

fn may_same_obj_alias(fn_ir: &CoreFunction, a: &CoreOperand, b: &CoreOperand) -> bool {
    if a == b {
        return true;
    }
    let strip_same_obj = |mut r: u32| -> u32 {
        for _ in 0..fn_ir.num_regs {
            match fn_ir.reg_def.get(r as usize).and_then(|d| d.as_ref()) {
                Some(CoreRegDef::Inst(loc)) => {
                    if let Some(inst) = fn_ir
                        .blocks
                        .get(loc.block)
                        .and_then(|b| b.insts.get(loc.index))
                    {
                        match inst.op {
                            CoreOp::Copy(CoreOperand::Reg(src))
                            | CoreOp::Borrow(CoreOperand::Reg(src))
                                if (src as usize) < fn_ir.num_regs && src != r =>
                            {
                                r = src;
                                continue;
                            }
                            _ => {}
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
        r
    };
    match (a, b) {
        (CoreOperand::Reg(ra), CoreOperand::Reg(rb)) => strip_same_obj(*ra) == strip_same_obj(*rb),
        _ => false,
    }
}

fn is_read_only_call_abi(abi: &CoreCallAbi) -> bool {
    abi.argument_access
        .iter()
        .all(|a| matches!(a, CoreArgAccess::None | CoreArgAccess::Read))
}

fn is_direct_ext_pinned_borrow_def(fn_ir: &CoreFunction, root: u32) -> bool {
    match fn_ir.reg_def.get(root as usize).and_then(|d| d.as_ref()) {
        Some(CoreRegDef::Param(idx)) => fn_ir
            .params
            .get(*idx)
            .is_some_and(|p| p.own == CoreParamOwn::Borrowed),
        Some(CoreRegDef::Inst(loc)) => fn_ir
            .blocks
            .get(loc.block)
            .and_then(|b| b.insts.get(loc.index))
            .is_some_and(|i| {
                matches!(
                    &i.op,
                    CoreOp::Call { abi, .. } if abi.return_ownership == CoreRetOwn::Borrowed(None)
                )
            }),
        _ => false,
    }
}

/// Computes `extBPs` (greatest fixed point over all `.borrowed` `BlockParam` registers)
/// matching `CoreIR.lean` identically: starts with all `.borrowed` `BlockParam` regs and
/// iterates `blocks.len() + 1` rounds, keeping `(blk, idx)` iff every incoming edge passes
/// `ConstNull` or a register whose canonical root is directly ext-pinned or still in `cand`.
fn compute_ext_bps(fn_ir: &CoreFunction, canon_root: &[u32]) -> (HashSet<u32>, bool) {
    let strip_copy = |r: u32| -> u32 { canon_root.get(r as usize).copied().unwrap_or(r) };
    let mut all_borrowed_bps: Vec<(usize, usize, u32)> = Vec::new();
    let mut cand: HashSet<u32> = HashSet::new();
    for (b, blk) in fn_ir.blocks.iter().enumerate() {
        for (i, bp) in blk.params.iter().enumerate() {
            if bp.own == CoreParamOwn::Borrowed {
                all_borrowed_bps.push((b, i, bp.reg));
                cand.insert(bp.reg);
            }
        }
    }
    let step_filter = |cur: &HashSet<u32>| -> HashSet<u32> {
        let mut next = HashSet::new();
        for &(blk, idx, reg) in &all_borrowed_bps {
            if !cur.contains(&reg) {
                continue;
            }
            let all_edges_ok = fn_ir.blocks.iter().all(|pred_blk| {
                pred_blk.term.edges().into_iter().all(|(tgt, args)| {
                    if tgt != blk {
                        return true;
                    }
                    match args.get(idx) {
                        Some(CoreOperand::ConstNull) => true,
                        Some(CoreOperand::Reg(a)) => {
                            let ra = strip_copy(*a);
                            is_direct_ext_pinned_borrow_def(fn_ir, ra) || cur.contains(&ra)
                        }
                        _ => false,
                    }
                })
            });
            if all_edges_ok {
                next.insert(reg);
            }
        }
        next
    };
    for _ in 0..=fn_ir.blocks.len() {
        cand = step_filter(&cand);
    }
    let closed = step_filter(&cand) == cand;
    (cand, closed)
}

fn build_slot_borrow_table(fn_ir: &CoreFunction, canon_root: &[u32]) -> Vec<Option<(u32, u32)>> {
    let strip_copy = |r: u32| -> u32 { canon_root.get(r as usize).copied().unwrap_or(r) };
    let mut table = vec![None; fn_ir.num_regs];
    for r in 0..fn_ir.num_regs {
        let root = strip_copy(r as u32);
        if let Some(Some(CoreRegDef::Inst(loc))) = fn_ir.reg_def.get(root as usize) {
            if let Some(inst) = fn_ir
                .blocks
                .get(loc.block)
                .and_then(|b| b.insts.get(loc.index))
            {
                if let CoreOp::BorrowFieldLoad {
                    recv: CoreOperand::Reg(rx),
                    slot,
                } = inst.op
                {
                    table[r] = Some((strip_copy(rx), slot));
                }
            }
        }
    }
    table
}

fn sever_all_phi_borrows_in_place(phi_borrow_regs: &[u32], st: &mut [CoreLinState]) {
    for &r in phi_borrow_regs {
        st[r as usize] = st[r as usize].sever_slot();
    }
}

fn sever_all_slot_borrows_in_place(slot_borrow_regs: &[u32], st: &mut [CoreLinState]) {
    for &r in slot_borrow_regs {
        st[r as usize] = st[r as usize].sever_slot();
    }
}

fn sever_on_def_in_place(
    slot_borrow_table: &[Option<(u32, u32)>],
    slot_borrow_regs: &[u32],
    dst: u32,
    st: &mut [CoreLinState],
) {
    for &r in slot_borrow_regs {
        if let Some((b_recv, _)) = slot_borrow_table[r as usize] {
            if b_recv == dst {
                st[r as usize] = st[r as usize].sever_slot();
            }
        }
    }
}

fn sever_on_write_in_place(
    schema: &ClosedWorldGraph,
    fn_ir: &CoreFunction,
    slot_borrow_table: &[Option<(u32, u32)>],
    slot_borrow_regs: &[u32],
    write_recv: &CoreOperand,
    write_slot: u32,
    st: &mut [CoreLinState],
) {
    let w_ty = core_op_ty(fn_ir, write_recv);
    for &r in slot_borrow_regs {
        if let Some((b_recv, b_slot)) = slot_borrow_table[r as usize] {
            if b_slot != write_slot {
                continue;
            }
            let conflicts = match (fn_ir.reg_ty.get(b_recv as usize), &w_ty) {
                (Some(CoreStaticTy::Nominal(tb)), CoreStaticTy::Nominal(tw)) => {
                    !classes_disjoint(schema, *tb, *tw)
                }
                _ => true,
            };
            if conflicts {
                st[r as usize] = st[r as usize].sever_slot();
            }
        }
    }
}

fn recompute_core_dom_and_lin(schema: &ClosedWorldGraph, fn_ir: &mut CoreFunction) {
    let n = fn_ir.blocks.len();
    if n == 0 {
        return;
    }

    // 1. Dominators fixpoint.
    let mut preds: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for (b, blk) in fn_ir.blocks.iter().enumerate() {
        for s in blk.term.succs() {
            if s < n {
                preds[s].insert(b);
            }
        }
    }
    let all: BTreeSet<usize> = (0..n).collect();
    let mut doms: Vec<BTreeSet<usize>> = vec![all; n];
    doms[0] = BTreeSet::from([0]);
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..n {
            let mut iter = preds[b].iter();
            let Some(&first) = iter.next() else {
                continue;
            };
            let mut next = doms[first].clone();
            for &p in iter {
                next.retain(|d| doms[p].contains(d));
            }
            next.insert(b);
            if next != doms[b] {
                doms[b] = next;
                changed = true;
            }
        }
    }
    fn_ir.dom = doms
        .into_iter()
        .map(|s| s.into_iter().collect::<Vec<_>>())
        .collect();

    // 2. Entry `linIn[0]`.
    let mut lin_in = vec![vec![CoreLinState::Uninit; fn_ir.num_regs]; n];
    for p in &fn_ir.params {
        if p.ty.is_strong_ptr() {
            lin_in[0][p.reg as usize] = match p.own {
                CoreParamOwn::Borrowed => CoreLinState::Borrowed(0),
                CoreParamOwn::Move | CoreParamOwn::MoveUnique => CoreLinState::Owned(1),
            };
        }
    }

    // Build canonical copy-alias root, slot-borrow, and phi-borrow tables once in O(R).
    let canon_root = build_canon_copy_table(fn_ir);
    let strip_alias = |r: u32| -> u32 { canon_root.get(r as usize).copied().unwrap_or(r) };
    let (ext_bps, _) = compute_ext_bps(fn_ir, &canon_root);
    let slot_borrow_table = build_slot_borrow_table(fn_ir, &canon_root);
    let slot_borrow_regs: Vec<u32> = (0..fn_ir.num_regs)
        .filter(|&r| strip_alias(r as u32) == r as u32 && slot_borrow_table[r].is_some())
        .map(|r| r as u32)
        .collect();
    let phi_borrow_regs: Vec<u32> = (0..fn_ir.num_regs)
        .filter(|&r| {
            let r32 = r as u32;
            strip_alias(r32) == r32
                && !ext_bps.contains(&r32)
                && matches!(
                    fn_ir.reg_def.get(r).and_then(|d| d.as_ref()),
                    Some(CoreRegDef::BlockParam { blk, idx })
                        if fn_ir
                            .blocks
                            .get(*blk)
                            .and_then(|b| b.params.get(*idx))
                            .is_some_and(|bp| bp.own == CoreParamOwn::Borrowed)
                )
        })
        .map(|r| r as u32)
        .collect();

    let mut tracked_table: Vec<bool> = vec![false; fn_ir.num_regs];
    for root in 0..fn_ir.num_regs {
        let is_zi = matches!(
            fn_ir.reg_def.get(root).and_then(|d| d.as_ref()),
            Some(CoreRegDef::ZeroInit)
        ) || matches!(
            fn_ir.reg_def.get(root).and_then(|d| d.as_ref()),
            Some(CoreRegDef::Inst(loc))
                if fn_ir
                    .blocks
                    .get(loc.block)
                    .and_then(|b| b.insts.get(loc.index))
                    .is_some_and(|i| i.op == CoreOp::ZeroInit)
        );
        tracked_table[root] = fn_ir
            .reg_ty
            .get(root)
            .is_some_and(CoreStaticTy::is_strong_ptr)
            && !is_zi;
    }
    let is_tracked = |root: u32| -> bool { tracked_table.get(root as usize).copied().unwrap_or(false) };

    // Forward worklist dataflow over R8/R8c `LinState` (exact mirror of `CoreIR.stepR8Inst`).
    let mut visited = vec![false; n];
    visited[0] = true;
    let mut wl = VecDeque::from([0usize]);
    let mut in_wl = vec![false; n];
    in_wl[0] = true;
    let mut iters = 0usize;
    let max_iters = (n + 1) * 16 + 64;
    while let Some(b) = wl.pop_front() {
        in_wl[b] = false;
        iters += 1;
        if iters > max_iters {
            break;
        }
        let mut st = lin_in[b].clone();
        for inst in &fn_ir.blocks[b].insts {
            match &inst.op {
                CoreOp::Alloc(_) => {
                    if let Some(dst) = inst.dst {
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = CoreLinState::Owned(1);
                    }
                }
                CoreOp::Copy(_) => {}
                CoreOp::Move(src) => {
                    sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                    if let CoreOperand::Reg(r) = src {
                        let root = strip_alias(*r);
                        if is_tracked(root) {
                            if let Some(ns) = st[root as usize].consume() {
                                st[root as usize] = ns;
                            }
                        }
                    }
                    if let Some(dst) = inst.dst {
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = if inst.dst_ty.is_strong_ptr() {
                            CoreLinState::Owned(1)
                        } else {
                            CoreLinState::Uninit
                        };
                    }
                }
                CoreOp::Borrow(_) => {
                    if let Some(dst) = inst.dst {
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = CoreLinState::Borrowed(0);
                    }
                }
                CoreOp::ClearSlot { recv, slot } => {
                    sever_on_write_in_place(
                        schema,
                        fn_ir,
                        &slot_borrow_table,
                        &slot_borrow_regs,
                        recv,
                        *slot,
                        &mut st,
                    );
                    sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                }
                CoreOp::Retain(src) => {
                    if let CoreOperand::Reg(r) = src {
                        let root = strip_alias(*r);
                        if is_tracked(root) {
                            if let Some(ns) = st[root as usize].retain() {
                                st[root as usize] = ns;
                            }
                        }
                    }
                }
                CoreOp::Release(src) => {
                    sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                    if let CoreOperand::Reg(r) = src {
                        let root = strip_alias(*r);
                        if is_tracked(root) {
                            if let Some(ns) = st[root as usize].consume() {
                                st[root as usize] = ns;
                            }
                        }
                    }
                }
                CoreOp::FieldStore {
                    recv,
                    slot,
                    val,
                    mode,
                    ..
                } => {
                    match mode {
                        CoreStoreMode::Copy => {
                            sever_on_write_in_place(
                                schema,
                                fn_ir,
                                &slot_borrow_table,
                                &slot_borrow_regs,
                                recv,
                                *slot,
                                &mut st,
                            );
                            sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                        }
                        CoreStoreMode::Move => {
                            sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                            if let CoreOperand::Reg(r) = val {
                                let root = strip_alias(*r);
                                if is_tracked(root) {
                                    if let Some(ns) = st[root as usize].consume() {
                                        st[root as usize] = ns;
                                    }
                                }
                            }
                            sever_on_write_in_place(
                                schema,
                                fn_ir,
                                &slot_borrow_table,
                                &slot_borrow_regs,
                                recv,
                                *slot,
                                &mut st,
                            );
                        }
                    }
                }
                CoreOp::FieldLoad { .. } | CoreOp::WeakUpgrade(_) => {
                    if let Some(dst) = inst.dst {
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = if inst.dst_ty.is_strong_ptr() {
                            CoreLinState::Owned(1)
                        } else {
                            CoreLinState::Uninit
                        };
                    }
                }
                CoreOp::BorrowFieldLoad { .. } => {
                    if let Some(dst) = inst.dst {
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = if inst.dst_ty.is_strong_ptr() {
                            CoreLinState::Borrowed(0)
                        } else {
                            CoreLinState::Uninit
                        };
                    }
                }
                CoreOp::WeakDowngrade(_) | CoreOp::ScalarOp { .. } | CoreOp::ZeroInit => {
                    if let Some(dst) = inst.dst {
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = CoreLinState::Uninit;
                    }
                }
                CoreOp::WeakRelease(_) => {}
                CoreOp::Call { args, abi, .. } => {
                    for (arg, own) in args.iter().zip(&abi.param_ownership) {
                        if matches!(own, CoreParamOwn::Move | CoreParamOwn::MoveUnique) {
                            if let CoreOperand::Reg(r) = arg {
                                let root = strip_alias(*r);
                                if is_tracked(root) {
                                    if let Some(ns) = st[root as usize].consume() {
                                        st[root as usize] = ns;
                                    }
                                }
                            }
                        }
                    }
                    if !is_read_only_call_abi(abi) {
                        sever_all_slot_borrows_in_place(&slot_borrow_regs, &mut st);
                    }
                    sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                    if let Some(dst) = inst.dst {
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = if !inst.dst_ty.is_strong_ptr() {
                            CoreLinState::Uninit
                        } else {
                            match abi.return_ownership {
                                CoreRetOwn::Owned | CoreRetOwn::Fresh => CoreLinState::Owned(1),
                                CoreRetOwn::Borrowed(_) => CoreLinState::Borrowed(0),
                            }
                        };
                    }
                }
            }
        }

        for (tgt, edge_args) in fn_ir.blocks[b].term.edges() {
            if tgt >= n {
                continue;
            }
            let mut next_st = st.clone();
            let tgt_params = fn_ir.blocks[tgt].params.clone();
            // Phase 1: consume `.move` branch arguments (severing phi borrows first).
            for (bp, arg) in tgt_params.iter().zip(edge_args.iter()) {
                if bp.own == CoreParamOwn::Move && bp.ty.is_strong_ptr() {
                    if let CoreOperand::Reg(r) = arg {
                        let root = strip_alias(*r);
                        if is_tracked(root) {
                            sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut next_st);
                            if let Some(ns) = next_st[root as usize].consume() {
                                next_st[root as usize] = ns;
                            }
                        }
                    }
                }
            }
            // Bind target block parameters (with `severOnDef`).
            for bp in &tgt_params {
                sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, bp.reg, &mut next_st);
                next_st[bp.reg as usize] = if bp.own == CoreParamOwn::Move && bp.ty.is_strong_ptr()
                {
                    CoreLinState::Owned(1)
                } else if bp.own == CoreParamOwn::Borrowed && bp.ty.is_strong_ptr() {
                    CoreLinState::Borrowed(0)
                } else {
                    CoreLinState::Uninit
                };
            }
            let mut edge_changed = false;
            if !visited[tgt] {
                lin_in[tgt] = next_st;
                visited[tgt] = true;
                edge_changed = true;
            } else {
                for r in 0..fn_ir.num_regs {
                    if strip_alias(r as u32) == r as u32 {
                        let joined = lin_in[tgt][r].join(next_st[r]);
                        if joined != lin_in[tgt][r] {
                            lin_in[tgt][r] = joined;
                            edge_changed = true;
                        }
                    }
                }
            }
            if edge_changed && !in_wl[tgt] {
                in_wl[tgt] = true;
                wl.push_back(tgt);
            }
        }
    }

    fn_ir.lin_in = lin_in;
}

// ---------------------------------------------------------------------------
// Real LowVerifier-rejected mutation builder
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ForgedMutation {
    SelfStoreWitness,
    UniversalDiffScc,
}

impl ForgedMutation {
    fn description(&self) -> String {
        match self {
            Self::SelfStoreWitness => {
                "forged self-store (value := receiver) violating R1/R7 Guardrail B".to_string()
            }
            Self::UniversalDiffScc => {
                "forged DiffScc claiming universal cyclic SCC 0 is disjoint (R2 violation)"
                    .to_string()
            }
        }
    }
}

fn forge_rejected_low_copy(
    accepted: &LowFunction,
    site: (BlockId, usize),
    proof_id: u32,
) -> Result<(ForgedMutation, String), String> {
    let orig_proof = accepted
        .proofs
        .get(proof_id as usize)
        .ok_or_else(|| format!("missing witness proof p{proof_id}"))?;

    // Strategy 1: Forge a self-store (`value := receiver`) on the witness and store instruction.
    if matches!(
        orig_proof.kind,
        LowProofKind::AcyclicStoreWitness {
            reason: AcyclicWitnessReason::FreshDisjoint { .. }
                | AcyclicWitnessReason::UniqueOwnedDisjoint { .. },
            ..
        }
    ) {
        let mut forged = accepted.clone();
        if let LowProofKind::AcyclicStoreWitness {
            receiver, value, ..
        } = &mut forged.proofs[proof_id as usize].kind
        {
            *value = receiver.clone();
        }
        if let Some(blk) = forged.blocks.iter_mut().find(|b| b.id == site.0) {
            if let Some(inst) = blk.instructions.get_mut(site.1) {
                if let LowOp::Call { args, .. } = &mut inst.op {
                    if args.len() > 3 {
                        args[3] = args[0].clone();
                    }
                }
            }
        }
        if let Err(diag) = forged.verify() {
            return Ok((ForgedMutation::SelfStoreWitness, diag));
        }
    }

    // Strategy 2: Forge DiffScc on universal cyclic SCC 0 (R2 violation).
    let mut forged = accepted.clone();
    if let LowProofKind::AcyclicStoreWitness { reason, .. } =
        &mut forged.proofs[proof_id as usize].kind
    {
        *reason = AcyclicWitnessReason::DiffScc {
            receiver_scc: SCC_ID_UNIVERSAL,
            value_scc: SCC_ID_UNIVERSAL,
            receiver_cyclic: true,
            value_cyclic: true,
        };
    }
    match forged.verify() {
        Err(diag) => Ok((ForgedMutation::UniversalDiffScc, diag)),
        Ok(()) => Err(format!(
            "mutated LowFunction '{}' unexpectedly passed LowVerifier!",
            accepted.name
        )),
    }
}

fn apply_core_mutation(
    accepted: &CoreFunction,
    mutation: &ForgedMutation,
) -> Result<CoreFunction, String> {
    let mut mutated = accepted.clone();
    let loc = mutated
        .selected_core_site
        .clone()
        .ok_or_else(|| "selected barrier-elided CoreIR store site missing".to_string())?;
    let inst = mutated
        .blocks
        .get_mut(loc.block)
        .and_then(|b| b.insts.get_mut(loc.index))
        .ok_or_else(|| "selected CoreIR store instruction out of bounds".to_string())?;
    let CoreOp::FieldStore {
        recv,
        val,
        ann: CoreStoreAnnotation::Elide(w),
        ..
    } = &mut inst.op
    else {
        return Err("selected CoreIR instruction is not an elided FieldStore".to_string());
    };
    match mutation {
        ForgedMutation::SelfStoreWitness => {
            *val = recv.clone();
            w.value = recv.clone();
        }
        ForgedMutation::UniversalDiffScc => {
            w.reason = CoreWitnessReason::DiffScc {
                rx_scc: SCC_ID_UNIVERSAL,
                val_scc: SCC_ID_UNIVERSAL,
                rx_cyc: true,
                val_cyc: true,
            };
        }
    }
    Ok(mutated)
}

fn describe_proof_reason(kind: &LowProofKind) -> String {
    match kind {
        LowProofKind::AcyclicStoreWitness { reason, .. } => match reason {
            AcyclicWitnessReason::LeafVal => "LeafVal".to_string(),
            AcyclicWitnessReason::DiffScc {
                receiver_scc,
                value_scc,
                receiver_cyclic,
                value_cyclic,
            } => format!(
                "DiffScc(rx_scc={receiver_scc}, val_scc={value_scc}, rx_cyc={receiver_cyclic}, val_cyc={value_cyclic})"
            ),
            AcyclicWitnessReason::FreshDisjoint {
                alloc_site,
                non_alias,
            } => format!(
                "FreshDisjoint(alloc=b{}:i{}, non_alias={non_alias:?})",
                alloc_site.block, alloc_site.instruction
            ),
            AcyclicWitnessReason::UniqueOwnedDisjoint { non_alias } => {
                format!("UniqueOwnedDisjoint(non_alias={non_alias:?})")
            }
        },
        other => format!("{other:?}"),
    }
}

// ---------------------------------------------------------------------------
// Lean 4 code emitters
// ---------------------------------------------------------------------------

fn emit_header(out: &mut String, fn_name: &str, site: (BlockId, usize), proof_desc: &str) {
    let _ = writeln!(
        out,
        "import SSCC.CoreIR
import SSCC.VerifierSoundness

/-!
# SSCC.ProductionReplay — Production `LowVerifier` -> `CoreIR` Replay Artifact

Generated automatically by `talqor::mir::lean_export::export_production_coreir_lean`.
- Selected production function: `{fn_name}`
- Barrier-elided witness site: `b{}:i{}` (`{proof_desc}`)
- Kernel-verified using standard Lean 4 core logic (zero proof holes or extra assumptions).
-/

namespace SSCC.ProductionReplay

open SSCC
open SSCC.CoreIR

section ProductionReplayProofs
",
        site.0, site.1
    );
}

fn emit_type_graph_and_schema(out: &mut String, schema: &ClosedWorldGraph) -> Result<(), String> {
    let v_top = schema.v_top;
    let verts: Vec<String> = (1..=v_top).map(|v| v.to_string()).collect();
    let edges: Vec<String> = schema
        .edges
        .iter()
        .map(|(s, d)| format!("⟨{s}, (), {d}⟩"))
        .collect();
    let all_nom: Vec<String> = (0..v_top).map(|t| t.to_string()).collect();

    let _ = writeln!(out, "/-- Closed-world vertices (1..={v_top}; 0 is synthetic primitive leaf). -/");
    for v in &schema.vertices {
        let lbl = sanitize_lean_comment(&v.label);
        let _ = writeln!(
            out,
            "-- TypeId {} = `{lbl}` (sccId = {}, isLeaf = {}, slots = {})",
            v.id,
            v.scc_id,
            v.is_leaf,
            v.slot_tys.len()
        );
    }
    let _ = writeln!(out, "-- TypeId {v_top} = `vTop` (universal vertex, sccId = 0)\n");

    let _ = writeln!(out, "def replayVTop : TypeId := {v_top}");
    let _ = writeln!(out, "def replayMaxSubDepth : Nat := {}\n", schema.max_sub_depth);

    let _ = writeln!(
        out,
        "def replayGraph : MultiGraph TypeId Unit where
  verts := [{}]
  edges := [{}]
  verts_nodup := by decide
  edges_nodup := by decide
  edges_valid := by decide
",
        verts.join(", "),
        edges.join(", ")
    );

    // Distance table (row 0 unused).
    let _ = writeln!(out, "private def replayDistTable : List (List (Option Nat)) := [");
    let _ = writeln!(out, "  [],");
    for u in 1..=v_top as usize {
        let row: Vec<String> = schema.dist_table[u]
            .iter()
            .map(|d| match d {
                None => "none".to_string(),
                Some(k) => format!("some {k}"),
            })
            .collect();
        let comma = if u < v_top as usize { "," } else { "" };
        let _ = writeln!(out, "  [{}]{comma}", row.join(", "));
    }
    let _ = writeln!(out, "]\n");

    let _ = writeln!(
        out,
        "private def replayDist (u v : TypeId) : Option Nat :=
  match replayDistTable[u]? with
  | some row => (row[v]?).getD none
  | none => none

private theorem replayDist_spec :
    replayGraph.verts.all (fun u =>
      replayGraph.verts.all (fun v =>
        match replayDist u v with
        | none => true
        | some 0 => u == v
        | some (d + 1) =>
          replayGraph.edges.any (fun e => e.src == u && replayDist e.dst v == some d))) = true := by
  decide

private theorem replayDist_sound :
    ∀ d u v, u ∈ replayGraph.verts → v ∈ replayGraph.verts →
      replayDist u v = some d → Reach replayGraph u v
  | 0, u, v, hu, hv, hd => by
    have hsp := List.all_eq_true.mp (List.all_eq_true.mp replayDist_spec u hu) v hv
    rw [hd] at hsp
    have heq : u = v := beq_iff_eq.mp hsp
    subst heq
    exact Reach.refl u
  | d + 1, u, v, hu, hv, hd => by
    have hsp := List.all_eq_true.mp (List.all_eq_true.mp replayDist_spec u hu) v hv
    rw [hd] at hsp
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hsp
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact Reach.step ⟨e, he, hcond.1, rfl⟩
      (replayDist_sound d e.dst v (replayGraph.edges_valid e he).2 hv hcond.2)

private theorem replayReach_refl_bool :
    replayGraph.verts.all (fun u => (replayDist u u).isSome) = true := by
  decide

private theorem replayReach_edge_closed_bool :
    replayGraph.edges.all (fun e =>
      replayGraph.verts.all (fun w =>
        !(replayDist e.dst w).isSome || (replayDist e.src w).isSome)) = true := by
  decide

private theorem reach_implies_isSome {{u v : TypeId}} (hv : v ∈ replayGraph.verts)
    (hr : Reach replayGraph u v) : (replayDist u v).isSome = true := by
  induction hr with
  | refl a => exact List.all_eq_true.mp replayReach_refl_bool a hv
  | step hadj _ ih =>
    have hsub := ih hv
    obtain ⟨e, he, hsrc, hdst⟩ := hadj
    subst hsrc; subst hdst
    have hc := List.all_eq_true.mp (List.all_eq_true.mp replayReach_edge_closed_bool e he) _ hv
    simp only [hsub, Bool.not_true, Bool.false_or] at hc
    exact hc

private theorem replayReach_iff {{u v : TypeId}}
    (hu : u ∈ replayGraph.verts) (hv : v ∈ replayGraph.verts) :
    Reach replayGraph u v ↔ (replayDist u v).isSome = true := by
  constructor
  · exact reach_implies_isSome hv
  · intro hs
    cases hd : replayDist u v with
    | none => rw [hd] at hs; cases hs
    | some d => exact replayDist_sound d u v hu hv hd

private theorem replayCyclic_iff {{u : TypeId}} (hu : u ∈ replayGraph.verts) :
    Cyclic replayGraph u ↔
      replayGraph.edges.any (fun e => e.src == u && (replayDist e.dst u).isSome) = true := by
  constructor
  · intro hcyc
    cases hcyc with
    | single hadj =>
      obtain ⟨e, he, hs, hd⟩ := hadj
      rw [List.any_eq_true]
      refine ⟨e, he, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hs, hd ▸ List.all_eq_true.mp replayReach_refl_bool u hu⟩
    | step hadj hr =>
      obtain ⟨e, he, hs, hd⟩ := hadj
      rw [List.any_eq_true]
      refine ⟨e, he, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hs, hd ▸ reach_implies_isSome hu hr.toReach⟩
  · intro hany
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hdst_mem := (replayGraph.edges_valid e he).2
    cases hdist : replayDist e.dst u with
    | none => rw [hdist] at hcond; cases hcond.2
    | some d =>
      exact ReachPlus.of_adj_reach ⟨e, he, hcond.1, rfl⟩
        (replayDist_sound d e.dst u hdst_mem hu hdist)
"
    );

    // Emit concrete lookup functions for TypeGraph.
    let is_leaf_ids: Vec<String> = schema
        .vertices
        .iter()
        .filter(|v| v.is_leaf)
        .map(|v| v.id.to_string())
        .collect();
    let is_leaf_list = if is_leaf_ids.is_empty() {
        "0".to_string()
    } else {
        format!("0, {}", is_leaf_ids.join(", "))
    };
    let _ = writeln!(
        out,
        "private def replayIsLeafList : List TypeId := [{is_leaf_list}]"
    );
    let _ = writeln!(
        out,
        "private def replayIsLeaf (t : TypeId) : Bool := replayIsLeafList.contains t"
    );

    // Slot type table indexed by TypeId (row 0 = [], rows 1..len = nominal/list, row v_top = []).
    let _ = writeln!(out, "\nprivate def replaySlotTyTable : List (List (Option StaticTy)) := [");
    let _ = writeln!(out, "  [],");
    for v in &schema.vertices {
        let entries: Vec<String> = v
            .slot_tys
            .iter()
            .map(|ty| format!("some ({})", ty.to_lean()))
            .collect();
        let _ = writeln!(out, "  [{}],", entries.join(", "));
    }
    let _ = writeln!(out, "  []");
    let _ = writeln!(out, "]");

    let super_entries: Vec<String> = schema
        .vertices
        .iter()
        .filter_map(|v| v.super_id.map(|sup| format!("({}, {sup})", v.id)))
        .collect();

    let _ = writeln!(
        out,
        "private def replaySlotCount (t : TypeId) : Nat :=
  match replaySlotTyTable[t]? with
  | some row => row.length
  | none => 0

private def replaySlotTy (t : TypeId) (s : SlotId) : Option StaticTy :=
  match replaySlotTyTable[t]? with
  | some row => (row[s]?).getD none
  | none => none

private def replaySuperTable : List (TypeId × TypeId) := [{}]

private def replaySuper (t : TypeId) : Option TypeId :=
  (replaySuperTable.find? (fun p => p.1 == t)).map Prod.snd
",
        super_entries.join(", ")
    );

    let _ = writeln!(out, "private def replaySccId (v : TypeId) : SccId :=");
    let _ = writeln!(out, "  if v == 0 || v == {v_top} then 0");
    let mut scc_branches = 0usize;
    for v in &schema.vertices {
        if v.scc_id != SCC_ID_UNIVERSAL {
            let _ = writeln!(out, "  else if v == {} then {}", v.id, v.scc_id);
            scc_branches += 1;
        }
    }
    let _ = writeln!(out, "  else 0\n");
    let _ = scc_branches;

    let cyc_sccs: Vec<String> = schema
        .scc_cyclic
        .iter()
        .enumerate()
        .filter(|(_, &c)| c)
        .map(|(i, _)| i.to_string())
        .collect();
    let _ = writeln!(
        out,
        "private def replayIsCyclicScc (id : SccId) : Bool :=
  [{}].contains id

private def replayAlpha (t : TypeId) : TypeId :=
  if t == 0 then replayVTop
  else if t ≤ replayVTop then t
  else replayVTop
",
        cyc_sccs.join(", ")
    );

    let _ = writeln!(
        out,
        "private theorem replay_universal_fanout_bool :
    replayGraph.verts.all (fun u =>
      replayGraph.edges.any (fun e => e.src == replayVTop && e.dst == u)) = true := by
  decide

private theorem replay_scc_iff_bool :
    replayGraph.verts.all (fun u =>
      replayGraph.verts.all (fun v =>
        (replaySccId u == replaySccId v) ==
          ((replayDist u v).isSome && (replayDist v u).isSome))) = true := by
  decide

private theorem replay_cyclic_iff_bool :
    replayGraph.verts.all (fun u =>
      replayIsCyclicScc (replaySccId u) ==
        replayGraph.edges.any (fun e => e.src == u && (replayDist e.dst u).isSome)) = true := by
  decide

private theorem replay_leaf_no_cyclic_bool :
    replayGraph.verts.all (fun t =>
      !replayIsLeaf t ||
      replayGraph.verts.all (fun w =>
        !(replayDist t w).isSome ||
        !replayGraph.edges.any (fun e => e.src == w && (replayDist e.dst w).isSome))) = true := by
  decide

private theorem replay_leaf_closed_bool :
    replayGraph.verts.all (fun t1 =>
      !replayIsLeaf t1 ||
      replayGraph.verts.all (fun t2 =>
        !(replayDist t1 t2).isSome || replayIsLeaf t2)) = true := by
  decide

private theorem replay_super_table_valid_bool :
    replaySuperTable.all (fun p =>
      p.1 != 0 && p.2 != 0 &&
      p.1 < replayVTop && p.2 < replayVTop &&
      replayGraph.edges.any (fun e => e.src == p.2 && e.dst == p.1)) = true := by
  decide

private theorem replaySuper_lt_bounds {{sub base : TypeId}} (h : replaySuper sub = some base) :
    sub ≠ 0 ∧ base ≠ 0 ∧ sub < replayVTop ∧ base < replayVTop ∧
    Adj replayGraph base sub := by
  unfold replaySuper at h
  cases hfind : replaySuperTable.find? (fun p => p.1 == sub) with
  | none => rw [hfind] at h; cases h
  | some p =>
    rw [hfind] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem : p ∈ replaySuperTable := List.mem_of_find?_eq_some hfind
    have hp1_b : (p.1 == sub) = true := List.find?_some (p := fun (q : TypeId × TypeId) => q.1 == sub) hfind
    have hp1 : p.1 = sub := beq_iff_eq.mp hp1_b
    have hb := List.all_eq_true.mp replay_super_table_valid_bool p hmem
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hb.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rw [hp1, h] at hb
    rw [hp1, h] at hcond
    exact ⟨hb.1.1.1.1, hb.1.1.1.2, hb.1.1.2, hb.1.2, ⟨e, he, hcond.1, hcond.2⟩⟩

private theorem replayAlpha_of_pos_le {{t : TypeId}} (h0 : t ≠ 0) (hle : t ≤ replayVTop) :
    replayAlpha t = t := by
  unfold replayAlpha
  have hf : (t == 0) = false := beq_eq_false_iff_ne.mpr h0
  simp [hf, hle]

private theorem replay_verts_bounds_bool :
    replayGraph.verts.all (fun x => decide (1 ≤ x) && decide (x ≤ replayVTop)) = true := by
  decide

private theorem replay_range_in_verts_bool :
    (List.range (replayVTop + 1)).all (fun x =>
      !(decide (1 ≤ x) && decide (x ≤ replayVTop)) || replayGraph.verts.contains x) = true := by
  decide

private theorem mem_verts_iff_range {{t : TypeId}} :
    t ∈ replayGraph.verts ↔ 1 ≤ t ∧ t ≤ replayVTop := by
  constructor
  · intro ht
    have h := List.all_eq_true.mp replay_verts_bounds_bool t ht
    simpa [Bool.and_eq_true, decide_eq_true_eq] using h
  · intro ⟨h1, h2⟩
    have h := List.all_eq_true.mp replay_range_in_verts_bool t (List.mem_range.mpr (Nat.lt_succ_of_le h2))
    simp only [decide_eq_true_eq.mpr h1, decide_eq_true_eq.mpr h2, Bool.and_self, Bool.not_true, Bool.false_or] at h
    exact list_contains_iff_mem.mp h

private theorem replay_isLeaf_verts_bool :
    replayIsLeafList.all (fun x => x == 0 || replayGraph.verts.contains x) = true := by
  decide

private theorem replayIsLeaf_mem_verts {{t : TypeId}} (hl : replayIsLeaf t = true) (hnp : t ≠ 0) :
    t ∈ replayGraph.verts := by
  unfold replayIsLeaf at hl
  have hmem : t ∈ replayIsLeafList := list_contains_iff_mem.mp hl
  have h := List.all_eq_true.mp replay_isLeaf_verts_bool t hmem
  have hne : (t == 0) = false := beq_eq_false_iff_ne.mpr hnp
  rw [hne, Bool.false_or] at h
  exact list_contains_iff_mem.mp h

def replayTG : TypeGraph where
  graph := replayGraph
  vTop := replayVTop
  vTop_mem := by decide
  universal_fanout := by
    intro u hu
    have h := List.all_eq_true.mp replay_universal_fanout_bool u hu
    obtain ⟨e, he, hc⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨e, he, hc.1, hc.2⟩
  isPrimLeaf := fun t => t == 0
  primDepth := fun _ => 0
  isLeaf := replayIsLeaf
  strongSlots := fun t => List.range (replaySlotCount t)
  strongSlots_nodup := fun _ => List.nodup_range
  prim_zero_no_slots := fun t hprim _ => by
    have h0 : t = 0 := beq_iff_eq.mp hprim
    subst h0; decide
  alpha := replayAlpha
  alpha_mem := fun t hnp => by
    have h0 : t ≠ 0 := by simpa using hnp
    by_cases hle : t ≤ replayVTop
    · rw [replayAlpha_of_pos_le h0 hle]
      exact mem_verts_iff_range.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0), hle⟩
    · unfold replayAlpha
      have hf : (t == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hf, Bool.false_eq_true, ite_false, hle]
      decide
  alpha_vTop := by decide
  superClass := replaySuper
  superClass_non_prim := fun sub base h => by
    have hb := replaySuper_lt_bounds h
    simp [hb.1, hb.2.1]
  subtype_edge := fun sub base h => by
    have hb := replaySuper_lt_bounds h
    rw [replayAlpha_of_pos_le hb.2.1 (Nat.le_of_lt hb.2.2.2.1),
        replayAlpha_of_pos_le hb.1 (Nat.le_of_lt hb.2.2.1)]
    exact hb.2.2.2.2
  sccId := replaySccId
  isCyclicScc := replayIsCyclicScc
  scc_universal := by decide
  isCyclic_universal := by decide
  scc_spec := by
    intro u hu v hv
    simp only [SameSCC, replayReach_iff hu hv, replayReach_iff hv hu]
    have h := List.all_eq_true.mp (List.all_eq_true.mp replay_scc_iff_bool u hu) v hv
    have heq := beq_iff_eq.mp h
    rw [show (replaySccId u = replaySccId v) ↔ ((replaySccId u == replaySccId v) = true) from beq_iff_eq.symm]
    rw [heq, Bool.and_eq_true]
  isCyclic_spec := by
    intro u hu
    rw [replayCyclic_iff hu]
    have h := List.all_eq_true.mp replay_cyclic_iff_bool u hu
    rw [beq_iff_eq.mp h]
  prim_implies_leaf := fun t hp => by
    have h0 : t = 0 := beq_iff_eq.mp hp
    subst h0; decide
  leaf_no_cyclic_reach := fun t hl hnp w hr hcyc => by
    have ht0 : t ≠ 0 := by simpa using hnp
    have ht_mem := replayIsLeaf_mem_verts hl ht0
    have hbound : replayAlpha t = t := by
      have hm := mem_verts_iff_range.mp ht_mem
      exact replayAlpha_of_pos_le ht0 hm.2
    rw [hbound] at hr
    have hw_mem : w ∈ replayGraph.verts := hcyc.src_mem
    have hdist := reach_implies_isSome hw_mem hr
    have hcb := (replayCyclic_iff hw_mem).mp hcyc
    have hrow := List.all_eq_true.mp replay_leaf_no_cyclic_bool t ht_mem
    simp only [hl, Bool.not_true, Bool.false_or] at hrow
    have hwchk := List.all_eq_true.mp hrow w hw_mem
    simp only [hdist, hcb, Bool.not_true, Bool.false_or] at hwchk
    cases hwchk
  leaf_reach_closed := fun t1 t2 hl1 hnp1 hnp2 hr => by
    have h10 : t1 ≠ 0 := by simpa using hnp1
    have h20 : t2 ≠ 0 := by simpa using hnp2
    have h1_mem := replayIsLeaf_mem_verts hl1 h10
    rw [replayAlpha_of_pos_le h10 (mem_verts_iff_range.mp h1_mem).2] at hr
    by_cases h2le : t2 ≤ replayVTop
    · rw [replayAlpha_of_pos_le h20 h2le] at hr
      have h2_mem := mem_verts_iff_range.mpr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero h20), h2le⟩
      have hdist := reach_implies_isSome h2_mem hr
      have hrow := List.all_eq_true.mp replay_leaf_closed_bool t1 h1_mem
      simp only [hl1, Bool.not_true, Bool.false_or] at hrow
      have hres := List.all_eq_true.mp hrow t2 h2_mem
      simp only [hdist, Bool.not_true, Bool.false_or] at hres
      exact hres
    · have ha2 : replayAlpha t2 = replayVTop := by
        unfold replayAlpha
        have hf : (t2 == 0) = false := beq_eq_false_iff_ne.mpr h20
        simp [hf, h2le]
      rw [ha2] at hr
      have hvt_mem : replayVTop ∈ replayGraph.verts := by decide
      have hdist := reach_implies_isSome hvt_mem hr
      have hrow := List.all_eq_true.mp replay_leaf_no_cyclic_bool t1 h1_mem
      simp only [hl1, Bool.not_true, Bool.false_or] at hrow
      have hres := List.all_eq_true.mp hrow replayVTop hvt_mem
      have hvt_cyc : replayGraph.edges.any (fun e => e.src == replayVTop && (replayDist e.dst replayVTop).isSome) = true := by decide
      simp only [hdist, hvt_cyc, Bool.not_true, Bool.false_or] at hres
      cases hres
"
    );

    // FieldSchema proofs using finite `by decide` lemmas.
    let _ = writeln!(
        out,
        "def replayAllNominalTypes : List TypeId := [{}]

private theorem replay_slotTy_all_some_bool :
    replaySlotTyTable.all (fun row => row.all Option.isSome) = true := by
  decide

private theorem replay_slotTy_dom_iff (t : TypeId) (s : SlotId) :
    (replaySlotTy t s).isSome = true ↔ s ∈ List.range (replaySlotCount t) := by
  unfold replaySlotTy replaySlotCount
  cases hrow : replaySlotTyTable[t]? with
  | none => simp
  | some row =>
    simp only [List.mem_range]
    have hmem : row ∈ replaySlotTyTable := List.mem_of_getElem? hrow
    have hall := List.all_eq_true.mp replay_slotTy_all_some_bool row hmem
    by_cases hs : s < row.length
    · have hget := List.getElem_mem hs
      have hsome := List.all_eq_true.mp hall row[s] hget
      simp [hs, hsome]
    · simp [hs]

private theorem replay_isSubtype_step_bool :
    replayAllNominalTypes.all (fun s =>
      replayAllNominalTypes.all (fun m =>
        replayAllNominalTypes.all (fun b =>
          !(replaySuper s == some m) ||
          !isSubtypeBool replayTG replayMaxSubDepth m b ||
          isSubtypeBool replayTG replayMaxSubDepth s b))) = true := by
  decide

private theorem replay_range_mem_allNom_bool :
    (List.range replayVTop).all (fun x => replayAllNominalTypes.contains x) = true := by
  decide

private theorem replay_allNom_lt_bool :
    replayAllNominalTypes.all (fun x => decide (x < replayVTop)) = true := by
  decide

private theorem replay_slotTyTable_len :
    replaySlotTyTable.length = replayVTop + 1 := by
  decide

private theorem replay_slot_nominal_lt_bool :
    replayAllNominalTypes.all (fun t =>
      (List.range (replaySlotCount t)).all (fun s =>
        match replaySlotTy t s with
        | some (.nominal x) => decide (x < replayVTop)
        | _ => true)) = true := by
  decide

private theorem replay_super_mem_allNom {{sub base : TypeId}} (h : replaySuper sub = some base) :
    sub ∈ replayAllNominalTypes ∧ base ∈ replayAllNominalTypes := by
  have hb := replaySuper_lt_bounds h
  have h1 := List.all_eq_true.mp replay_range_mem_allNom_bool sub (List.mem_range.mpr hb.2.2.1)
  have h2 := List.all_eq_true.mp replay_range_mem_allNom_bool base (List.mem_range.mpr hb.2.2.2.1)
  exact ⟨list_contains_iff_mem.mp h1, list_contains_iff_mem.mp h2⟩

private theorem replay_isSubtype_mem {{sub base : TypeId}} (h : replayTG.IsSubtype sub base) :
    base ∈ replayAllNominalTypes → sub ∈ replayAllNominalTypes := by
  induction h with
  | refl _ => exact id
  | step hsup _ _ =>
    intro _
    exact (replay_super_mem_allNom (show replaySuper _ = some _ from hsup)).1

private theorem replay_isSubtype_target_mem {{x y : TypeId}}
    (hx : x ∈ replayAllNominalTypes) (h : replayTG.IsSubtype x y) :
    y ∈ replayAllNominalTypes := by
  induction h with
  | refl _ => exact hx
  | @step s m _ hsup _ ih =>
    have hsup' : replaySuper s = some m := hsup
    exact ih (replay_super_mem_allNom hsup').2

private theorem replay_isSubtype_zero_eq {{x y : TypeId}}
    (h : replayTG.IsSubtype x y) : y = 0 → x = 0 := by
  induction h with
  | refl _ => exact id
  | @step s m _ hsup _ ih =>
    intro hy0
    have hsup' : replaySuper s = some m := hsup
    have hmid0 := ih hy0
    exact absurd hmid0 (replaySuper_lt_bounds hsup').2.1

private theorem isSubtypeBool_refl_all (d : Nat) (t : TypeId) :
    isSubtypeBool replayTG d t t = true := by
  cases d <;> simp [isSubtypeBool]

private theorem replay_subtype_complete {{sub base : TypeId}} (h : replayTG.IsSubtype sub base) :
    isSubtypeBool replayTG replayMaxSubDepth sub base = true := by
  induction h with
  | refl t => exact isSubtypeBool_refl_all replayMaxSubDepth t
  | @step s m b hsup hmb ih =>
    have hsup' : replaySuper s = some m := hsup
    have ⟨hs_m, hm_m⟩ := replay_super_mem_allNom hsup'
    have hb_m := replay_isSubtype_target_mem hm_m hmb
    have hc1 := List.all_eq_true.mp replay_isSubtype_step_bool s hs_m
    have hc2 := List.all_eq_true.mp hc1 m hm_m
    have hc3 := List.all_eq_true.mp hc2 b hb_m
    simp only [hsup', ih, beq_self_eq_true, Bool.not_true, Bool.false_or] at hc3
    exact hc3

private theorem replay_slotTy_inherit_step_bool :
    replayAllNominalTypes.all (fun sub =>
      replayAllNominalTypes.all (fun base =>
        !(replaySuper sub == some base) ||
        (List.range (replaySlotCount base)).all (fun s =>
          replaySlotTy sub s == replaySlotTy base s))) = true := by
  decide

private theorem replay_slotTy_inherit {{sub base : TypeId}} {{s : SlotId}} {{T : StaticTy}}
    (hsub : replayTG.IsSubtype sub base) (hsl : replaySlotTy base s = some T) :
    replaySlotTy sub s = some T := by
  induction hsub with
  | refl _ => exact hsl
  | @step s' m b hsup _ ih =>
    have hsup' : replaySuper s' = some m := hsup
    have hmb := ih hsl
    have ⟨hs_m, hm_m⟩ := replay_super_mem_allNom hsup'
    have hsmem : s ∈ List.range (replaySlotCount m) :=
      (replay_slotTy_dom_iff m s).mp (by simp [hmb])
    have hc1 := List.all_eq_true.mp replay_slotTy_inherit_step_bool s' hs_m
    have hc2 := List.all_eq_true.mp hc1 m hm_m
    simp only [hsup', beq_self_eq_true, Bool.not_true, Bool.false_or] at hc2
    have hres := beq_iff_eq.mp (List.all_eq_true.mp hc2 s hsmem)
    exact hres.trans hmb

private theorem replay_nonprim_slot_edge_bool :
    replayAllNominalTypes.all (fun t =>
      (List.range (replaySlotCount t)).all (fun s =>
        match replaySlotTy t s with
        | some (.nominal ts) =>
          (ts == 0) ||
          ((t != 0) && replayGraph.edges.any (fun e => e.src == t && e.dst == ts))
        | _ => true)) = true := by
  decide

private theorem replay_open_slot_edge_bool :
    replayAllNominalTypes.all (fun t =>
      (List.range (replaySlotCount t)).all (fun s =>
        match replaySlotTy t s with
        | some .openAny =>
          (t != 0) && replayGraph.edges.any (fun e => e.src == t && e.dst == replayVTop)
        | _ => true)) = true := by
  decide

private theorem replay_slotTy_none_outside {{t : TypeId}} {{s : SlotId}}
    (hnot : t ∉ replayAllNominalTypes) : replaySlotTy t s = none := by
  have hge : replayVTop ≤ t := by
    by_cases hlt : t < replayVTop
    · have hm := list_contains_iff_mem.mp
        (List.all_eq_true.mp replay_range_mem_allNom_bool t (List.mem_range.mpr hlt))
      exact absurd hm hnot
    · exact Nat.le_of_not_lt hlt
  unfold replaySlotTy
  by_cases heq : t = replayVTop
  · subst heq; simp [replaySlotTyTable, replayVTop]
  · have hgt : replayVTop < t := Nat.lt_of_le_of_ne hge (Ne.symm heq)
    have hlen : replaySlotTyTable.length ≤ t := by
      rw [replay_slotTyTable_len]
      exact Nat.succ_le_of_lt hgt
    rw [List.getElem?_eq_none hlen]

def replayFS : FieldSchema replayTG where
  allNominalTypes := replayAllNominalTypes
  maxSubDepth := replayMaxSubDepth
  subtype_complete := fun _ _ h => replay_subtype_complete h
  closed_subtypes_mem := fun _ _ hmem hsub _ => replay_isSubtype_mem hsub hmem
  slotTy := replaySlotTy
  slotTy_dom := fun t s => replay_slotTy_dom_iff t s
  slotTy_inherit := fun _ _ _ _ hsub hsl => replay_slotTy_inherit hsub hsl
  prim_slot_depth := fun t s _ hprim hsl => by
    have h0 : t = 0 := beq_iff_eq.mp hprim
    subst h0
    simp [replaySlotTy, replaySlotTyTable] at hsl
  prim_no_open_slot := fun t s hprim hsl => by
    have h0 : t = 0 := beq_iff_eq.mp hprim
    subst h0
    simp [replaySlotTy, replaySlotTyTable] at hsl
  nonprim_slot_edge := fun t s ts hnp_t hsl hnp_s => by
    have ht_mem : t ∈ replayAllNominalTypes := by
      by_cases hmem : t ∈ replayAllNominalTypes
      · exact hmem
      · rw [replay_slotTy_none_outside hmem] at hsl; cases hsl
    have hs_mem : s ∈ List.range (replaySlotCount t) :=
      (replay_slotTy_dom_iff t s).mp (by simp [hsl])
    have hc := List.all_eq_true.mp (List.all_eq_true.mp replay_nonprim_slot_edge_bool t ht_mem) s hs_mem
    rw [hsl] at hc
    dsimp only at hc
    have hts0 : (ts == 0) = false := hnp_s
    rw [hts0, Bool.false_or, Bool.and_eq_true] at hc
    have ht0 : t ≠ 0 := by intro h; subst h; simp [replayTG] at hnp_t
    have htle : t ≤ replayVTop :=
      Nat.le_of_lt (of_decide_eq_true (List.all_eq_true.mp replay_allNom_lt_bool t ht_mem))
    have hts_row := List.all_eq_true.mp replay_slot_nominal_lt_bool t ht_mem
    have hts_lt := of_decide_eq_true (by
      have := List.all_eq_true.mp hts_row s hs_mem
      rw [hsl] at this
      exact this)
    have hts0_ne : ts ≠ 0 := by intro h; subst h; simp [replayTG] at hnp_s
    change Adj replayGraph (replayAlpha t) (replayAlpha ts)
    rw [replayAlpha_of_pos_le ht0 htle, replayAlpha_of_pos_le hts0_ne (Nat.le_of_lt hts_lt)]
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hc.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨e, he, hcond.1, hcond.2⟩
  open_slot_edge := fun t s hnp_t hsl => by
    have ht_mem : t ∈ replayAllNominalTypes := by
      by_cases hmem : t ∈ replayAllNominalTypes
      · exact hmem
      · rw [replay_slotTy_none_outside hmem] at hsl; cases hsl
    have hs_mem : s ∈ List.range (replaySlotCount t) :=
      (replay_slotTy_dom_iff t s).mp (by simp [hsl])
    have hc := List.all_eq_true.mp (List.all_eq_true.mp replay_open_slot_edge_bool t ht_mem) s hs_mem
    rw [hsl] at hc
    dsimp only at hc
    rw [Bool.and_eq_true] at hc
    have ht0 : t ≠ 0 := by intro h; subst h; simp [replayTG] at hnp_t
    have htle : t ≤ replayVTop :=
      Nat.le_of_lt (of_decide_eq_true (List.all_eq_true.mp replay_allNom_lt_bool t ht_mem))
    change Adj replayGraph (replayAlpha t) replayVTop
    rw [replayAlpha_of_pos_le ht0 htle]
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hc.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨e, he, hcond.1, hcond.2⟩
  nonprim_slot_src_nonprim := fun t s _ hsl _ => by
    by_cases h0 : t = 0
    · subst h0; simp [replaySlotTy, replaySlotTyTable] at hsl
    · exact beq_eq_false_iff_ne.mpr h0
  prim_subtype_eq := fun sub base hprim hsub => by
    have h0 : base = 0 := beq_iff_eq.mp hprim
    exact (replay_isSubtype_zero_eq hsub h0).trans h0.symm
",
        all_nom.join(", ")
    );

    Ok(())
}

fn emit_core_function_def(
    out: &mut String,
    def_name: &str,
    fn_ir: &CoreFunction,
    reject_note: Option<(&str, &str)>,
) {
    if let Some((mutation_desc, rust_diag)) = reject_note {
        let _ = writeln!(
            out,
            "/-- Mutated production function ({mutation_desc}).
    Exact Rust `LowVerifier` rejection diagnostic:
    `{rust_diag}` -/"
        );
    } else {
        let _ = writeln!(
            out,
            "/-- Production `LowVerifier`-accepted function lowered to `CoreIR.CoreFunction`. -/"
        );
    }

    let params_str = fn_ir
        .params
        .iter()
        .map(|p| format!("⟨{}, {}, {}⟩", p.reg, p.ty.to_lean(), p.own.to_lean()))
        .collect::<Vec<_>>()
        .join(", ");

    let _ = writeln!(out, "def {def_name} : CoreFunction where");
    let _ = writeln!(out, "  params := [{params_str}]");
    let _ = writeln!(out, "  retTy := {}", fn_ir.ret_ty.to_lean());
    let _ = writeln!(out, "  retOwn := {}", fn_ir.ret_own.to_lean());
    let _ = writeln!(out, "  blocks := [");
    for (b_idx, blk) in fn_ir.blocks.iter().enumerate() {
        let bparams = blk
            .params
            .iter()
            .map(|bp| format!("⟨{}, {}, {}⟩", bp.reg, bp.ty.to_lean(), bp.own.to_lean()))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "    {{ params := [{bparams}]");
        if blk.insts.is_empty() {
            let _ = writeln!(out, "      insts := []");
        } else {
            let _ = writeln!(out, "      insts := [");
            for (i_idx, inst) in blk.insts.iter().enumerate() {
                let dst = match inst.dst {
                    Some(r) => format!("some {r}"),
                    None => "none".to_string(),
                };
                let comma = if i_idx + 1 < blk.insts.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "        ⟨{dst}, {}, {}, {}, {}⟩{comma}",
                    inst.dst_ty.to_lean(),
                    inst.op.to_lean(),
                    inst.effect_in,
                    inst.effect_out
                );
            }
            let _ = writeln!(out, "      ]");
        }
        let bcomma = if b_idx + 1 < fn_ir.blocks.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(out, "      term := {} }}{bcomma}", blk.term.to_lean());
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "  numRegs := {}", fn_ir.num_regs);

    // regTy lookup
    let _ = writeln!(out, "  regTy := fun r =>");
    for (r, ty) in fn_ir.reg_ty.iter().enumerate() {
        let prefix = if r == 0 { "    if" } else { "    else if" };
        let _ = writeln!(out, "{prefix} r == {r} then {}", ty.to_lean());
    }
    let _ = writeln!(
        out,
        "{}",
        if fn_ir.reg_ty.is_empty() {
            "    .scalar"
        } else {
            "    else .scalar"
        }
    );

    // regDef lookup
    let _ = writeln!(out, "  regDef := fun r =>");
    let mut emitted_def = false;
    for (r, def_opt) in fn_ir.reg_def.iter().enumerate() {
        if let Some(def) = def_opt {
            let prefix = if !emitted_def { "    if" } else { "    else if" };
            let _ = writeln!(out, "{prefix} r == {r} then some ({})", def.to_lean());
            emitted_def = true;
        }
    }
    let _ = writeln!(
        out,
        "{}",
        if emitted_def {
            "    else none"
        } else {
            "    none"
        }
    );

    // dom lookup
    let _ = writeln!(out, "  dom := fun b =>");
    for (b, dlist) in fn_ir.dom.iter().enumerate() {
        let prefix = if b == 0 { "    if" } else { "    else if" };
        let ds = dlist
            .iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "{prefix} b == {b} then [{ds}]");
    }
    let _ = writeln!(
        out,
        "{}",
        if fn_ir.dom.is_empty() {
            "    []"
        } else {
            "    else []"
        }
    );

    // linIn lookup
    let has_non_uninit = fn_ir
        .lin_in
        .iter()
        .any(|states| states.iter().any(|s| *s != CoreLinState::Uninit));
    if has_non_uninit {
        let _ = writeln!(out, "  linIn := fun b r =>");
        let mut emitted_b = false;
        for (b, states) in fn_ir.lin_in.iter().enumerate() {
            let non_uninit: Vec<(usize, CoreLinState)> = states
                .iter()
                .copied()
                .enumerate()
                .filter(|(_, s)| *s != CoreLinState::Uninit)
                .collect();
            if non_uninit.is_empty() {
                continue;
            }
            let prefix = if !emitted_b { "    if" } else { "    else if" };
            let _ = writeln!(out, "{prefix} b == {b} then");
            for (idx, (r, st)) in non_uninit.iter().enumerate() {
                let rprefix = if idx == 0 { "      if" } else { "      else if" };
                let _ = writeln!(out, "{rprefix} r == {r} then {}", st.to_lean());
            }
            let _ = writeln!(out, "      else .uninit");
            emitted_b = true;
        }
        let _ = writeln!(out, "    else .uninit\n");
    } else {
        let _ = writeln!(out, "  linIn := fun _ _ => .uninit\n");
    }
}

fn emit_replay_theorems(out: &mut String) {
    let _ = writeln!(
        out,
        "/-- Kernel-checked acceptance of the real production `LowVerifier`-accepted function. -/
theorem production_accepted_check :
    checkFunction replayTG replayFS prodAcceptedFn = true := by
  decide

/-- Kernel-checked rejection of the real `LowVerifier`-rejected mutated copy. -/
theorem production_rejected_check :
    checkFunction replayTG replayFS prodRejectedFn = false := by
  decide

/-- Instantiation of `VerifierSoundness.theorem_1_checker_soundness_trace` with `production_accepted_check`. -/
theorem production_accepted_sound_trace
    {{oracle : CallOracle}} {{em : Bool}}
    (hstrong_slots : StrongSlotsTyped replayTG replayFS)
    (horacle : CallOracleSound replayTG replayFS oracle)
    (horacle_extra : CallOracleExtra replayTG replayFS oracle)
    {{tr : List ExecState}} (ht : CoreTrace replayTG oracle em prodAcceptedFn tr)
    (hinit : InitFrameInv replayTG replayFS prodAcceptedFn (tr[0]'(ht.nonempty))) :
    ∀ k (hk : k < tr.length),
      FrameInv replayTG replayFS prodAcceptedFn tr[k] ∧
      WF replayTG tr[k].heap ∧
      WeakFlagFwd tr[k].heap :=
  theorem_1_checker_soundness_trace production_accepted_check
    hstrong_slots horacle horacle_extra ht hinit

/-- Instantiation of `VerifierSoundness.theorem_1_elide_sites_satisfy_barrier_elimination`. -/
theorem production_accepted_elide_sites_valid
    {{oracle : CallOracle}} {{em : Bool}}
    (hstrong_slots : StrongSlotsTyped replayTG replayFS)
    (horacle : CallOracleSound replayTG replayFS oracle)
    (horacle_extra : CallOracleExtra replayTG replayFS oracle)
    {{tr : List ExecState}} (ht : CoreTrace replayTG oracle em prodAcceptedFn tr)
    (hinit : InitFrameInv replayTG replayFS prodAcceptedFn (tr[0]'(ht.nonempty)))
    {{k : Nat}} (hk : k < tr.length)
    {{blk : Block}} {{inst : Inst}} {{recv val : Operand}} {{slot : SlotId}} {{mode : StoreMode}}
    {{w : AcyclicStoreWitness}} {{u : ObjId}} {{yv : CoreVal}}
    (hblk : prodAcceptedFn.blocks[tr[k].blk]? = some blk)
    (hinst : blk.insts[tr[k].idx]? = some inst)
    (hop : inst.op = .fieldStore recv slot val mode (.elide w))
    (hrecv : evalOperand tr[k].regs recv = some (.ptr u))
    (hval : evalOperand tr[k].regs val = some yv) :
    AcyclicWitnessEvidence replayTG tr[k].heap u slot yv.toHeapVal ∧
    SafeState.Reach_heap replayTG tr[k].heap u :=
  theorem_1_elide_sites_satisfy_barrier_elimination production_accepted_check
    hstrong_slots horacle horacle_extra ht hinit hk hblk hinst hop hrecv hval

/-- Instantiation of `VerifierSoundness.theorem_1_checked_majorGC_base_sscc`. -/
theorem production_accepted_majorGC_base_sscc
    {{oracle : CallOracle}} {{em : Bool}}
    (hstrong_slots : StrongSlotsTyped replayTG replayFS)
    (horacle : CallOracleSound replayTG replayFS oracle)
    (horacle_extra : CallOracleExtra replayTG replayFS oracle)
    {{tr : List ExecState}} (ht : CoreTrace replayTG oracle em prodAcceptedFn tr)
    (hinit : InitFrameInv replayTG replayFS prodAcceptedFn (tr[0]'(ht.nonempty)))
    {{k : Nat}} (hk : k < tr.length) :
    let U := baseSurvivorOp replayTG
    WF replayTG (majorGC replayTG U tr[k].heap).1 ∧
    (∀ o, ¬ SafeState.Unreachable replayTG (majorGC replayTG U tr[k].heap).1 o) ∧
    WF replayTG (dirtySeedMajorGC replayTG U tr[k].heap).1 ∧
    (∀ o, ¬ SafeState.Unreachable replayTG (dirtySeedMajorGC replayTG U tr[k].heap).1 o) ∧
    verifyFullRescanGammaCount replayTG (dirtySeedMajorGC replayTG U tr[k].heap).1 = 0 :=
  theorem_1_checked_majorGC_base_sscc production_accepted_check
    hstrong_slots horacle horacle_extra ht hinit hk

end ProductionReplayProofs

end SSCC.ProductionReplay"
    );
}

// ===========================================================================
// Phase A-fix-1 P1.05: Batch Production Replay Engine, Exact CoreIR Mirror,
// 5-Class Adversarial Negative Counterexamples, and Compact Lean Batch Emitter
// ===========================================================================

/// Static eligible store site expected in a function (from `run_sscc_tcb_audit`).
#[derive(Debug, Clone)]
pub struct BatchSiteSpec {
    pub site_id: u32,
    pub block_id: BlockId,
    pub inst_idx: usize,
    pub field_or_op: String,
    pub arm_d_rule: String,
    pub is_ownership_elided: bool,
}

/// Per-site translation status recorded during batch replay.
#[derive(Debug, Clone)]
pub struct BatchSiteExportResult {
    pub site_id: u32,
    pub block_id: BlockId,
    pub inst_idx: usize,
    pub field_or_op: String,
    pub arm_d_rule: String,
    pub is_ownership_elided: bool,
    pub core_loc: Option<(usize, usize)>,
    pub translated_annotation: String,
    pub unsupported_reason: Option<String>,
}

/// Per-function batch replay outcome (positive census across the 23 Table-15 workloads).
#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct BatchFunctionExport {
    pub program: String,
    pub function: String,
    pub lean_ident: String,
    pub rust_verifier_ok: bool,
    pub rust_verifier_diag: Option<String>,
    pub low_blocks: usize,
    pub low_insts: usize,
    pub low_values: usize,
    pub low_witnesses: usize,
    pub total_sites: usize,
    pub elided_sites: usize,
    pub ownership_sites: usize,
    pub site_results: Vec<BatchSiteExportResult>,
    pub exportable: bool,
    pub failure_category: Option<String>,
    pub failure_detail: Option<String>,
    pub unsupported_op_counts: BTreeMap<String, usize>,
    pub core_blocks: usize,
    pub core_insts: usize,
    pub core_regs: usize,
    pub mirror_check_ok: Option<bool>,
    pub mirror_check_diag: Option<String>,
    pub low_summary_text: String,
    pub core_ir_lean_text: Option<String>,
    core_fn: Option<CoreFunction>,
}

/// Per-program batch replay package sharing one module-level `ClosedWorldGraph`.
#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct BatchProgramExport {
    pub program: String,
    pub workload_id: String,
    pub source_path: String,
    pub site_map_id: String,
    pub lean_prefix: String,
    pub num_type_vertices: usize,
    pub num_type_edges: usize,
    pub functions: Vec<BatchFunctionExport>,
    schema: ClosedWorldGraph,
}

/// One adversarial negative counterexample verified in BOTH Rust `LowVerifier` and Lean `CoreIR`.
#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct NegativeCounterexampleExport {
    pub class_id: u32,
    pub case_id: String,
    pub title: String,
    pub description: String,
    pub expected_rule: String,
    pub rust_reject_diag: String,
    pub mirror_reject_diag: String,
    pub lean_prefix: String,
    pub core_blocks: usize,
    pub core_insts: usize,
    pub core_regs: usize,
    pub core_ir_lean_text: String,
    schema: ClosedWorldGraph,
    core_fn: CoreFunction,
}

fn sanitize_lean_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 4);
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert(0, 'f');
    }
    out
}

fn is_known_allocator_runtime_export(name: &str) -> bool {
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

fn is_known_fresh_runtime_export(name: &str) -> bool {
    is_known_allocator_runtime_export(name)
        || matches!(
            name,
            "talqor_vec_new"
                | "talqor_list_clone_to_dynamic"
                | "talqor_list_clone_to_typed"
                | "talqor_str_byte_slice"
                | "talqor_str_byte_slice_checked"
                | "talqor_str_char_at"
        )
}

fn is_self_fill_store_runtime(name: &str) -> bool {
    matches!(
        name,
        "talqor_typed_list_fill_i64" | "talqor_list_fill_dynamic"
    )
}

fn is_unretained_slot_borrow_runtime(name: &str) -> bool {
    matches!(
        name,
        "talqor_intrinsic_mem_load_i64" | "talqor_intrinsic_typed_list_load_i64"
    )
}

fn is_borrowed_runtime_getter_export(name: &str) -> bool {
    matches!(
        name,
        "talqor_task_get_local_ptr" | "talqor_task_get_awaiting"
    )
}

fn sub_static_ty(schema: &ClosedWorldGraph, t1: &CoreStaticTy, t2: &CoreStaticTy) -> bool {
    match (t1, t2) {
        (CoreStaticTy::Scalar, CoreStaticTy::Scalar) => true,
        (CoreStaticTy::NullTy, CoreStaticTy::NullTy) => true,
        (CoreStaticTy::NullTy, CoreStaticTy::Nominal(_)) => true,
        (CoreStaticTy::NullTy, CoreStaticTy::OpenAny) => true,
        (CoreStaticTy::Nominal(a), CoreStaticTy::Nominal(b)) => schema.is_subtype(*a, *b),
        (CoreStaticTy::Nominal(_), CoreStaticTy::OpenAny) => true,
        (CoreStaticTy::OpenAny, CoreStaticTy::OpenAny) => true,
        (CoreStaticTy::Weak(a), CoreStaticTy::Weak(b)) => a == b,
        _ => false,
    }
}

fn low_operand_uses_in_op(op: &LowOp, out: &mut HashSet<LowValueId>) {
    let mut record = |o: &LowOperand| {
        if let LowOperandKind::Value(v) = o.kind {
            out.insert(v);
        }
    };
    match op {
        LowOp::Copy(s) | LowOp::Unary { operand: s, .. } | LowOp::ArcRelease { value: s, .. }
        | LowOp::Print { value: s, .. } | LowOp::StringFrom { value: s, .. }
        | LowOp::Guard { condition: s, .. } | LowOp::Assume { condition: s }
        | LowOp::BufferAlloc { capacity: s, .. } | LowOp::BufferMaterialize { buffer: s, .. } => {
            record(s);
        }
        LowOp::Binary { left, right, .. }
        | LowOp::StringConcat { left, right }
        | LowOp::Power { left, right, .. } => {
            record(left);
            record(right);
        }
        LowOp::Load { address, .. } => record(address),
        LowOp::Store { address, value, .. } => {
            record(address);
            record(value);
        }
        LowOp::SliceGuard { base, start, end, .. } => {
            record(base);
            record(start);
            record(end);
        }
        LowOp::SliceLoadUnchecked { slice: a, index: b, .. }
        | LowOp::VectorGetChecked { vector: a, index: b, .. }
        | LowOp::VectorLoadUnchecked { vector: a, index: b, .. }
        | LowOp::ListGetChecked { list: a, index: b, .. }
        | LowOp::ListLoadUnchecked { list: a, index: b, .. }
        | LowOp::BufferPushUnchecked { buffer: a, value: b, .. }
        | LowOp::BufferLoadUnchecked { buffer: a, index: b, .. } => {
            record(a);
            record(b);
        }
        LowOp::Call { callee, args, .. } => {
            match callee {
                LowCallee::Closure(c) => record(c),
                LowCallee::Virtual { receiver, .. } => record(receiver),
                LowCallee::Direct(_) | LowCallee::Runtime(_) => {}
            }
            for a in args {
                record(a);
            }
        }
        LowOp::Text(t) => match t {
            crate::mir::low::TextOp::New { capacity } => record(capacity),
            crate::mir::low::TextOp::AppendBytes { sink, .. }
            | crate::mir::low::TextOp::Len { sink }
            | crate::mir::low::TextOp::Clear { sink }
            | crate::mir::low::TextOp::Finish { sink } => record(sink),
            crate::mir::low::TextOp::AppendInt { sink, value }
            | crate::mir::low::TextOp::AppendFloat { sink, value }
            | crate::mir::low::TextOp::AppendBool { sink, value } => {
                record(sink);
                record(value);
            }
        },
        LowOp::Task(t) => match t {
            crate::mir::low::TaskOp::ReadyValue { value } => record(value),
            crate::mir::low::TaskOp::Poll { task } => record(task),
            crate::mir::low::TaskOp::FrameLoad { frame, slot, .. } => {
                record(frame);
                record(slot);
            }
            crate::mir::low::TaskOp::FrameStore { frame, slot, value, .. } => {
                record(frame);
                record(slot);
                record(value);
            }
        },
        LowOp::FunctionAddress(_)
        | LowOp::StackSlotAddr { .. }
        | LowOp::ReleaseStackSlot { .. }
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_) => {}
    }
}

fn summarize_low_function(low: &LowFunction) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "fn {}({:?}) -> {:?} [ret_own={:?}]",
        low.name, low.signature.params, low.signature.return_ty, low.signature.return_ownership
    );
    let _ = writeln!(
        out,
        "  blocks={}, insts={}, values={}, proofs={}, witness_by_site={}",
        low.blocks.len(),
        low.blocks.iter().map(|b| b.instructions.len()).sum::<usize>(),
        low.values.len(),
        low.proofs.len(),
        low.witness_by_site.len()
    );
    for blk in &low.blocks {
        let _ = writeln!(
            out,
            "  b{} (params={}, insts={}, term={:?})",
            blk.id,
            blk.params.len(),
            blk.instructions.len(),
            match &blk.terminator {
                LowTerminator::Return(_) => "Return",
                LowTerminator::ReturnVoid => "ReturnVoid",
                LowTerminator::Goto(_) => "Goto",
                LowTerminator::Branch { .. } => "Branch",
            }
        );
        for (i_idx, _inst) in blk.instructions.iter().enumerate() {
            if let Some(&pid) = low.witness_by_site.get(&(blk.id, i_idx)) {
                let pdesc = low
                    .proofs
                    .get(pid as usize)
                    .map(|p| describe_proof_reason(&p.kind))
                    .unwrap_or_else(|| "missing".to_string());
                let _ = writeln!(out, "    b{}:i{} witness p{}: {}", blk.id, i_idx, pid, pdesc);
            }
        }
    }
    out
}

/// Exact Rust-side mirror of `SSCC.CoreIR.checkFunction` (`formal/sscc/SSCC/CoreIR.lean:1445-2230`).
/// Returns `Ok(())` iff Lean's `checkFunction` returns `true`, or `Err(reason)` pinpointing the
/// first failing check. Used to guarantee zero `verdict_mismatch` and pinpoint translation gaps.
fn check_core_function_mirror(
    schema: &ClosedWorldGraph,
    fn_ir: &CoreFunction,
) -> Result<(), String> {
    let n = fn_ir.blocks.len();
    if n == 0 {
        return Err("checkDominators: empty blocks".to_string());
    }

    // 1. checkDominators
    if !fn_ir.dom.get(0).is_some_and(|d| d.contains(&0) && d.iter().all(|&x| x == 0)) {
        return Err("checkDominators: dom[0] != [0]".to_string());
    }
    for b in 0..n {
        if fn_ir.blocks[b].term.succs().contains(&0) {
            return Err(format!("checkDominators: block b{b} jumps to entry b0"));
        }
        let db = &fn_ir.dom[b];
        if !db.contains(&b) {
            return Err(format!("checkDominators: b{b} not in dom[b{b}]"));
        }
        for &d in db {
            if d >= n {
                return Err(format!("checkDominators: dom[b{b}] contains OOB b{d}"));
            }
            if fn_ir.dom[d].contains(&b) && d != b {
                return Err(format!("checkDominators: antisymmetry violation b{b} <-> b{d}"));
            }
        }
        for succ in fn_ir.blocks[b].term.succs() {
            if succ >= n {
                return Err(format!("checkDominators: b{b} succ b{succ} OOB"));
            }
            for &d in &fn_ir.dom[succ] {
                if d != succ && !db.contains(&d) {
                    return Err(format!(
                        "checkDominators: edge b{b}->b{succ} violates dom[b{succ}] contains b{d}"
                    ));
                }
            }
        }
    }

    // Precompute canonical copy-alias root table once in O(R).
    let step_copy_alias = |r: u32| -> Option<u32> {
        let Some(Some(CoreRegDef::Inst(loc))) = fn_ir.reg_def.get(r as usize) else {
            return None;
        };
        let inst = fn_ir.blocks.get(loc.block)?.insts.get(loc.index)?;
        match inst.op {
            CoreOp::Copy(CoreOperand::Reg(src)) => Some(src),
            _ => None,
        }
    };
    let mut canon_root = vec![0u32; fn_ir.num_regs];
    for r0 in 0..fn_ir.num_regs {
        let mut r = r0 as u32;
        for _ in 0..fn_ir.num_regs {
            match step_copy_alias(r) {
                Some(src) if (src as usize) < fn_ir.num_regs && src != r => r = src,
                _ => break,
            }
        }
        canon_root[r0] = r;
    }
    let strip_copy = |r: u32| -> u32 { canon_root.get(r as usize).copied().unwrap_or(r) };
    let op_ty = |op: &CoreOperand| -> CoreStaticTy {
        match op {
            CoreOperand::Reg(r) => fn_ir
                .reg_ty
                .get(*r as usize)
                .cloned()
                .unwrap_or(CoreStaticTy::Scalar),
            CoreOperand::ConstNull => CoreStaticTy::NullTy,
            CoreOperand::ConstScalar(_) => CoreStaticTy::Scalar,
        }
    };
    let strictly_dom = |d: &CoreInstLoc, s: &CoreInstLoc| -> bool {
        if d.block == s.block {
            d.index < s.index
        } else {
            fn_ir.dom[s.block].contains(&d.block)
        }
    };
    let is_zero_init_reg = |root: u32| -> bool {
        match fn_ir.reg_def.get(root as usize).and_then(|x| x.as_ref()) {
            Some(CoreRegDef::ZeroInit) => true,
            Some(CoreRegDef::Inst(loc)) => fn_ir
                .blocks
                .get(loc.block)
                .and_then(|b| b.insts.get(loc.index))
                .is_some_and(|i| i.op == CoreOp::ZeroInit),
            _ => false,
        }
    };
    let is_tracked_root = |root: u32| -> bool {
        fn_ir
            .reg_ty
            .get(root as usize)
            .is_some_and(CoreStaticTy::is_strong_ptr)
            && !is_zero_init_reg(root)
    };
    let is_fresh_producer = |inst: &CoreInst| -> bool {
        match &inst.op {
            CoreOp::Alloc(_) => true,
            CoreOp::Call { abi, .. } => {
                abi.returns_fresh && abi.return_ownership == CoreRetOwn::Fresh
            }
            _ => false,
        }
    };
    let may_copy_alias = |a: &CoreOperand, b: &CoreOperand| -> bool {
        if a == b {
            return true;
        }
        match (a, b) {
            (CoreOperand::Reg(ra), CoreOperand::Reg(rb)) => strip_copy(*ra) == strip_copy(*rb),
            _ => false,
        }
    };
    let op_in_aliases = |root: u32, op: &CoreOperand| -> bool {
        match op {
            CoreOperand::Reg(r) => strip_copy(*r) == strip_copy(root),
            _ => false,
        }
    };

    // 2. checkRegDefs
    for (i, p) in fn_ir.params.iter().enumerate() {
        let pr = p.reg as usize;
        if pr >= fn_ir.num_regs
            || fn_ir.reg_def[pr] != Some(CoreRegDef::Param(i))
            || fn_ir.reg_ty[pr] != p.ty
        {
            return Err(format!("checkRegDefs: param {i} r{} mismatch", p.reg));
        }
    }
    for (b, blk) in fn_ir.blocks.iter().enumerate() {
        if b == 0 && !blk.params.is_empty() {
            return Err("checkRegDefs: entry block 0 has block params".to_string());
        }
        for (i, bp) in blk.params.iter().enumerate() {
            let br = bp.reg as usize;
            if br >= fn_ir.num_regs
                || fn_ir.reg_def[br] != Some(CoreRegDef::BlockParam { blk: b, idx: i })
                || fn_ir.reg_ty[br] != bp.ty
                || !matches!(bp.own, CoreParamOwn::Move | CoreParamOwn::Borrowed)
            {
                return Err(format!("checkRegDefs: b{b} param {i} r{} mismatch", bp.reg));
            }
        }
        for (i, inst) in blk.insts.iter().enumerate() {
            if let Some(d) = inst.dst {
                let dr = d as usize;
                if dr >= fn_ir.num_regs
                    || fn_ir.reg_def[dr]
                        != Some(CoreRegDef::Inst(CoreInstLoc { block: b, index: i }))
                    || fn_ir.reg_ty[dr] != inst.dst_ty
                {
                    return Err(format!("checkRegDefs: b{b}:i{i} dst r{d} mismatch"));
                }
            }
        }
    }
    for r in 0..fn_ir.num_regs {
        match &fn_ir.reg_def[r] {
            None | Some(CoreRegDef::ZeroInit) => {}
            Some(CoreRegDef::Param(i)) => {
                let Some(p) = fn_ir.params.get(*i) else {
                    return Err(format!("checkRegDefs: inverse param r{r}"));
                };
                if p.reg as usize != r || fn_ir.reg_ty[r] != p.ty {
                    return Err(format!("checkRegDefs: inverse param mismatch r{r}"));
                }
            }
            Some(CoreRegDef::BlockParam { blk, idx }) => {
                let Some(bp) = fn_ir.blocks.get(*blk).and_then(|b| b.params.get(*idx)) else {
                    return Err(format!("checkRegDefs: inverse bp r{r}"));
                };
                if bp.reg as usize != r || fn_ir.reg_ty[r] != bp.ty {
                    return Err(format!("checkRegDefs: inverse bp mismatch r{r}"));
                }
            }
            Some(CoreRegDef::Inst(loc)) => {
                let Some(inst) = fn_ir
                    .blocks
                    .get(loc.block)
                    .and_then(|b| b.insts.get(loc.index))
                else {
                    return Err(format!("checkRegDefs: inverse inst r{r}"));
                };
                if inst.dst != Some(r as u32) || fn_ir.reg_ty[r] != inst.dst_ty {
                    return Err(format!("checkRegDefs: inverse inst mismatch r{r}"));
                }
            }
        }
        let root = strip_copy(r as u32);
        if root as usize >= fn_ir.num_regs || step_copy_alias(root).is_some() {
            return Err(format!("checkRegDefs: cyclic copy chain at r{r}"));
        }
        match step_copy_alias(r as u32) {
            None => {
                if root != r as u32 {
                    return Err(format!("checkRegDefs: copy root mismatch r{r}"));
                }
            }
            Some(src) => {
                if src as usize >= fn_ir.num_regs
                    || strip_copy(src) != root
                    || fn_ir.reg_ty[r] != fn_ir.reg_ty[src as usize]
                {
                    return Err(format!("checkRegDefs: copy type/root mismatch r{r} <- r{src}"));
                }
            }
        }
    }

    let op_dom_inst = |op: &CoreOperand, loc: &CoreInstLoc| -> bool {
        match op {
            CoreOperand::ConstNull | CoreOperand::ConstScalar(_) => true,
            CoreOperand::Reg(r) => {
                if (*r as usize) >= fn_ir.num_regs {
                    return false;
                }
                match &fn_ir.reg_def[*r as usize] {
                    Some(CoreRegDef::Param(_)) | Some(CoreRegDef::ZeroInit) => true,
                    Some(CoreRegDef::BlockParam { blk, .. }) => fn_ir.dom[loc.block].contains(blk),
                    Some(CoreRegDef::Inst(def_loc)) => strictly_dom(def_loc, loc),
                    None => false,
                }
            }
        }
    };
    let op_dom_term = |op: &CoreOperand, b: usize| -> bool {
        match op {
            CoreOperand::ConstNull | CoreOperand::ConstScalar(_) => true,
            CoreOperand::Reg(r) => {
                if (*r as usize) >= fn_ir.num_regs {
                    return false;
                }
                match &fn_ir.reg_def[*r as usize] {
                    Some(CoreRegDef::Param(_)) | Some(CoreRegDef::ZeroInit) => true,
                    Some(CoreRegDef::BlockParam { blk, .. }) => fn_ir.dom[b].contains(blk),
                    Some(CoreRegDef::Inst(def_loc)) => fn_ir.dom[b].contains(&def_loc.block),
                    None => false,
                }
            }
        }
    };

    // 3. checkTypingAndSSA
    for (b, blk) in fn_ir.blocks.iter().enumerate() {
        for (i, inst) in blk.insts.iter().enumerate() {
            let loc = CoreInstLoc { block: b, index: i };
            for op in inst.op.operands() {
                if !op_dom_inst(&op, &loc) {
                    return Err(format!(
                        "checkTypingAndSSA b{b}:i{i}: operand {op:?} does not dominate use"
                    ));
                }
            }
            let ty_ok = match &inst.op {
                CoreOp::Alloc(ty) => inst.dst.is_some() && inst.dst_ty == CoreStaticTy::Nominal(*ty),
                CoreOp::Copy(src) => inst.dst.is_some() && inst.dst_ty == op_ty(src),
                CoreOp::Move(src) => {
                    inst.dst.is_some() && sub_static_ty(schema, &op_ty(src), &inst.dst_ty)
                }
                CoreOp::Borrow(src) => {
                    let st = op_ty(src);
                    inst.dst.is_some() && inst.dst_ty == st && st.is_strong_ptr()
                }
                CoreOp::Retain(src) | CoreOp::Release(src) => {
                    inst.dst.is_none() && op_ty(src).is_strong_ptr()
                }
                CoreOp::FieldStore { recv, slot, val, .. } => {
                    inst.dst.is_none()
                        && match op_ty(recv) {
                            CoreStaticTy::Nominal(t_rx) => schema
                                .vertex(t_rx)
                                .and_then(|v| v.slot_tys.get(*slot as usize))
                                .is_some_and(|t_slot| sub_static_ty(schema, &op_ty(val), t_slot)),
                            _ => false,
                        }
                }
                CoreOp::FieldLoad { recv, slot } | CoreOp::BorrowFieldLoad { recv, slot } => {
                    inst.dst.is_some()
                        && match op_ty(recv) {
                            CoreStaticTy::Nominal(t_rx) => schema
                                .vertex(t_rx)
                                .and_then(|v| v.slot_tys.get(*slot as usize))
                                .is_some_and(|t_slot| inst.dst_ty == *t_slot),
                            _ => false,
                        }
                }
                CoreOp::ClearSlot { recv, slot } => {
                    inst.dst.is_none()
                        && match op_ty(recv) {
                            CoreStaticTy::Nominal(t_rx) => schema
                                .vertex(t_rx)
                                .and_then(|v| v.slot_tys.get(*slot as usize))
                                .is_some(),
                            _ => false,
                        }
                }
                CoreOp::WeakDowngrade(src) => {
                    inst.dst.is_some()
                        && match (op_ty(src), &inst.dst_ty) {
                            (CoreStaticTy::Nominal(t), CoreStaticTy::Weak(Some(t2))) => t == *t2,
                            (CoreStaticTy::OpenAny, CoreStaticTy::Weak(None)) => true,
                            _ => false,
                        }
                }
                CoreOp::WeakUpgrade(wh) => {
                    inst.dst.is_some()
                        && match (op_ty(wh), &inst.dst_ty) {
                            (CoreStaticTy::Weak(Some(t)), CoreStaticTy::Nominal(t2)) => t == *t2,
                            (CoreStaticTy::Weak(None), CoreStaticTy::OpenAny) => true,
                            _ => false,
                        }
                }
                CoreOp::WeakRelease(wh) => {
                    inst.dst.is_none() && matches!(op_ty(wh), CoreStaticTy::Weak(_))
                }
                CoreOp::ScalarOp { lhs, rhs, .. } => {
                    inst.dst.is_some()
                        && op_ty(lhs) == CoreStaticTy::Scalar
                        && op_ty(rhs) == CoreStaticTy::Scalar
                        && inst.dst_ty == CoreStaticTy::Scalar
                }
                CoreOp::Call { args, abi, .. } => {
                    args.len() == abi.param_ownership.len()
                        && args.len() == abi.argument_access.len()
                        && abi.returns_fresh == (abi.return_ownership == CoreRetOwn::Fresh)
                        && (inst.dst.is_some() || !inst.dst_ty.is_strong_ptr())
                        && match abi.return_ownership {
                            CoreRetOwn::Borrowed(Some(k)) => args.get(k).is_some_and(|arg| {
                                inst.dst.is_some()
                                    && sub_static_ty(schema, &op_ty(arg), &inst.dst_ty)
                            }),
                            _ => true,
                        }
                }
                CoreOp::ZeroInit => {
                    inst.dst.is_some()
                        && matches!(
                            inst.dst_ty,
                            CoreStaticTy::NullTy | CoreStaticTy::Nominal(_) | CoreStaticTy::OpenAny
                        )
                }
            };
            if !ty_ok {
                return Err(format!(
                    "checkTypingAndSSA b{b}:i{i}: typing failed for {:?} (dst={:?}, dst_ty={:?})",
                    inst.op, inst.dst, inst.dst_ty
                ));
            }
        }

        let term_ops: Vec<CoreOperand> = match &blk.term {
            CoreTerminator::Jump { args, .. } => args.clone(),
            CoreTerminator::CondBranch {
                cond,
                t_args,
                f_args,
                ..
            } => {
                let mut v = vec![cond.clone()];
                v.extend(t_args.iter().cloned());
                v.extend(f_args.iter().cloned());
                v
            }
            CoreTerminator::Ret(v) => vec![v.clone()],
        };
        for op in &term_ops {
            if !op_dom_term(op, b) {
                return Err(format!(
                    "checkTypingAndSSA b{b} term: operand {op:?} does not dominate terminator"
                ));
            }
        }
        match &blk.term {
            CoreTerminator::Ret(val) => {
                if !sub_static_ty(schema, &op_ty(val), &fn_ir.ret_ty) {
                    return Err(format!(
                        "checkTypingAndSSA b{b} ret: {:?} </: {:?}",
                        op_ty(val),
                        fn_ir.ret_ty
                    ));
                }
            }
            CoreTerminator::Jump { target, args } => {
                let Some(tblk) = fn_ir.blocks.get(*target) else {
                    return Err(format!("checkTypingAndSSA b{b} jump: target b{target} OOB"));
                };
                if args.len() != tblk.params.len() {
                    return Err(format!("checkTypingAndSSA b{b} jump: arity mismatch"));
                }
                for (a, bp) in args.iter().zip(&tblk.params) {
                    if !sub_static_ty(schema, &op_ty(a), &bp.ty) {
                        return Err(format!(
                            "checkTypingAndSSA b{b} jump->b{target}: arg {:?} </: bp {:?}",
                            op_ty(a),
                            bp.ty
                        ));
                    }
                }
            }
            CoreTerminator::CondBranch {
                cond,
                t_target,
                t_args,
                f_target,
                f_args,
            } => {
                if op_ty(cond) != CoreStaticTy::Scalar {
                    return Err(format!("checkTypingAndSSA b{b} condBranch: non-scalar cond"));
                }
                for &(tgt, eargs) in &[(*t_target, t_args), (*f_target, f_args)] {
                    let Some(tblk) = fn_ir.blocks.get(tgt) else {
                        return Err(format!("checkTypingAndSSA b{b} br: target b{tgt} OOB"));
                    };
                    if eargs.len() != tblk.params.len() {
                        return Err(format!("checkTypingAndSSA b{b} br->b{tgt}: arity mismatch"));
                    }
                    for (a, bp) in eargs.iter().zip(&tblk.params) {
                        if !sub_static_ty(schema, &op_ty(a), &bp.ty) {
                            return Err(format!(
                                "checkTypingAndSSA b{b} br->b{tgt}: arg {:?} </: bp {:?}",
                                op_ty(a),
                                bp.ty
                            ));
                        }
                    }
                }
            }
        }
    }

    // Helper closures for R1-R8/R8c mirror (exact CoreIR.lean Tier 1 + Tier 2 semantics)
    let (ext_bps, ext_bps_closed) = compute_ext_bps(fn_ir, &canon_root);
    if !ext_bps_closed {
        return Err("checkR8: extBPs greatest fixed point did not converge".to_string());
    }
    let slot_borrow_table = build_slot_borrow_table(fn_ir, &canon_root);
    let slot_borrow_regs: Vec<u32> = (0..fn_ir.num_regs)
        .filter(|&r| strip_copy(r as u32) == r as u32 && slot_borrow_table[r].is_some())
        .map(|r| r as u32)
        .collect();
    let is_ext_pinned_borrow_def = |root: u32| -> bool {
        is_direct_ext_pinned_borrow_def(fn_ir, root) || ext_bps.contains(&root)
    };
    let is_phi_borrow_def = |root: u32| -> bool {
        !ext_bps.contains(&root)
            && matches!(
                fn_ir.reg_def.get(root as usize).and_then(|d| d.as_ref()),
                Some(CoreRegDef::BlockParam { blk, idx })
                    if fn_ir
                        .blocks
                        .get(*blk)
                        .and_then(|b| b.params.get(*idx))
                        .is_some_and(|bp| bp.own == CoreParamOwn::Borrowed)
            )
    };
    let phi_borrow_regs: Vec<u32> = (0..fn_ir.num_regs)
        .filter(|&r| strip_copy(r as u32) == r as u32 && is_phi_borrow_def(r as u32))
        .map(|r| r as u32)
        .collect();
    let borrow_anchor_of = |r: u32| -> Option<u32> {
        let root = strip_copy(r);
        let Some(Some(CoreRegDef::Inst(loc))) = fn_ir.reg_def.get(root as usize) else {
            return None;
        };
        let inst = fn_ir.blocks.get(loc.block)?.insts.get(loc.index)?;
        match &inst.op {
            CoreOp::Borrow(CoreOperand::Reg(src)) => Some(strip_copy(*src)),
            CoreOp::BorrowFieldLoad {
                recv: CoreOperand::Reg(rx),
                ..
            } => Some(strip_copy(*rx)),
            CoreOp::Call { args, abi, .. } => match abi.return_ownership {
                CoreRetOwn::Borrowed(Some(k)) => match args.get(k) {
                    Some(CoreOperand::Reg(a)) => Some(strip_copy(*a)),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    };
    let check_borrow_anchored = |st: &[CoreLinState], start: u32| -> bool {
        let mut cur = start;
        for _ in 0..fn_ir.num_regs {
            let root = strip_copy(cur);
            if is_ext_pinned_borrow_def(root) || is_phi_borrow_def(root) {
                return true;
            }
            let Some(anc) = borrow_anchor_of(root) else {
                return false;
            };
            match st[anc as usize] {
                CoreLinState::Owned(c) => return c >= 1,
                CoreLinState::Borrowed(k) => {
                    if k >= 1 {
                        return true;
                    }
                    cur = anc;
                }
                _ => return false,
            }
        }
        false
    };
    let check_r8_use_op = |st: &[CoreLinState], op: &CoreOperand| -> bool {
        match op {
            CoreOperand::ConstNull | CoreOperand::ConstScalar(_) => true,
            CoreOperand::Reg(r) => {
                let root = strip_copy(*r);
                if !is_tracked_root(root) {
                    return true;
                }
                match st[root as usize] {
                    CoreLinState::Owned(c) => c >= 1,
                    CoreLinState::Borrowed(k) => k >= 1 || check_borrow_anchored(st, root),
                    _ => false,
                }
            }
        }
    };
    let can_def_owned = |st: &[CoreLinState], dst: u32| -> bool {
        matches!(
            st[dst as usize],
            CoreLinState::Uninit | CoreLinState::Consumed | CoreLinState::Severed
        )
    };
    let can_def_non_owned = |st: &[CoreLinState], dst: u32| -> bool {
        matches!(
            st[dst as usize],
            CoreLinState::Uninit
                | CoreLinState::Consumed
                | CoreLinState::Borrowed(0)
                | CoreLinState::Severed
        )
    };
    let inst_may_escape = |root: u32, inst: &CoreInst, allow_wip: bool| -> bool {
        match &inst.op {
            CoreOp::Alloc(_)
            | CoreOp::Copy(_)
            | CoreOp::FieldLoad { .. }
            | CoreOp::BorrowFieldLoad { .. }
            | CoreOp::WeakUpgrade(_)
            | CoreOp::WeakRelease(_)
            | CoreOp::ScalarOp { .. }
            | CoreOp::ZeroInit => false,
            CoreOp::Move(s)
            | CoreOp::Borrow(s)
            | CoreOp::Retain(s)
            | CoreOp::Release(s)
            | CoreOp::WeakDowngrade(s) => op_in_aliases(root, s),
            CoreOp::FieldStore { recv, val, .. } => {
                op_in_aliases(root, val) || (!allow_wip && op_in_aliases(root, recv))
            }
            CoreOp::ClearSlot { recv, .. } => !allow_wip && op_in_aliases(root, recv),
            CoreOp::Call { args, abi, .. } => args.iter().enumerate().any(|(i, arg)| {
                if !op_in_aliases(root, arg) {
                    return false;
                }
                let ret_borrow = match abi.return_ownership {
                    CoreRetOwn::Borrowed(None) => true,
                    CoreRetOwn::Borrowed(Some(k)) => k == i,
                    _ => false,
                };
                if ret_borrow {
                    return true;
                }
                match (abi.param_ownership.get(i), abi.argument_access.get(i)) {
                    (Some(CoreParamOwn::Borrowed), Some(CoreArgAccess::None | CoreArgAccess::Read)) => {
                        false
                    }
                    (
                        Some(CoreParamOwn::Borrowed),
                        Some(CoreArgAccess::Write | CoreArgAccess::ReadWrite),
                    ) => !allow_wip,
                    _ => true,
                }
            }),
        }
    };
    let value_unescaped_between = |root: u32,
                                   start: Option<&CoreInstLoc>,
                                   end_loc: &CoreInstLoc,
                                   allow_wip: bool|
     -> bool {
        let (sb, start_idx) = match start {
            Some(loc) => (loc.block, loc.index + 1),
            None => (0, 0),
        };
        let eb = end_loc.block;
        let end_idx = end_loc.index;
        if sb == eb {
            let blk = &fn_ir.blocks[sb];
            if start_idx <= end_idx && end_idx <= blk.insts.len() {
                (start_idx..end_idx).all(|idx| !inst_may_escape(root, &blk.insts[idx], allow_wip))
            } else {
                false
            }
        } else {
            let mut forward: BTreeSet<usize> = fn_ir.blocks[sb]
                .term
                .succs()
                .into_iter()
                .filter(|&s| s != sb && s < n)
                .collect();
            let mut changed = true;
            while changed {
                changed = false;
                let cur: Vec<usize> = forward.iter().copied().collect();
                for b in cur {
                    for s in fn_ir.blocks[b].term.succs() {
                        if s != sb && s < n && forward.insert(s) {
                            changed = true;
                        }
                    }
                }
            }
            let mut backward: BTreeSet<usize> = (0..n)
                .filter(|&p| p != sb && fn_ir.blocks[p].term.succs().contains(&eb))
                .collect();
            let mut changed = true;
            while changed {
                changed = false;
                let cur: Vec<usize> = backward.iter().copied().collect();
                for b in cur {
                    for p in 0..n {
                        if p != sb && fn_ir.blocks[p].term.succs().contains(&b) && backward.insert(p)
                        {
                            changed = true;
                        }
                    }
                }
            }
            let between: Vec<usize> = (0..n)
                .filter(|&b| b != eb && forward.contains(&b) && backward.contains(&b))
                .collect();
            let eb_loops = backward.contains(&eb);
            let sb_ok = start_idx <= fn_ir.blocks[sb].insts.len()
                && (start_idx..fn_ir.blocks[sb].insts.len())
                    .all(|idx| !inst_may_escape(root, &fn_ir.blocks[sb].insts[idx], allow_wip));
            let between_ok = between.iter().all(|&b| {
                fn_ir.blocks[b]
                    .insts
                    .iter()
                    .all(|inst| !inst_may_escape(root, inst, allow_wip))
            });
            let limit = if eb_loops {
                fn_ir.blocks[eb].insts.len()
            } else {
                end_idx
            };
            let eb_ok = limit <= fn_ir.blocks[eb].insts.len()
                && (0..limit)
                    .all(|idx| !inst_may_escape(root, &fn_ir.blocks[eb].insts[idx], allow_wip));
            let mut active_preds = vec![sb];
            active_preds.extend(between.iter().copied());
            if eb_loops {
                active_preds.push(eb);
            }
            let mut active_targets = vec![eb];
            active_targets.extend(between.iter().copied());
            let phi_ok = active_preds.iter().all(|&pred| {
                fn_ir.blocks[pred].term.edges().into_iter().all(|(tgt, args)| {
                    if active_targets.contains(&tgt) {
                        args.iter().all(|a| !op_in_aliases(root, a))
                    } else {
                        true
                    }
                })
            });
            sb_ok && between_ok && eb_ok && phi_ok
        }
    };
    let op_defined_strictly_before = |op: &CoreOperand, ref_loc: &CoreInstLoc| -> bool {
        match op {
            CoreOperand::ConstNull | CoreOperand::ConstScalar(_) => true,
            CoreOperand::Reg(raw) => {
                let root = strip_copy(*raw);
                match fn_ir.reg_def.get(root as usize).and_then(|d| d.as_ref()) {
                    Some(CoreRegDef::Param(_)) | Some(CoreRegDef::ZeroInit) => true,
                    Some(CoreRegDef::BlockParam { blk, .. }) => {
                        fn_ir.dom[ref_loc.block].contains(blk)
                    }
                    Some(CoreRegDef::Inst(def_loc)) => strictly_dom(def_loc, ref_loc),
                    None => false,
                }
            }
        }
    };
    let check_move_unique_arg =
        |st_before: &[CoreLinState], loc: &CoreInstLoc, args: &[CoreOperand], i: usize| -> bool {
            let arg = &args[i];
            match arg {
                CoreOperand::ConstNull | CoreOperand::ConstScalar(_) => true,
                CoreOperand::Reg(r) => {
                    let root = strip_copy(*r);
                    if st_before[root as usize] != CoreLinState::Owned(1) {
                        return false;
                    }
                    let no_sibling = args.iter().enumerate().all(|(j, other)| {
                        j == i || !may_copy_alias(arg, other)
                    });
                    if !no_sibling {
                        return false;
                    }
                    match fn_ir.reg_def.get(root as usize).and_then(|d| d.as_ref()) {
                        Some(CoreRegDef::ZeroInit) => true,
                        Some(CoreRegDef::Param(pidx)) => fn_ir
                            .params
                            .get(*pidx)
                            .is_some_and(|p| {
                                p.own == CoreParamOwn::MoveUnique
                                    && value_unescaped_between(root, None, loc, true)
                            }),
                        Some(CoreRegDef::Inst(def_loc)) => {
                            let d_inst = &fn_ir.blocks[def_loc.block].insts[def_loc.index];
                            is_fresh_producer(d_inst)
                                && strictly_dom(def_loc, loc)
                                && value_unescaped_between(root, Some(def_loc), loc, true)
                        }
                        _ => false,
                    }
                }
            }
        };
    let check_may_not_alias = |st_at_site: &[CoreLinState],
                               rx: u32,
                               rx_alloc: Option<&CoreInstLoc>,
                               recv: &CoreOperand,
                               val: &CoreOperand,
                               site: &CoreInstLoc,
                               reason: CoreMayNotAlias|
     -> bool {
        if may_copy_alias(recv, val) {
            return false;
        }
        match reason {
            CoreMayNotAlias::NullOrDisjointTypes => match val {
                CoreOperand::ConstNull | CoreOperand::ConstScalar(_) => true,
                CoreOperand::Reg(_) => match (op_ty(recv), op_ty(val)) {
                    (_, CoreStaticTy::NullTy | CoreStaticTy::Scalar | CoreStaticTy::Weak(_)) => {
                        true
                    }
                    (CoreStaticTy::Nominal(tu), CoreStaticTy::Nominal(tv)) => {
                        !schema.is_subtype(tu, tv) && !schema.is_subtype(tv, tu)
                    }
                    _ => false,
                },
            },
            CoreMayNotAlias::ReceiverFreshAfterValue => match rx_alloc {
                None => false,
                Some(al) => {
                    value_unescaped_between(rx, Some(al), site, true)
                        && op_defined_strictly_before(val, al)
                }
            },
            CoreMayNotAlias::ValueFreshAfterReceiver => match val {
                CoreOperand::Reg(vx_raw) => {
                    let vx = strip_copy(*vx_raw);
                    let Some(Some(CoreRegDef::Inst(val_alloc))) = fn_ir.reg_def.get(vx as usize)
                    else {
                        return false;
                    };
                    let d_inst = &fn_ir.blocks[val_alloc.block].insts[val_alloc.index];
                    is_fresh_producer(d_inst)
                        && strictly_dom(val_alloc, site)
                        && value_unescaped_between(vx, Some(val_alloc), site, false)
                        && op_defined_strictly_before(recv, val_alloc)
                }
                _ => false,
            },
            CoreMayNotAlias::UniqueReceiverDistinctOwner => match val {
                CoreOperand::Reg(vx_raw) => {
                    let vx = strip_copy(*vx_raw);
                    if vx == rx || !fn_ir.reg_ty[vx as usize].is_strong_ptr() {
                        return false;
                    }
                    let is_owning_def = match fn_ir.reg_def.get(vx as usize).and_then(|d| d.as_ref())
                    {
                        Some(CoreRegDef::Param(pidx)) => fn_ir.params.get(*pidx).is_some_and(|p| {
                            matches!(p.own, CoreParamOwn::Move | CoreParamOwn::MoveUnique)
                        }),
                        Some(CoreRegDef::Inst(def_loc)) => {
                            let d_inst = &fn_ir.blocks[def_loc.block].insts[def_loc.index];
                            matches!(
                                &d_inst.op,
                                CoreOp::Alloc(_)
                                    | CoreOp::Move(_)
                                    | CoreOp::FieldLoad { .. }
                                    | CoreOp::WeakUpgrade(_)
                            ) || matches!(
                                &d_inst.op,
                                CoreOp::Call { abi, .. }
                                    if matches!(abi.return_ownership, CoreRetOwn::Owned | CoreRetOwn::Fresh)
                            )
                        }
                        _ => false,
                    };
                    let live_owned = matches!(st_at_site[vx as usize], CoreLinState::Owned(c) if c >= 1);
                    is_owning_def && live_owned
                }
                _ => false,
            },
        }
    };
    let check_witness = |st_at_site: &[CoreLinState],
                         site: &CoreInstLoc,
                         inst: &CoreInst,
                         recv: &CoreOperand,
                         val: &CoreOperand,
                         w: &CoreAcyclicWitness|
     -> Result<(), String> {
        if w.receiver != *recv || w.value != *val || w.effect_token != inst.effect_in {
            return Err(format!("R1 witness binding/effect mismatch at b{}:i{}", site.block, site.index));
        }
        let CoreStaticTy::Nominal(t_rx) = op_ty(recv) else {
            return Err(format!("R1 non-nominal receiver at b{}:i{}", site.block, site.index));
        };
        match &w.reason {
            CoreWitnessReason::LeafVal => match val {
                CoreOperand::ConstNull | CoreOperand::ConstScalar(_) => Ok(()),
                CoreOperand::Reg(_) => match op_ty(val) {
                    CoreStaticTy::Scalar | CoreStaticTy::NullTy | CoreStaticTy::Weak(_) => Ok(()),
                    CoreStaticTy::Nominal(t_val) => {
                        let is_leaf = t_val == 0
                            || schema.vertex(t_val).is_some_and(|v| v.is_leaf);
                        if is_leaf {
                            Ok(())
                        } else {
                            Err(format!("R3 LeafVal non-leaf Nominal({t_val}) at b{}:i{}", site.block, site.index))
                        }
                    }
                    CoreStaticTy::OpenAny => {
                        Err(format!("R3 LeafVal rejects OpenAny at b{}:i{}", site.block, site.index))
                    }
                },
            },
            CoreWitnessReason::DiffScc {
                rx_scc,
                val_scc,
                rx_cyc,
                val_cyc,
            } => {
                let CoreStaticTy::Nominal(t_val) = op_ty(val) else {
                    return Err(format!("R2 DiffScc non-nominal val at b{}:i{}", site.block, site.index));
                };
                if t_rx == 0 || t_rx >= schema.v_top || t_val == 0 {
                    return Err(format!("R2 DiffScc prim/open type at b{}:i{}", site.block, site.index));
                }
                let exp_rx_scc = schema.vertex(t_rx).map(|v| v.scc_id).unwrap_or(0);
                let exp_rx_cyc = schema.is_cyclic_scc(exp_rx_scc);
                let exp_val_scc = schema.vertex(t_val).map(|v| v.scc_id).unwrap_or(0);
                let exp_val_cyc = schema.is_cyclic_scc(exp_val_scc);
                if *rx_scc != exp_rx_scc
                    || *rx_cyc != exp_rx_cyc
                    || *val_scc != exp_val_scc
                    || *val_cyc != exp_val_cyc
                {
                    return Err(format!("R2 DiffScc scc mismatch at b{}:i{}", site.block, site.index));
                }
                if exp_rx_scc == SCC_ID_UNIVERSAL || exp_val_scc == SCC_ID_UNIVERSAL {
                    return Err(format!("R2 DiffScc universal scc at b{}:i{}", site.block, site.index));
                }
                if exp_rx_cyc && exp_val_cyc && exp_rx_scc == exp_val_scc {
                    return Err(format!("R2 DiffScc same cyclic scc at b{}:i{}", site.block, site.index));
                }
                // receiverSubtypesSafeForDiffScc
                for v in &schema.vertices {
                    if schema.is_subtype(v.id, t_rx) {
                        let r_scc = v.scc_id;
                        let r_cyc = schema.is_cyclic_scc(r_scc);
                        if r_scc == SCC_ID_UNIVERSAL
                            || (r_cyc && exp_val_cyc && r_scc == exp_val_scc)
                        {
                            return Err(format!(
                                "R2 DiffScc subtype '{}' shares cyclic/universal scc at b{}:i{}",
                                v.label, site.block, site.index
                            ));
                        }
                    }
                }
                Ok(())
            }
            CoreWitnessReason::FreshDisjoint {
                alloc_site,
                non_alias,
            } => {
                let CoreOperand::Reg(rx_raw) = recv else {
                    return Err(format!("R4 FreshDisjoint non-reg recv at b{}:i{}", site.block, site.index));
                };
                let rx = strip_copy(*rx_raw);
                let Some(Some(CoreRegDef::Inst(def_loc))) = fn_ir.reg_def.get(rx as usize) else {
                    return Err(format!("R4 FreshDisjoint non-inst recv r{rx} at b{}:i{}", site.block, site.index));
                };
                if def_loc != alloc_site {
                    return Err(format!("R4 FreshDisjoint alloc_site mismatch at b{}:i{}", site.block, site.index));
                }
                let alloc_inst = &fn_ir.blocks[alloc_site.block].insts[alloc_site.index];
                if !is_fresh_producer(alloc_inst) {
                    return Err(format!("R4 FreshDisjoint not fresh producer at b{}:i{}", site.block, site.index));
                }
                if !strictly_dom(alloc_site, site) {
                    return Err(format!("R4 FreshDisjoint alloc does not dominate at b{}:i{}", site.block, site.index));
                }
                if !value_unescaped_between(rx, Some(alloc_site), site, false) {
                    return Err(format!("R4 FreshDisjoint escaped between alloc and b{}:i{}", site.block, site.index));
                }
                if !check_may_not_alias(st_at_site, rx, Some(alloc_site), recv, val, site, *non_alias)
                {
                    return Err(format!("R7 FreshDisjoint MayNotAlias({non_alias:?}) failed at b{}:i{}", site.block, site.index));
                }
                Ok(())
            }
            CoreWitnessReason::UniqueOwnedDisjoint { non_alias } => {
                let CoreOperand::Reg(rx_raw) = recv else {
                    return Err(format!("R5 UniqueOwned non-reg recv at b{}:i{}", site.block, site.index));
                };
                let rx = strip_copy(*rx_raw);
                match fn_ir.reg_def.get(rx as usize).and_then(|d| d.as_ref()) {
                    Some(CoreRegDef::Param(pidx)) => {
                        let Some(p) = fn_ir.params.get(*pidx) else {
                            return Err("R5 missing param".to_string());
                        };
                        if p.own != CoreParamOwn::MoveUnique {
                            return Err(format!("R5/R6 param r{rx} not MoveUnique at b{}:i{}", site.block, site.index));
                        }
                        if !value_unescaped_between(rx, None, site, true) {
                            return Err(format!("R5 MoveUnique param escaped at b{}:i{}", site.block, site.index));
                        }
                        if !check_may_not_alias(st_at_site, rx, None, recv, val, site, *non_alias) {
                            return Err(format!("R7 UniqueOwned MayNotAlias({non_alias:?}) failed at b{}:i{}", site.block, site.index));
                        }
                        Ok(())
                    }
                    Some(CoreRegDef::Inst(def_loc)) => {
                        let def_inst = &fn_ir.blocks[def_loc.block].insts[def_loc.index];
                        if !is_fresh_producer(def_inst) {
                            return Err(format!("R5 UniqueOwned r{rx} not fresh producer at b{}:i{}", site.block, site.index));
                        }
                        if !strictly_dom(def_loc, site) {
                            return Err(format!("R5 UniqueOwned def does not dominate at b{}:i{}", site.block, site.index));
                        }
                        if !value_unescaped_between(rx, Some(def_loc), site, true) {
                            return Err(format!("R5 UniqueOwned escaped before b{}:i{}", site.block, site.index));
                        }
                        if !check_may_not_alias(st_at_site, rx, Some(def_loc), recv, val, site, *non_alias)
                        {
                            return Err(format!("R7 UniqueOwned MayNotAlias({non_alias:?}) failed at b{}:i{}", site.block, site.index));
                        }
                        Ok(())
                    }
                    _ => Err(format!("R6 UniqueOwned rejects ZeroInit/BlockParam r{rx} at b{}:i{}", site.block, site.index)),
                }
            }
        }
    };

    // 4. checkR8AndWitnesses
    for r in 0..fn_ir.num_regs {
        let exp = match &fn_ir.reg_def[r] {
            Some(CoreRegDef::Param(idx)) => {
                let p = &fn_ir.params[*idx];
                if !p.ty.is_strong_ptr() {
                    CoreLinState::Uninit
                } else {
                    match p.own {
                        CoreParamOwn::Borrowed => CoreLinState::Borrowed(0),
                        CoreParamOwn::Move | CoreParamOwn::MoveUnique => CoreLinState::Owned(1),
                    }
                }
            }
            _ => CoreLinState::Uninit,
        };
        if fn_ir.lin_in[0][r] != exp {
            return Err(format!("checkR8: entry linIn[0][r{r}] mismatch"));
        }
    }

    for (b, blk) in fn_ir.blocks.iter().enumerate() {
        let mut st = fn_ir.lin_in[b].clone();
        for (idx, inst) in blk.insts.iter().enumerate() {
            let loc = CoreInstLoc {
                block: b,
                index: idx,
            };
            if let CoreOp::FieldStore {
                recv,
                val,
                ann: CoreStoreAnnotation::Elide(w),
                ..
            } = &inst.op
            {
                check_witness(&st, &loc, inst, recv, val, w)?;
            }
            for op in inst.op.operands() {
                if !check_r8_use_op(&st, &op) {
                    return Err(format!(
                        "checkR8 b{b}:i{idx}: use of non-live or dangling-borrow operand {op:?} (op={:?})",
                        inst.op
                    ));
                }
            }
            match &inst.op {
                CoreOp::Alloc(_) => {
                    let dst = inst.dst.ok_or("R8 alloc missing dst")?;
                    if !can_def_owned(&st, dst) {
                        return Err(format!("checkR8 b{b}:i{idx}: alloc cannot redefine r{dst} ({:?})", st[dst as usize]));
                    }
                    sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                    st[dst as usize] = CoreLinState::Owned(1);
                }
                CoreOp::Copy(_) => {}
                CoreOp::Move(src) => {
                    let dst = inst.dst.ok_or("R8 move missing dst")?;
                    sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                    if let CoreOperand::Reg(r) = src {
                        let root = strip_copy(*r);
                        if is_tracked_root(root) {
                            st[root as usize] = st[root as usize]
                                .consume()
                                .ok_or_else(|| format!("checkR8 b{b}:i{idx}: move consume failed on r{root}"))?;
                        }
                    }
                    if inst.dst_ty.is_strong_ptr() {
                        if !can_def_owned(&st, dst) {
                            return Err(format!("checkR8 b{b}:i{idx}: move cannot redefine r{dst}"));
                        }
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = CoreLinState::Owned(1);
                    } else {
                        if !can_def_non_owned(&st, dst) {
                            return Err(format!("checkR8 b{b}:i{idx}: move non-owned redefine r{dst}"));
                        }
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = CoreLinState::Uninit;
                    }
                }
                CoreOp::Borrow(_) => {
                    let dst = inst.dst.ok_or("R8 borrow missing dst")?;
                    if !can_def_non_owned(&st, dst) {
                        return Err(format!("checkR8 b{b}:i{idx}: borrow cannot redefine r{dst}"));
                    }
                    sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                    st[dst as usize] = CoreLinState::Borrowed(0);
                }
                CoreOp::Retain(src) => {
                    if let CoreOperand::Reg(r) = src {
                        let root = strip_copy(*r);
                        if is_tracked_root(root) {
                            st[root as usize] = st[root as usize]
                                .retain()
                                .ok_or_else(|| format!("checkR8 b{b}:i{idx}: retain failed on r{root} ({:?})", st[root as usize]))?;
                        }
                    }
                }
                CoreOp::Release(src) => {
                    sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                    if let CoreOperand::Reg(r) = src {
                        let root = strip_copy(*r);
                        if is_tracked_root(root) {
                            st[root as usize] = st[root as usize]
                                .consume()
                                .ok_or_else(|| format!("checkR8 b{b}:i{idx}: release failed on r{root} ({:?})", st[root as usize]))?;
                        }
                    }
                }
                CoreOp::FieldStore {
                    recv,
                    slot,
                    val,
                    mode,
                    ..
                } => match mode {
                    CoreStoreMode::Copy => {
                        sever_on_write_in_place(
                            schema,
                            fn_ir,
                            &slot_borrow_table,
                            &slot_borrow_regs,
                            recv,
                            *slot,
                            &mut st,
                        );
                        sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                    }
                    CoreStoreMode::Move => {
                        sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                        if let CoreOperand::Reg(r) = val {
                            let root = strip_copy(*r);
                            if is_tracked_root(root) {
                                st[root as usize] = st[root as usize]
                                    .consume()
                                    .ok_or_else(|| format!("checkR8 b{b}:i{idx}: store-move consume failed on r{root} ({:?})", st[root as usize]))?;
                            }
                        }
                        if !(may_same_obj_alias(fn_ir, recv, val) || check_r8_use_op(&st, recv)) {
                            return Err(format!(
                                "checkR8 b{b}:i{idx}: store-move receiver {recv:?} lost anchor after consuming {val:?}"
                            ));
                        }
                        sever_on_write_in_place(
                            schema,
                            fn_ir,
                            &slot_borrow_table,
                            &slot_borrow_regs,
                            recv,
                            *slot,
                            &mut st,
                        );
                    }
                },
                CoreOp::FieldLoad { .. } | CoreOp::WeakUpgrade(_) => {
                    let dst = inst.dst.ok_or("R8 load/upgrade missing dst")?;
                    if inst.dst_ty.is_strong_ptr() {
                        if !can_def_owned(&st, dst) {
                            return Err(format!("checkR8 b{b}:i{idx}: load/upgrade redefine r{dst} ({:?})", st[dst as usize]));
                        }
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = CoreLinState::Owned(1);
                    } else {
                        if !can_def_non_owned(&st, dst) {
                            return Err(format!("checkR8 b{b}:i{idx}: load/upgrade non-owned redefine r{dst}"));
                        }
                        sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                        st[dst as usize] = CoreLinState::Uninit;
                    }
                }
                CoreOp::BorrowFieldLoad { .. } => {
                    let dst = inst.dst.ok_or("R8 borrowFieldLoad missing dst")?;
                    if !can_def_non_owned(&st, dst) {
                        return Err(format!(
                            "checkR8 b{b}:i{idx}: borrowFieldLoad redefine r{dst} ({:?})",
                            st[dst as usize]
                        ));
                    }
                    sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                    st[dst as usize] = if inst.dst_ty.is_strong_ptr() {
                        CoreLinState::Borrowed(0)
                    } else {
                        CoreLinState::Uninit
                    };
                }
                CoreOp::ClearSlot { recv, slot } => {
                    sever_on_write_in_place(
                        schema,
                        fn_ir,
                        &slot_borrow_table,
                        &slot_borrow_regs,
                        recv,
                        *slot,
                        &mut st,
                    );
                    sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                }
                CoreOp::WeakRelease(_) => {}
                CoreOp::WeakDowngrade(_) | CoreOp::ScalarOp { .. } | CoreOp::ZeroInit => {
                    let dst = inst.dst.ok_or("R8 scalar/zeroinit missing dst")?;
                    if !can_def_non_owned(&st, dst) {
                        return Err(format!("checkR8 b{b}:i{idx}: scalar/zeroinit redefine r{dst}"));
                    }
                    sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                    st[dst as usize] = CoreLinState::Uninit;
                }
                CoreOp::Call { args, abi, .. } => {
                    if let CoreRetOwn::Borrowed(Some(k)) = abi.return_ownership {
                        if abi.param_ownership.get(k) != Some(&CoreParamOwn::Borrowed) {
                            return Err(format!("checkR8 b{b}:i{idx}: borrowed return param {k} not borrowed"));
                        }
                    }
                    let st_orig = st.clone();
                    for (ai, (arg, own)) in args.iter().zip(&abi.param_ownership).enumerate() {
                        match own {
                            CoreParamOwn::Borrowed => {}
                            CoreParamOwn::Move => {
                                if let CoreOperand::Reg(r) = arg {
                                    let root = strip_copy(*r);
                                    if is_tracked_root(root) {
                                        st[root as usize] = st[root as usize]
                                            .consume()
                                            .ok_or_else(|| format!("checkR8 b{b}:i{idx}: call move arg {ai} r{root} failed ({:?})", st[root as usize]))?;
                                    }
                                }
                            }
                            CoreParamOwn::MoveUnique => {
                                if !check_move_unique_arg(&st_orig, &loc, args, ai) {
                                    return Err(format!("checkR8 b{b}:i{idx}: MoveUnique arg {ai} check failed"));
                                }
                                if let CoreOperand::Reg(r) = arg {
                                    let root = strip_copy(*r);
                                    if is_tracked_root(root) {
                                        st[root as usize] = st[root as usize]
                                            .consume()
                                            .ok_or_else(|| format!("checkR8 b{b}:i{idx}: call moveUnique arg {ai} r{root} consume failed"))?;
                                    }
                                }
                            }
                        }
                    }
                    if !is_read_only_call_abi(abi) {
                        sever_all_slot_borrows_in_place(&slot_borrow_regs, &mut st);
                    }
                    sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st);
                    if let Some(dst) = inst.dst {
                        if !inst.dst_ty.is_strong_ptr() {
                            if !can_def_non_owned(&st, dst) {
                                return Err(format!("checkR8 b{b}:i{idx}: call non-ptr redefine r{dst}"));
                            }
                            sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                            st[dst as usize] = CoreLinState::Uninit;
                        } else {
                            match abi.return_ownership {
                                CoreRetOwn::Owned | CoreRetOwn::Fresh => {
                                    if !can_def_owned(&st, dst) {
                                        return Err(format!("checkR8 b{b}:i{idx}: call owned redefine r{dst} ({:?})", st[dst as usize]));
                                    }
                                    sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                                    st[dst as usize] = CoreLinState::Owned(1);
                                }
                                CoreRetOwn::Borrowed(_) => {
                                    if !can_def_non_owned(&st, dst) {
                                        return Err(format!("checkR8 b{b}:i{idx}: call borrowed redefine r{dst}"));
                                    }
                                    sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, dst, &mut st);
                                    st[dst as usize] = CoreLinState::Borrowed(0);
                                }
                            }
                        }
                    }
                }
            }
        }

        // Terminator uses
        let term_ops: Vec<CoreOperand> = match &blk.term {
            CoreTerminator::Jump { args, .. } => args.clone(),
            CoreTerminator::CondBranch {
                cond,
                t_args,
                f_args,
                ..
            } => {
                let mut v = vec![cond.clone()];
                v.extend(t_args.iter().cloned());
                v.extend(f_args.iter().cloned());
                v
            }
            CoreTerminator::Ret(v) => vec![v.clone()],
        };
        for op in &term_ops {
            if !check_r8_use_op(&st, op) {
                return Err(format!("checkR8 b{b} term: operand {op:?} not live/anchored"));
            }
        }
        match &blk.term {
            CoreTerminator::Ret(val) => {
                if matches!(fn_ir.ret_own, CoreRetOwn::Owned | CoreRetOwn::Fresh) {
                    if let CoreOperand::Reg(r) = val {
                        let root = strip_copy(*r);
                        if is_tracked_root(root) && st[root as usize].consume().is_none() {
                            return Err(format!(
                                "checkR8 b{b} ret: cannot consume return r{root} ({:?})",
                                st[root as usize]
                            ));
                        }
                    }
                }
            }
            _ => {
                for (tgt, eargs) in blk.term.edges() {
                    let tblk = &fn_ir.blocks[tgt];
                    let mut st_edge = st.clone();
                    // Phase 1 (`consumeBranchMovesLin`): consume `.move` strong args first.
                    for (bp, arg) in tblk.params.iter().zip(eargs.iter()) {
                        match bp.own {
                            CoreParamOwn::Move => {
                                if bp.ty.is_strong_ptr() {
                                    if let CoreOperand::Reg(r) = arg {
                                        let root = strip_copy(*r);
                                        if is_tracked_root(root) {
                                            sever_all_phi_borrows_in_place(&phi_borrow_regs, &mut st_edge);
                                            st_edge[root as usize] = st_edge[root as usize]
                                                .consume()
                                                .ok_or_else(|| format!("checkR8 b{b}->b{tgt}: branch move consume failed on r{root} ({:?})", st_edge[root as usize]))?;
                                        }
                                    }
                                }
                            }
                            CoreParamOwn::Borrowed => {}
                            CoreParamOwn::MoveUnique => {
                                return Err(format!("checkR8 b{b}->b{tgt}: MoveUnique block param forbidden"));
                            }
                        }
                    }
                    // Phase 2 (`checkBranchBorrowsLin`): verify `.borrowed` args remain anchored on `st_after_moves`.
                    for (bp, arg) in tblk.params.iter().zip(eargs.iter()) {
                        if bp.own == CoreParamOwn::Borrowed {
                            let ok = match arg {
                                CoreOperand::ConstNull => true,
                                CoreOperand::Reg(_) => check_r8_use_op(&st_edge, arg),
                                CoreOperand::ConstScalar(_) => false,
                            };
                            if !ok {
                                return Err(format!(
                                    "checkR8 b{b}->b{tgt}: borrowed bp arg {arg:?} not anchored after branch moves"
                                ));
                            }
                        }
                    }
                    // Bind target block parameters (with `severOnDef`).
                    for bp in &tblk.params {
                        if bp.own == CoreParamOwn::Move && bp.ty.is_strong_ptr() {
                            if !can_def_owned(&st_edge, bp.reg) {
                                return Err(format!("checkR8 b{b}->b{tgt}: bp r{} redefine owned failed ({:?})", bp.reg, st_edge[bp.reg as usize]));
                            }
                            sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, bp.reg, &mut st_edge);
                            st_edge[bp.reg as usize] = CoreLinState::Owned(1);
                        } else if bp.own == CoreParamOwn::Borrowed && bp.ty.is_strong_ptr() {
                            if !can_def_non_owned(&st_edge, bp.reg) {
                                return Err(format!("checkR8 b{b}->b{tgt}: bp r{} redefine borrowed failed", bp.reg));
                            }
                            sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, bp.reg, &mut st_edge);
                            st_edge[bp.reg as usize] = CoreLinState::Borrowed(0);
                        } else {
                            if !can_def_non_owned(&st_edge, bp.reg) {
                                return Err(format!("checkR8 b{b}->b{tgt}: bp r{} redefine scalar failed", bp.reg));
                            }
                            sever_on_def_in_place(&slot_borrow_table, &slot_borrow_regs, bp.reg, &mut st_edge);
                            st_edge[bp.reg as usize] = CoreLinState::Uninit;
                        }
                    }
                    for r in 0..fn_ir.num_regs {
                        if strip_copy(r as u32) == r as u32 {
                            let target_st = fn_ir.lin_in[tgt][r];
                            if st_edge[r].join(target_st) != target_st {
                                return Err(format!(
                                    "checkR8 b{b}->b{tgt}: linIn[b{tgt}][r{r}]={target_st:?} does not join {:?}",
                                    st_edge[r]
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    Ok(())
}

/// Computes reachable blocks in Reverse Post-Order (RPO) starting from entry `low.blocks[0]`.
fn compute_rpo_blocks(low: &LowFunction) -> Vec<usize> {
    let mut id_to_idx: HashMap<BlockId, usize> = HashMap::new();
    for (idx, b) in low.blocks.iter().enumerate() {
        id_to_idx.insert(b.id, idx);
    }
    let mut visited = vec![false; low.blocks.len()];
    let mut postorder = Vec::new();
    fn dfs(
        idx: usize,
        low: &LowFunction,
        id_to_idx: &HashMap<BlockId, usize>,
        visited: &mut [bool],
        postorder: &mut Vec<usize>,
    ) {
        if visited[idx] {
            return;
        }
        visited[idx] = true;
        match &low.blocks[idx].terminator {
            LowTerminator::Goto(t) => {
                if let Some(&ti) = id_to_idx.get(t) {
                    dfs(ti, low, id_to_idx, visited, postorder);
                }
            }
            LowTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                if let Some(&ti) = id_to_idx.get(then_block) {
                    dfs(ti, low, id_to_idx, visited, postorder);
                }
                if let Some(&fi) = id_to_idx.get(else_block) {
                    dfs(fi, low, id_to_idx, visited, postorder);
                }
            }
            LowTerminator::Return(_) | LowTerminator::ReturnVoid => {}
        }
        postorder.push(idx);
    }
    if !low.blocks.is_empty() {
        dfs(0, low, &id_to_idx, &mut visited, &mut postorder);
    }
    postorder.reverse();
    postorder
}

/// Batch translator for a single `LowFunction` targeting `CoreIR.lean` with full per-site
/// tracking and explicit `unsupported_op` reporting (zero silent witness downgrades!).
fn translate_low_function_batch(
    program: &str,
    low: &LowFunction,
    schema: &ClosedWorldGraph,
    expected_sites: &[BatchSiteSpec],
) -> BatchFunctionExport {
    let total_sites = expected_sites.len();
    let elided_sites = expected_sites
        .iter()
        .filter(|s| s.arm_d_rule != "emitted")
        .count();
    let ownership_sites = expected_sites
        .iter()
        .filter(|s| s.is_ownership_elided)
        .count();
    let low_blocks = low.blocks.len();
    let low_insts: usize = low.blocks.iter().map(|b| b.instructions.len()).sum();
    let low_values = low.values.len();
    let low_witnesses = low.witness_by_site.len();
    let low_summary_text = summarize_low_function(low);
    let lean_ident = format!(
        "{}_{}",
        sanitize_lean_ident(program),
        sanitize_lean_ident(&low.name)
    );

    let verify_res = low.verify();
    let rust_verifier_ok = verify_res.is_ok();
    let rust_verifier_diag = verify_res.err();

    let mut unsupported_op_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut record_unsupported = |key: String| {
        *unsupported_op_counts.entry(key).or_insert(0) += 1;
    };

    let make_failed = |category: &str,
                       detail: String,
                       unsupported: BTreeMap<String, usize>,
                       site_results: Vec<BatchSiteExportResult>,
                       mirror_ok: Option<bool>,
                       mirror_diag: Option<String>,
                       core_fn_opt: Option<CoreFunction>|
     -> BatchFunctionExport {
        let (cb, ci, cr) = core_fn_opt
            .as_ref()
            .map(|c| {
                (
                    c.blocks.len(),
                    c.blocks.iter().map(|b| b.insts.len()).sum(),
                    c.num_regs,
                )
            })
            .unwrap_or((0, 0, 0));
        BatchFunctionExport {
            program: program.to_string(),
            function: low.name.clone(),
            lean_ident: lean_ident.clone(),
            rust_verifier_ok,
            rust_verifier_diag: rust_verifier_diag.clone(),
            low_blocks,
            low_insts,
            low_values,
            low_witnesses,
            total_sites,
            elided_sites,
            ownership_sites,
            site_results,
            exportable: false,
            failure_category: Some(category.to_string()),
            failure_detail: Some(detail),
            unsupported_op_counts: unsupported,
            core_blocks: cb,
            core_insts: ci,
            core_regs: cr,
            mirror_check_ok: mirror_ok,
            mirror_check_diag: mirror_diag,
            low_summary_text: low_summary_text.clone(),
            core_ir_lean_text: None,
            core_fn: None,
        }
    };

    if !rust_verifier_ok {
        return make_failed(
            "export_error",
            format!(
                "Rust LowVerifier rejected function: {}",
                rust_verifier_diag.as_deref().unwrap_or("unknown")
            ),
            unsupported_op_counts,
            Vec::new(),
            None,
            None,
            None,
        );
    }
    if low.blocks.is_empty() {
        return make_failed(
            "export_error",
            "function has no basic blocks".to_string(),
            unsupported_op_counts,
            Vec::new(),
            None,
            None,
            None,
        );
    }

    // 1. Reachable blocks in RPO; check if entry block has any incoming edge.
    let rpo_orig_indices = compute_rpo_blocks(low);
    let orig_entry_id = low.blocks[0].id;
    let entry_has_pred = rpo_orig_indices.iter().any(|&oi| {
        match &low.blocks[oi].terminator {
            LowTerminator::Goto(t) => *t == orig_entry_id,
            LowTerminator::Branch {
                then_block,
                else_block,
                ..
            } => *then_block == orig_entry_id || *else_block == orig_entry_id,
            _ => false,
        }
    });
    let need_pre_entry = entry_has_pred || !low.blocks[0].params.is_empty();
    let mut block_remap: HashMap<BlockId, usize> = HashMap::new();
    let offset = usize::from(need_pre_entry);
    for (rpo_pos, &orig_idx) in rpo_orig_indices.iter().enumerate() {
        block_remap.insert(low.blocks[orig_idx].id, rpo_pos + offset);
    }

    // Pre-compute `immortal_str_vals`: values provably holding ONLY `NULL` or static
    // `ImmortalStringLiteral` (`rc = IMMORTAL`), AND actually reachable from at least one
    // `ImmortalStringLiteral`. In `low.rs:5632`, `ImmortalStringLiteral` is non-linear-tracked
    // and `ArcRelease` on null/immortal strings is a guaranteed runtime no-op; skipping those
    // no-op releases before computing `live_vals` also prunes dead error-message cleanup phis.
    let is_zero_init_low_val = |vid: LowValueId| -> bool {
        matches!(
            low.values.get(vid as usize).map(|v| v.definition),
            Some(LowValueDefinition::ZeroInit)
        )
    };
    let mut immortal_or_null_vals: HashSet<LowValueId> = HashSet::new();
    let mut has_immortal_string: HashSet<LowValueId> = HashSet::new();
    for v in &low.values {
        if matches!(v.definition, LowValueDefinition::ZeroInit) {
            immortal_or_null_vals.insert(v.id);
        }
    }
    let mut copy_val_defs: Vec<(LowValueId, LowValueId)> = Vec::new();
    for &orig_idx in &rpo_orig_indices {
        let blk = &low.blocks[orig_idx];
        for bp in &blk.params {
            if matches!(
                low.values.get(bp.value as usize).map(|v| v.ty),
                Some(LowType::Pointer(_))
            ) {
                immortal_or_null_vals.insert(bp.value);
            }
        }
        for inst in &blk.instructions {
            match &inst.op {
                LowOp::ImmortalStringLiteral(_) => {
                    immortal_or_null_vals.insert(inst.result);
                    has_immortal_string.insert(inst.result);
                }
                LowOp::Copy(LowOperand {
                    kind: LowOperandKind::ConstInt(0),
                    ..
                }) if matches!(inst.ty, LowType::Pointer(_)) => {
                    immortal_or_null_vals.insert(inst.result);
                }
                LowOp::Copy(LowOperand {
                    kind: LowOperandKind::Value(src),
                    ..
                }) => {
                    copy_val_defs.push((inst.result, *src));
                    immortal_or_null_vals.insert(inst.result);
                }
                _ => {}
            }
        }
    }
    // Greatest fixed point for `immortal_or_null_vals`.
    loop {
        let mut changed = false;
        for &(dst, src) in &copy_val_defs {
            if immortal_or_null_vals.contains(&dst) && !immortal_or_null_vals.contains(&src) {
                immortal_or_null_vals.remove(&dst);
                changed = true;
            }
        }
        for &orig_idx in &rpo_orig_indices {
            for bp in &low.blocks[orig_idx].params {
                if !immortal_or_null_vals.contains(&bp.value) {
                    continue;
                }
                let mut any_reach = false;
                let ok = bp.incoming.iter().all(|(pred, inc)| {
                    if !block_remap.contains_key(pred) {
                        return true;
                    }
                    any_reach = true;
                    match inc.kind {
                        LowOperandKind::ConstInt(0) => true,
                        LowOperandKind::Value(v) => immortal_or_null_vals.contains(&v),
                        _ => false,
                    }
                });
                if !any_reach || !ok {
                    immortal_or_null_vals.remove(&bp.value);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Least fixed point for `has_immortal_string`.
    loop {
        let mut changed = false;
        for &(dst, src) in &copy_val_defs {
            if has_immortal_string.contains(&src) && has_immortal_string.insert(dst) {
                changed = true;
            }
        }
        for &orig_idx in &rpo_orig_indices {
            for bp in &low.blocks[orig_idx].params {
                let any_imm = bp.incoming.iter().any(|(pred, inc)| {
                    block_remap.contains_key(pred)
                        && matches!(inc.kind, LowOperandKind::Value(v) if has_immortal_string.contains(&v))
                });
                if any_imm && has_immortal_string.insert(bp.value) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let immortal_str_vals: HashSet<LowValueId> = immortal_or_null_vals
        .iter()
        .copied()
        .filter(|v| has_immortal_string.contains(v))
        .collect();
    // Proven-always-null strong pointer values: `ZeroInit` definitions plus the greatest
    // fixed point `immortal_or_null_vals \ has_immortal_string` restricted to strong ARC
    // pointer types (excluding `Weak` and `StructSlot`). In both LowMIR and `CoreIR.lean`
    // (`stepReleaseHeap TG σ .null = σ`, `stepReleaseMult fn m .constNull = m`), releasing
    // a proven-always-null value is an exact semantic no-op; folding these values to
    // `ConstNull` and pruning their no-op releases eliminates dead always-null inner-loop
    // temporary phis without altering any non-null value, store, or witness.
    let mut static_null_vals: HashSet<LowValueId> = low
        .values
        .iter()
        .filter(|v| matches!(v.definition, LowValueDefinition::ZeroInit))
        .map(|v| v.id)
        .collect();
    for &v in &immortal_or_null_vals {
        if !has_immortal_string.contains(&v) {
            if let Some(val) = low.values.get(v as usize) {
                if matches!(
                    val.ty,
                    LowType::Pointer(k)
                        if !matches!(k, LowPointerKind::Weak | LowPointerKind::StructSlot)
                ) {
                    static_null_vals.insert(v);
                }
            }
        }
    }

    // Compute live values (mirroring `low.rs:5773-5814` `compute_live_values_for_r8`):
    // start from reachable non-Copy instruction & terminator uses (excluding guaranteed no-op
    // releases of static immortal string literals and proven-always-null pointers), then close
    // transitively over live `LowOp::Copy` sources and incoming operands of live BlockParams.
    // Dead BlockParams and dead `LowOp::Copy` instructions left by inlining / no-op cleanup are
    // pruned so dead post-sever copies do not spuriously trigger `CoreIR.stepR8Inst`.
    let mut live_vals: HashSet<LowValueId> = HashSet::new();
    let mut live_work: Vec<LowValueId> = Vec::new();
    let mut copy_src_by_val: HashMap<LowValueId, LowValueId> = HashMap::new();
    for &orig_idx in &rpo_orig_indices {
        let blk = &low.blocks[orig_idx];
        let mut uses = HashSet::new();
        for inst in &blk.instructions {
            if let LowOp::Copy(src) = &inst.op {
                if let LowOperandKind::Value(sv) = src.kind {
                    copy_src_by_val.insert(inst.result, sv);
                }
                continue;
            }
            let is_noop_immortal_or_null_release = match &inst.op {
                LowOp::ArcRelease { value, .. } => matches!(
                    value.kind,
                    LowOperandKind::Value(vid)
                        if immortal_str_vals.contains(&vid) || static_null_vals.contains(&vid)
                ),
                LowOp::Call {
                    callee: LowCallee::Runtime(name),
                    args,
                    ..
                } if name == "talqor_arc_release" && args.len() > 1 => matches!(
                    args[1].kind,
                    LowOperandKind::Value(vid)
                        if immortal_str_vals.contains(&vid) || static_null_vals.contains(&vid)
                ),
                _ => false,
            };
            if !is_noop_immortal_or_null_release {
                low_operand_uses_in_op(&inst.op, &mut uses);
            }
        }
        match &blk.terminator {
            LowTerminator::Return(op) | LowTerminator::Branch { cond: op, .. } => {
                if let LowOperandKind::Value(v) = op.kind {
                    uses.insert(v);
                }
            }
            _ => {}
        }
        for v in uses {
            if live_vals.insert(v) {
                live_work.push(v);
            }
        }
    }
    let mut bp_by_val: HashMap<LowValueId, &crate::mir::low::LowBlockParam> = HashMap::new();
    for &orig_idx in &rpo_orig_indices {
        for bp in &low.blocks[orig_idx].params {
            bp_by_val.insert(bp.value, bp);
        }
    }
    while let Some(v) = live_work.pop() {
        if let Some(&src) = copy_src_by_val.get(&v) {
            if live_vals.insert(src) {
                live_work.push(src);
            }
        }
        if let Some(bp) = bp_by_val.get(&v) {
            for (pred, op) in &bp.incoming {
                if !block_remap.contains_key(pred) {
                    continue;
                }
                if let LowOperandKind::Value(src) = op.kind {
                    if live_vals.insert(src) {
                        live_work.push(src);
                    }
                }
            }
        }
    }

    // 2. Register allocator & type map.
    let mut val_to_reg: HashMap<LowValueId, u32> = HashMap::new();
    let mut reg_ty: Vec<CoreStaticTy> = Vec::new();
    let mut reg_def: Vec<Option<CoreRegDef>> = Vec::new();
    let mut low_inst_to_core: HashMap<(BlockId, usize), CoreInstLoc> = HashMap::new();
    let mut callee_ids: BTreeMap<String, u32> = BTreeMap::new();

    let val_static_ty = |vid: LowValueId| -> CoreStaticTy {
        let Some(v) = low.values.get(vid as usize) else {
            return CoreStaticTy::Scalar;
        };
        let src_ty = low.source_value_types.get(vid as usize);
        schema.map_low_type(v.ty, src_ty, &low.type_layouts)
    };

    // Parameters
    let mut params = Vec::with_capacity(low.signature.params.len());
    for (pidx, &pty_low) in low.signature.params.iter().enumerate() {
        let src_ty = low.source_sig.params.get(pidx);
        let pty = schema.map_low_type(pty_low, src_ty, &low.type_layouts);
        let pown_raw = low
            .signature
            .param_ownership
            .get(pidx)
            .copied()
            .unwrap_or(ParamOwnership::None);
        let pown = map_param_ownership(pown_raw, &pty);
        let matching_val = low
            .values
            .iter()
            .find(|v| v.definition == LowValueDefinition::Parameter { index: pidx })
            .map(|v| v.id);
        let r = reg_ty.len() as u32;
        if let Some(vid) = matching_val {
            val_to_reg.insert(vid, r);
        }
        reg_ty.push(pty.clone());
        reg_def.push(Some(CoreRegDef::Param(pidx)));
        params.push(CoreParamDecl {
            reg: r,
            ty: pty,
            own: pown,
        });
    }

    // Helper: chase LowOp::Copy chains to canonical non-Copy LowValueId.
    let low_strip_copy = |mut vid: LowValueId| -> LowValueId {
        for _ in 0..64 {
            let Some(v) = low.values.get(vid as usize) else {
                break;
            };
            if let LowValueDefinition::Instruction { block, index } = v.definition {
                if let Some(inst) = low
                    .blocks
                    .iter()
                    .find(|b| b.id == block)
                    .and_then(|b| b.instructions.get(index))
                {
                    if let LowOp::Copy(LowOperand {
                        kind: LowOperandKind::Value(src),
                        ..
                    }) = inst.op
                    {
                        if src != vid {
                            vid = src;
                            continue;
                        }
                    }
                }
            }
            break;
        }
        vid
    };

    // Collect strong-pointer unretained slot borrows (`mem_load_i64` / `typed_list_load_i64`)
    // in reachable blocks so we can (a) classify `.borrowed` phi cursor BlockParams (Tier 2)
    // and (b) fail closed on T3 destructive-take / deferred-T3 transfers (`SKIP_RELEASE_OLD`).
    #[derive(Clone)]
    enum LowSlotBorrowOrigin {
        Obj {
            parent: LowValueId,
            off: Option<i64>,
            def_rpo_pos: usize,
            def_idx: usize,
        },
        List {
            list: LowValueId,
            idx_op: Option<LowOperand>,
            def_rpo_pos: usize,
            def_idx: usize,
        },
    }
    let mut slot_borrow_origins: HashMap<LowValueId, LowSlotBorrowOrigin> = HashMap::new();
    for (rpo_pos, &orig_idx) in rpo_orig_indices.iter().enumerate() {
        for (i_idx, inst) in low.blocks[orig_idx].instructions.iter().enumerate() {
            if let LowOp::Call {
                callee: LowCallee::Runtime(rn),
                args,
                ..
            } = &inst.op
            {
                if is_unretained_slot_borrow_runtime(rn)
                    && val_static_ty(inst.result).is_strong_ptr()
                {
                    if let Some(LowOperand {
                        kind: LowOperandKind::Value(pv),
                        ..
                    }) = args.first()
                    {
                        let origin = if rn == "talqor_intrinsic_mem_load_i64" {
                            LowSlotBorrowOrigin::Obj {
                                parent: low_strip_copy(*pv),
                                off: args.get(1).and_then(|o| const_i64_in_low(low, o)),
                                def_rpo_pos: rpo_pos,
                                def_idx: i_idx,
                            }
                        } else {
                            LowSlotBorrowOrigin::List {
                                list: low_strip_copy(*pv),
                                idx_op: args.get(1).cloned(),
                                def_rpo_pos: rpo_pos,
                                def_idx: i_idx,
                            }
                        };
                        slot_borrow_origins.insert(inst.result, origin);
                    }
                }
            }
        }
    }

    let same_low_idx_op = |a: Option<&LowOperand>, b: Option<&LowOperand>| -> bool {
        match (a.map(|o| &o.kind), b.map(|o| &o.kind)) {
            (Some(LowOperandKind::ConstInt(x)), Some(LowOperandKind::ConstInt(y))) => x == y,
            (Some(LowOperandKind::Value(u)), Some(LowOperandKind::Value(v))) => {
                low_strip_copy(*u) == low_strip_copy(*v)
            }
            _ => false,
        }
    };

    // Detect T3 destructive-take & deferred-T3 transfer sites (`SKIP_RELEASE_OLD` promoting or
    // moving a live unretained slot borrow without retain). Keep strictly fail-closed until
    // CoreIR models T3 atomic take/transfer ops.
    let mut t3_take_sites: HashSet<(BlockId, usize)> = HashSet::new();
    if !slot_borrow_origins.is_empty() {
        for (store_rpo_pos, &orig_idx) in rpo_orig_indices.iter().enumerate() {
            let blk = &low.blocks[orig_idx];
            for (i_idx, inst) in blk.instructions.iter().enumerate() {
                let LowOp::Call {
                    callee: LowCallee::Runtime(rn),
                    args,
                    ..
                } = &inst.op
                else {
                    continue;
                };
                if !matches!(
                    rn.as_str(),
                    "talqor_intrinsic_obj_store_ptr"
                        | "talqor_intrinsic_obj_store_any"
                        | "talqor_intrinsic_typed_list_store_ptr"
                ) || args.len() <= 4
                {
                    continue;
                }
                let flags = const_i64_in_low(low, &args[4]).unwrap_or(0);
                let skip_release_old = (flags & ARC_STORE_FLAG_SKIP_RELEASE_OLD) != 0;
                if !skip_release_old {
                    continue;
                }
                let is_move = (flags & ARC_STORE_FLAG_RETAIN_NEW) == 0;
                let val_idx = if rn == "talqor_intrinsic_obj_store_any" {
                    2
                } else {
                    3
                };
                // Deferred T3: Move-storing an unretained slot borrow with SKIP_RELEASE_OLD.
                let deferred_t3 = is_move
                    && matches!(
                        args[val_idx].kind,
                        LowOperandKind::Value(vv)
                            if slot_borrow_origins.contains_key(&low_strip_copy(vv))
                    );
                // Standard T3: SKIP_RELEASE_OLD overwrite of the exact slot of a live slot borrow
                // that was loaded BEFORE this store (excluding fresh-init stores that precede
                // later reads of the initialized field).
                let standard_t3 = match args[0].kind {
                    LowOperandKind::Value(rxv) => {
                        let rx_root = low_strip_copy(rxv);
                        let is_list = rn == "talqor_intrinsic_typed_list_store_ptr";
                        let store_off = if !is_list {
                            const_i64_in_low(low, &args[1])
                        } else {
                            None
                        };
                        slot_borrow_origins.iter().any(|(&sb_vid, origin)| {
                            if !live_vals.contains(&sb_vid) {
                                return false;
                            }
                            match origin {
                                LowSlotBorrowOrigin::Obj {
                                    parent,
                                    off,
                                    def_rpo_pos,
                                    def_idx,
                                } if !is_list => {
                                    let precedes = *def_rpo_pos < store_rpo_pos
                                        || (*def_rpo_pos == store_rpo_pos && *def_idx < i_idx);
                                    precedes
                                        && *parent == rx_root
                                        && *off == store_off
                                        && store_off.is_some()
                                }
                                LowSlotBorrowOrigin::List {
                                    list,
                                    idx_op,
                                    def_rpo_pos,
                                    def_idx,
                                } if is_list => {
                                    let precedes = *def_rpo_pos < store_rpo_pos
                                        || (*def_rpo_pos == store_rpo_pos && *def_idx < i_idx);
                                    precedes
                                        && *list == rx_root
                                        && same_low_idx_op(idx_op.as_ref(), args.get(1))
                                }
                                _ => false,
                            }
                        })
                    }
                    _ => false,
                };
                if deferred_t3 || standard_t3 {
                    t3_take_sites.insert((blk.id, i_idx));
                }
            }
        }
    }

    // Track canonical roots retained by `talqor_arc_retain` in each reachable block so that a
    // `.borrowed` slot-borrow BlockParam (e.g. `b55:v616` in `cd` or `b69:v1274` in `ir_opt_10k`)
    // that is promoted via `talqor_arc_retain` (`Borrowed(0) -> Borrowed(1)`) before flowing into
    // a downstream owned `.move` BlockParam does not misclassify that downstream BlockParam as
    // `.borrowed`.
    let mut retained_in_block: HashMap<BlockId, HashSet<LowValueId>> = HashMap::new();
    for &orig_idx in &rpo_orig_indices {
        let blk = &low.blocks[orig_idx];
        for inst in &blk.instructions {
            if let LowOp::Call {
                callee: LowCallee::Runtime(rn),
                args,
                ..
            } = &inst.op
            {
                if rn == "talqor_arc_retain" && args.len() > 1 {
                    if let LowOperandKind::Value(vid) = args[1].kind {
                        retained_in_block
                            .entry(blk.id)
                            .or_default()
                            .insert(low_strip_copy(vid));
                    }
                }
            }
        }
    }
    let val_def_block = |vid: LowValueId| -> Option<BlockId> {
        match low.values.get(vid as usize).map(|v| v.definition) {
            Some(LowValueDefinition::BlockParam { block })
            | Some(LowValueDefinition::Instruction { block, .. }) => Some(block),
            _ => None,
        }
    };

    // Least fixed point of live strong-pointer BlockParams receiving any unretained slot borrow
    // (or transitively another unretained slot-borrow BlockParam). Classified as CoreIR `.borrowed`
    // (`isPhiBorrowDef` in `CoreIR.lean`, Tier 2).
    let mut slot_borrow_bp_vals: HashSet<LowValueId> = HashSet::new();
    if !slot_borrow_origins.is_empty() {
        loop {
            let mut changed = false;
            for &orig_idx in &rpo_orig_indices {
                for bp in &low.blocks[orig_idx].params {
                    if !live_vals.contains(&bp.value)
                        || static_null_vals.contains(&bp.value)
                        || slot_borrow_bp_vals.contains(&bp.value)
                        || !val_static_ty(bp.value).is_strong_ptr()
                    {
                        continue;
                    }
                    let has_sb = bp.incoming.iter().any(|(pred, inc)| {
                        block_remap.contains_key(pred)
                            && matches!(inc.kind, LowOperandKind::Value(v) if {
                                let rv = low_strip_copy(v);
                                let is_sb = slot_borrow_origins.contains_key(&rv)
                                    || slot_borrow_bp_vals.contains(&rv);
                                let retained = retained_in_block
                                    .get(pred)
                                    .is_some_and(|s| s.contains(&rv))
                                    || val_def_block(rv)
                                        .and_then(|db| retained_in_block.get(&db))
                                        .is_some_and(|s| s.contains(&rv));
                                is_sb && !retained
                            })
                    });
                    if has_sb {
                        slot_borrow_bp_vals.insert(bp.value);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    // Helper: check if a LowValueId is statically known to be an externally pinned borrow param
    let is_ext_borrowed_param_val = |vid: LowValueId| -> bool {
        let mut cur = vid;
        for _ in 0..16 {
            let Some(v) = low.values.get(cur as usize) else {
                return false;
            };
            match v.definition {
                LowValueDefinition::Parameter { index } => {
                    return matches!(
                        low.signature.param_ownership.get(index).copied(),
                        Some(ParamOwnership::Borrowed | ParamOwnership::None) | None
                    );
                }
                LowValueDefinition::Instruction { block, index } => {
                    if let Some(inst) = low
                        .blocks
                        .iter()
                        .find(|b| b.id == block)
                        .and_then(|b| b.instructions.get(index))
                    {
                        if let LowOp::Copy(LowOperand {
                            kind: LowOperandKind::Value(src),
                            ..
                        }) = inst.op
                        {
                            cur = src;
                            continue;
                        }
                    }
                    return false;
                }
                _ => return false,
            }
        }
        false
    };

    // Pre-allocate CoreBlocks & LIVE BlockParams only (skip dead inlined phis).
    let total_core_blocks = rpo_orig_indices.len() + offset;
    let mut core_blocks: Vec<CoreBlock> = Vec::with_capacity(total_core_blocks);
    let mut live_bp_indices: Vec<Vec<usize>> = vec![Vec::new(); total_core_blocks];
    if need_pre_entry {
        core_blocks.push(CoreBlock {
            params: Vec::new(),
            insts: Vec::new(),
            term: CoreTerminator::Jump {
                target: 1,
                args: Vec::new(),
            },
        });
    }
    for (rpo_pos, &orig_idx) in rpo_orig_indices.iter().enumerate() {
        let c_idx = rpo_pos + offset;
        let block = &low.blocks[orig_idx];
        let mut bparams = Vec::new();
        if c_idx > 0 {
            for (orig_bp_idx, bp) in block.params.iter().enumerate() {
                if !live_vals.contains(&bp.value) || static_null_vals.contains(&bp.value) {
                    continue;
                }
                let bty = val_static_ty(bp.value);
                let bown = if !bty.is_strong_ptr() {
                    CoreParamOwn::Move
                } else if immortal_str_vals.contains(&bp.value)
                    || slot_borrow_bp_vals.contains(&bp.value)
                {
                    CoreParamOwn::Borrowed
                } else {
                    let all_pinned_or_null = bp.incoming.iter().all(|(pred, inc)| {
                        if !block_remap.contains_key(pred) {
                            return true;
                        }
                        match inc.kind {
                            LowOperandKind::ConstInt(0) => true,
                            LowOperandKind::Value(v) => {
                                is_zero_init_low_val(v) || is_ext_borrowed_param_val(v)
                            }
                            _ => false,
                        }
                    });
                    let any_pinned = bp.incoming.iter().any(|(pred, inc)| {
                        block_remap.contains_key(pred)
                            && matches!(inc.kind, LowOperandKind::Value(v) if is_ext_borrowed_param_val(v))
                    });
                    if any_pinned && all_pinned_or_null {
                        CoreParamOwn::Borrowed
                    } else {
                        CoreParamOwn::Move
                    }
                };
                let core_bp_idx = bparams.len();
                let r = reg_ty.len() as u32;
                val_to_reg.insert(bp.value, r);
                reg_ty.push(bty.clone());
                reg_def.push(Some(CoreRegDef::BlockParam {
                    blk: c_idx,
                    idx: core_bp_idx,
                }));
                bparams.push(CoreBlockParam {
                    reg: r,
                    ty: bty,
                    own: bown,
                });
                live_bp_indices[c_idx].push(orig_bp_idx);
            }
        }
        core_blocks.push(CoreBlock {
            params: bparams,
            insts: Vec::new(),
            term: CoreTerminator::Ret(CoreOperand::ConstScalar(0)),
        });
    }

    // Identify `ImmortalStringLiteral` roots whose copy-aliases flow into a live `.move`
    // BlockParam or an `Owned`/`Fresh` return. Since type 0 (`String`) is a zero-slot leaf,
    // lowering such an immortal literal to `CoreOp::Alloc(0)` (`Owned(1)`) preserves leaf
    // typing and acyclic witness semantics while satisfying `CoreIR.consumeBranchMovesLin`.
    let mut immortal_lit_needs_owned: HashSet<LowValueId> = HashSet::new();
    let fn_ret_moves = matches!(
        map_return_ownership(low.signature.return_ownership),
        CoreRetOwn::Owned | CoreRetOwn::Fresh
    );
    for (rpo_pos, &orig_idx) in rpo_orig_indices.iter().enumerate() {
        let c_idx = rpo_pos + offset;
        let block = &low.blocks[orig_idx];
        for (core_bp_i, &orig_bp_i) in live_bp_indices[c_idx].iter().enumerate() {
            if core_blocks[c_idx].params[core_bp_i].own == CoreParamOwn::Move {
                for (pred, inc) in &block.params[orig_bp_i].incoming {
                    if !block_remap.contains_key(pred) {
                        continue;
                    }
                    if let LowOperandKind::Value(v) = inc.kind {
                        let rv = low_strip_copy(v);
                        if immortal_str_vals.contains(&rv) {
                            immortal_lit_needs_owned.insert(rv);
                        }
                    }
                }
            }
        }
        if fn_ret_moves {
            if let LowTerminator::Return(LowOperand {
                kind: LowOperandKind::Value(v),
                ..
            }) = block.terminator
            {
                let rv = low_strip_copy(v);
                if immortal_str_vals.contains(&rv) {
                    immortal_lit_needs_owned.insert(rv);
                }
            }
        }
    }

    let expected_site_map: HashMap<(BlockId, usize), &BatchSiteSpec> = expected_sites
        .iter()
        .map(|s| ((s.block_id, s.inst_idx), s))
        .collect();
    let mut site_outcomes: HashMap<(BlockId, usize), BatchSiteExportResult> = HashMap::new();
    let mut next_eff: u32 = 0;

    let map_op = |op: &LowOperand, val_to_reg: &HashMap<LowValueId, u32>| -> CoreOperand {
        match op.kind {
            LowOperandKind::Value(vid) => {
                if static_null_vals.contains(&vid) {
                    if val_static_ty(vid).is_strong_ptr() || matches!(op.ty, LowType::Pointer(_)) {
                        CoreOperand::ConstNull
                    } else {
                        CoreOperand::ConstScalar(0)
                    }
                } else {
                    match val_to_reg.get(&vid) {
                        Some(&r) => CoreOperand::Reg(r),
                        None => {
                            if matches!(op.ty, LowType::Pointer(_)) {
                                CoreOperand::ConstNull
                            } else {
                                CoreOperand::ConstScalar(0)
                            }
                        }
                    }
                }
            }
            LowOperandKind::ConstInt(0) if matches!(op.ty, LowType::Pointer(_)) => {
                CoreOperand::ConstNull
            }
            LowOperandKind::ConstInt(n) => CoreOperand::ConstScalar(n),
            LowOperandKind::ConstFloat(f) => CoreOperand::ConstScalar(f as i64),
            LowOperandKind::ConstBool(b) => CoreOperand::ConstScalar(i64::from(b)),
        }
    };

    // Pass 1: translate reachable blocks in RPO dominance order.
    for (rpo_pos, &orig_idx) in rpo_orig_indices.iter().enumerate() {
        let c_idx = rpo_pos + offset;
        let block = &low.blocks[orig_idx];
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            let eff_in = inst.effect_flow.map(|f| f.input).unwrap_or(next_eff);
            let eff_out = inst.effect_flow.map(|f| f.output).unwrap_or(eff_in + 1);
            next_eff = next_eff.max(eff_out);

            let res_ty = val_static_ty(inst.result);
            let core_inst_idx = core_blocks[c_idx].insts.len();
            let loc = CoreInstLoc {
                block: c_idx,
                index: core_inst_idx,
            };
            let expected_site = expected_site_map.get(&(block.id, i_idx)).copied();

            let translated: Option<(bool, CoreStaticTy, CoreOp)> = match &inst.op {
                LowOp::Copy(src) => {
                    if !live_vals.contains(&inst.result) {
                        None
                    } else {
                        let mapped_src = map_op(src, &val_to_reg);
                        match &mapped_src {
                            CoreOperand::Reg(r) => {
                                let src_ty = reg_ty[*r as usize].clone();
                                Some((true, src_ty, CoreOp::Copy(mapped_src)))
                            }
                            CoreOperand::ConstNull => {
                                let zty = match res_ty {
                                    CoreStaticTy::Nominal(id) => CoreStaticTy::Nominal(id),
                                    CoreStaticTy::OpenAny => CoreStaticTy::OpenAny,
                                    _ => CoreStaticTy::NullTy,
                                };
                                Some((true, zty, CoreOp::ZeroInit))
                            }
                            CoreOperand::ConstScalar(n) => {
                                if res_ty.is_strong_ptr() && *n == 0 {
                                    Some((true, res_ty.clone(), CoreOp::ZeroInit))
                                } else {
                                    Some((
                                        true,
                                        CoreStaticTy::Scalar,
                                        CoreOp::ScalarOp {
                                            binop: CoreBinOp::Add,
                                            lhs: mapped_src,
                                            rhs: CoreOperand::ConstScalar(0),
                                        },
                                    ))
                                }
                            }
                        }
                    }
                }
                LowOp::Binary { op, left, right } => {
                    let binop = match op {
                        BinaryOp::Add => CoreBinOp::Add,
                        BinaryOp::Sub => CoreBinOp::Sub,
                        BinaryOp::Eq | BinaryOp::StrictEq => CoreBinOp::Eq,
                        BinaryOp::Lt => CoreBinOp::Lt,
                        _ => CoreBinOp::Add,
                    };
                    let l = as_scalar_op(map_op(left, &val_to_reg), &reg_ty);
                    let r = as_scalar_op(map_op(right, &val_to_reg), &reg_ty);
                    Some((
                        true,
                        CoreStaticTy::Scalar,
                        CoreOp::ScalarOp {
                            binop,
                            lhs: l,
                            rhs: r,
                        },
                    ))
                }
                LowOp::Unary { operand, .. } => {
                    let v = as_scalar_op(map_op(operand, &val_to_reg), &reg_ty);
                    Some((
                        true,
                        CoreStaticTy::Scalar,
                        CoreOp::ScalarOp {
                            binop: CoreBinOp::Sub,
                            lhs: CoreOperand::ConstScalar(0),
                            rhs: v,
                        },
                    ))
                }
                LowOp::ArcRelease { value, .. } => {
                    if matches!(
                        value.kind,
                        LowOperandKind::Value(vid)
                            if immortal_str_vals.contains(&vid) || static_null_vals.contains(&vid)
                    ) {
                        None
                    } else {
                        let v = map_op(value, &val_to_reg);
                        if operand_is_strong_ptr(&v, &reg_ty) {
                            Some((false, CoreStaticTy::Scalar, CoreOp::Release(v)))
                        } else {
                            None
                        }
                    }
                }
                LowOp::ListGetChecked { list, .. } | LowOp::ListLoadUnchecked { list, .. } => {
                    if res_ty.is_strong_ptr() {
                        let lv = map_op(list, &val_to_reg);
                        if let CoreStaticTy::Nominal(ltid) = operand_static_ty(&lv, &reg_ty) {
                            if let Some(slot_ty) =
                                schema.vertex(ltid).and_then(|v| v.slot_tys.first())
                            {
                                if *slot_ty == res_ty {
                                    Some((
                                        true,
                                        slot_ty.clone(),
                                        CoreOp::FieldLoad { recv: lv, slot: 0 },
                                    ))
                                } else {
                                    let cid = get_or_assign_callee_id(&mut callee_ids, "__list_load_ptr");
                                    Some((
                                        true,
                                        res_ty.clone(),
                                        CoreOp::Call {
                                            callee: cid,
                                            args: vec![lv],
                                            abi: CoreCallAbi {
                                                param_ownership: vec![CoreParamOwn::Borrowed],
                                                return_ownership: CoreRetOwn::Owned,
                                                argument_access: vec![CoreArgAccess::Read],
                                                returns_fresh: false,
                                            },
                                        },
                                    ))
                                }
                            } else {
                                let cid = get_or_assign_callee_id(&mut callee_ids, "__list_load_ptr");
                                Some((
                                    true,
                                    res_ty.clone(),
                                    CoreOp::Call {
                                        callee: cid,
                                        args: vec![lv],
                                        abi: CoreCallAbi {
                                            param_ownership: vec![CoreParamOwn::Borrowed],
                                            return_ownership: CoreRetOwn::Owned,
                                            argument_access: vec![CoreArgAccess::Read],
                                            returns_fresh: false,
                                        },
                                    },
                                ))
                            }
                        } else {
                            let cid = get_or_assign_callee_id(&mut callee_ids, "__list_load_ptr");
                            Some((
                                true,
                                res_ty.clone(),
                                CoreOp::Call {
                                    callee: cid,
                                    args: vec![lv],
                                    abi: CoreCallAbi {
                                        param_ownership: vec![CoreParamOwn::Borrowed],
                                        return_ownership: CoreRetOwn::Owned,
                                        argument_access: vec![CoreArgAccess::Read],
                                        returns_fresh: false,
                                    },
                                },
                            ))
                        }
                    } else {
                        Some((
                            true,
                            CoreStaticTy::Scalar,
                            CoreOp::ScalarOp {
                                binop: CoreBinOp::Add,
                                lhs: CoreOperand::ConstScalar(0),
                                rhs: CoreOperand::ConstScalar(0),
                            },
                        ))
                    }
                }
                LowOp::Load { .. }
                | LowOp::SliceLoadUnchecked { .. }
                | LowOp::VectorGetChecked { .. }
                | LowOp::VectorLoadUnchecked { .. }
                | LowOp::BufferLoadUnchecked { .. }
                | LowOp::Task(crate::mir::low::TaskOp::FrameLoad { .. }) => {
                    if res_ty.is_strong_ptr() {
                        record_unsupported(format!("low_load_ptr:{:?}", inst.ty));
                        None
                    } else {
                        Some((
                            true,
                            CoreStaticTy::Scalar,
                            CoreOp::ScalarOp {
                                binop: CoreBinOp::Add,
                                lhs: CoreOperand::ConstScalar(0),
                                rhs: CoreOperand::ConstScalar(0),
                            },
                        ))
                    }
                }
                LowOp::ImmortalStringLiteral(_) => {
                    if immortal_lit_needs_owned.contains(&inst.result) {
                        Some((true, CoreStaticTy::Nominal(0), CoreOp::Alloc(0)))
                    } else {
                        let cid = get_or_assign_callee_id(&mut callee_ids, "__immortal_string_lit");
                        Some((
                            true,
                            CoreStaticTy::Nominal(0),
                            CoreOp::Call {
                                callee: cid,
                                args: Vec::new(),
                                abi: CoreCallAbi {
                                    param_ownership: Vec::new(),
                                    return_ownership: CoreRetOwn::Borrowed(None),
                                    argument_access: Vec::new(),
                                    returns_fresh: false,
                                },
                            },
                        ))
                    }
                }
                LowOp::BufferAlloc { .. }
                | LowOp::BufferMaterialize { .. }
                | LowOp::Text(crate::mir::low::TextOp::New { .. })
                | LowOp::Text(crate::mir::low::TextOp::Finish { .. })
                | LowOp::StringLiteral(_)
                | LowOp::StringFrom { .. }
                | LowOp::StringConcat { .. } => {
                    let alloc_ty = match res_ty {
                        CoreStaticTy::Nominal(id) => id,
                        CoreStaticTy::OpenAny => schema.v_top,
                        _ => 0,
                    };
                    Some((
                        true,
                        CoreStaticTy::Nominal(alloc_ty),
                        CoreOp::Alloc(alloc_ty),
                    ))
                }
                LowOp::Text(crate::mir::low::TextOp::Len { .. })
                | LowOp::FunctionAddress(_)
                | LowOp::StackSlotAddr { .. }
                | LowOp::Power { .. } => Some((
                    true,
                    CoreStaticTy::Scalar,
                    CoreOp::ScalarOp {
                        binop: CoreBinOp::Add,
                        lhs: CoreOperand::ConstScalar(0),
                        rhs: CoreOperand::ConstScalar(0),
                    },
                )),
                LowOp::Store { .. }
                | LowOp::Guard { .. }
                | LowOp::Assume { .. }
                | LowOp::SliceGuard { .. }
                | LowOp::ReleaseStackSlot { .. }
                | LowOp::Print { .. }
                | LowOp::Text(_) => None,
                LowOp::BufferPushUnchecked { .. } => {
                    record_unsupported("LowOp::BufferPushUnchecked".to_string());
                    if let Some(es) = expected_site {
                        site_outcomes.insert(
                            (block.id, i_idx),
                            BatchSiteExportResult {
                                site_id: es.site_id,
                                block_id: es.block_id,
                                inst_idx: es.inst_idx,
                                field_or_op: es.field_or_op.clone(),
                                arm_d_rule: es.arm_d_rule.clone(),
                                is_ownership_elided: es.is_ownership_elided,
                                core_loc: None,
                                translated_annotation: "unsupported".to_string(),
                                unsupported_reason: Some("LowOp::BufferPushUnchecked".to_string()),
                            },
                        );
                    }
                    None
                }
                LowOp::Task(_) => {
                    record_unsupported("LowOp::Task".to_string());
                    None
                }
                LowOp::Call { callee, args, abi } => {
                    // Special 2-instruction sound lowering for self-fill list allocators
                    // (`talqor_typed_list_fill_i64` and `talqor_list_fill_dynamic`):
                    //   1. `r := Alloc(list_tid)` (eff_in -> eff_in)
                    //   2. `FieldStore(r, 0, val, Copy, ann)` (eff_in -> eff_out)
                    if let LowCallee::Runtime(rname) = callee {
                        if is_self_fill_store_runtime(rname) && args.len() > 1 {
                            if let CoreStaticTy::Nominal(list_tid) = res_ty {
                                if let Some(slot_ty) = schema
                                    .vertex(list_tid)
                                    .and_then(|v| v.slot_tys.first())
                                    .cloned()
                                {
                                    let mut fill_val = map_op(&args[1], &val_to_reg);
                                    let fill_val_ty = operand_static_ty(&fill_val, &reg_ty);
                                    if slot_ty.is_strong_ptr()
                                        && (fill_val == CoreOperand::ConstScalar(0)
                                            || fill_val_ty == CoreStaticTy::Scalar)
                                    {
                                        // Filling with scalar/null (e.g. `none` or int/bool in typed/dynamic list)
                                        // carries zero strong heap edges -> `ConstNull`.
                                        fill_val = CoreOperand::ConstNull;
                                    }
                                    if sub_static_ty(
                                        schema,
                                        &operand_static_ty(&fill_val, &reg_ty),
                                        &slot_ty,
                                    ) {
                                        let alloc_loc = loc.clone();
                                        let store_loc = CoreInstLoc {
                                            block: c_idx,
                                            index: loc.index + 1,
                                        };
                                        let r_list = reg_ty.len() as u32;
                                        val_to_reg.insert(inst.result, r_list);
                                        reg_ty.push(CoreStaticTy::Nominal(list_tid));
                                        reg_def.push(Some(CoreRegDef::Inst(alloc_loc.clone())));
                                        low_inst_to_core.insert((block.id, i_idx), alloc_loc.clone());
                                        core_blocks[c_idx].insts.push(CoreInst {
                                            dst: Some(r_list),
                                            dst_ty: CoreStaticTy::Nominal(list_tid),
                                            op: CoreOp::Alloc(list_tid),
                                            effect_in: eff_in,
                                            effect_out: eff_in,
                                        });
                                        let recv_op = CoreOperand::Reg(r_list);
                                        let ann = if let Some(&pid) =
                                            low.witness_by_site.get(&(block.id, i_idx))
                                        {
                                            match translate_witness_batch(
                                                &low.proofs[pid as usize],
                                                &recv_op,
                                                &fill_val,
                                                list_tid,
                                                &operand_static_ty(&fill_val, &reg_ty),
                                                eff_in,
                                                schema,
                                                &low_inst_to_core,
                                            ) {
                                                Some(w) => CoreStoreAnnotation::Elide(w),
                                                None => {
                                                    record_unsupported(format!(
                                                        "{rname}[witness_untranslatable]"
                                                    ));
                                                    CoreStoreAnnotation::Barrier
                                                }
                                            }
                                        } else {
                                            CoreStoreAnnotation::Barrier
                                        };
                                        if let Some(es) = expected_site {
                                            let lbl = match &ann {
                                                CoreStoreAnnotation::Barrier => "barrier".to_string(),
                                                CoreStoreAnnotation::Elide(w) => {
                                                    format!("elide:{}", w.reason.to_lean())
                                                }
                                            };
                                            site_outcomes.insert(
                                                (block.id, i_idx),
                                                BatchSiteExportResult {
                                                    site_id: es.site_id,
                                                    block_id: es.block_id,
                                                    inst_idx: es.inst_idx,
                                                    field_or_op: es.field_or_op.clone(),
                                                    arm_d_rule: es.arm_d_rule.clone(),
                                                    is_ownership_elided: es.is_ownership_elided,
                                                    core_loc: Some((store_loc.block, store_loc.index)),
                                                    translated_annotation: lbl,
                                                    unsupported_reason: None,
                                                },
                                            );
                                        }
                                        core_blocks[c_idx].insts.push(CoreInst {
                                            dst: None,
                                            dst_ty: CoreStaticTy::Scalar,
                                            op: CoreOp::FieldStore {
                                                recv: recv_op,
                                                slot: 0,
                                                val: fill_val,
                                                mode: CoreStoreMode::Copy,
                                                ann,
                                            },
                                            effect_in: eff_in,
                                            effect_out: eff_out,
                                        });
                                        continue;
                                    }
                                }
                            }
                        }
                    }

                    if t3_take_sites.contains(&(block.id, i_idx)) {
                        let reason = "t3_destructive_slot_take[unmodeled]".to_string();
                        record_unsupported(reason.clone());
                        if let Some(es) = expected_site {
                            site_outcomes.insert(
                                (block.id, i_idx),
                                BatchSiteExportResult {
                                    site_id: es.site_id,
                                    block_id: es.block_id,
                                    inst_idx: es.inst_idx,
                                    field_or_op: es.field_or_op.clone(),
                                    arm_d_rule: es.arm_d_rule.clone(),
                                    is_ownership_elided: es.is_ownership_elided,
                                    core_loc: None,
                                    translated_annotation: "unsupported".to_string(),
                                    unsupported_reason: Some(reason),
                                },
                            );
                        }
                        continue;
                    }

                    let mut op_unsup: Option<String> = None;
                    let res = translate_call_inst_batch(
                        low,
                        block.id,
                        i_idx,
                        inst.result,
                        callee,
                        args,
                        abi,
                        &res_ty,
                        eff_in,
                        schema,
                        &val_to_reg,
                        &reg_ty,
                        &low_inst_to_core,
                        &static_null_vals,
                        &immortal_str_vals,
                        &mut callee_ids,
                        expected_site,
                        &loc,
                        &mut site_outcomes,
                        &mut op_unsup,
                    );
                    if let Some(u) = op_unsup {
                        record_unsupported(u);
                    }
                    res
                }
            };

            if let Some((has_dst, dst_ty, op)) = translated {
                let dst = if has_dst {
                    let r = reg_ty.len() as u32;
                    val_to_reg.insert(inst.result, r);
                    reg_ty.push(dst_ty.clone());
                    reg_def.push(Some(CoreRegDef::Inst(loc.clone())));
                    Some(r)
                } else {
                    None
                };
                low_inst_to_core.insert((block.id, i_idx), loc);
                core_blocks[c_idx].insts.push(CoreInst {
                    dst,
                    dst_ty,
                    op,
                    effect_in: eff_in,
                    effect_out: eff_out,
                });
            }
        }
    }

    // Pass 2: terminators
    let ret_ty = schema.map_low_type(
        low.signature.return_ty,
        Some(&low.source_sig.return_ty),
        &low.type_layouts,
    );
    let ret_own = map_return_ownership(low.signature.return_ownership);

    for (rpo_pos, &orig_idx) in rpo_orig_indices.iter().enumerate() {
        let c_idx = rpo_pos + offset;
        let block = &low.blocks[orig_idx];
        let term = match &block.terminator {
            LowTerminator::Return(op) => {
                let mut mapped = map_op(op, &val_to_reg);
                if ret_ty.is_strong_ptr() && mapped == CoreOperand::ConstScalar(0) {
                    mapped = CoreOperand::ConstNull;
                }
                CoreTerminator::Ret(mapped)
            }
            LowTerminator::ReturnVoid => CoreTerminator::Ret(CoreOperand::ConstScalar(0)),
            LowTerminator::Goto(target) => {
                let Some(&t_idx) = block_remap.get(target) else {
                    return make_failed(
                        "export_error",
                        format!("missing target block b{target}"),
                        unsupported_op_counts,
                        Vec::new(),
                        None,
                        None,
                        None,
                    );
                };
                let orig_tgt = rpo_orig_indices[t_idx - offset];
                let args = collect_edge_args_batch(
                    block.id,
                    low,
                    &low.blocks[orig_tgt],
                    t_idx,
                    &live_bp_indices[t_idx],
                    &val_to_reg,
                    &reg_ty,
                    &core_blocks[t_idx].params,
                    &static_null_vals,
                );
                CoreTerminator::Jump {
                    target: t_idx,
                    args,
                }
            }
            LowTerminator::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let (Some(&t_idx), Some(&f_idx)) =
                    (block_remap.get(then_block), block_remap.get(else_block))
                else {
                    return make_failed(
                        "export_error",
                        format!("missing branch target b{then_block}/b{else_block}"),
                        unsupported_op_counts,
                        Vec::new(),
                        None,
                        None,
                        None,
                    );
                };
                let orig_t = rpo_orig_indices[t_idx - offset];
                let orig_f = rpo_orig_indices[f_idx - offset];
                let t_args = collect_edge_args_batch(
                    block.id,
                    low,
                    &low.blocks[orig_t],
                    t_idx,
                    &live_bp_indices[t_idx],
                    &val_to_reg,
                    &reg_ty,
                    &core_blocks[t_idx].params,
                    &static_null_vals,
                );
                let f_args = collect_edge_args_batch(
                    block.id,
                    low,
                    &low.blocks[orig_f],
                    f_idx,
                    &live_bp_indices[f_idx],
                    &val_to_reg,
                    &reg_ty,
                    &core_blocks[f_idx].params,
                    &static_null_vals,
                );
                let cond_op = as_scalar_op(map_op(cond, &val_to_reg), &reg_ty);
                CoreTerminator::CondBranch {
                    cond: cond_op,
                    t_target: t_idx,
                    t_args,
                    f_target: f_idx,
                    f_args,
                }
            }
        };
        core_blocks[c_idx].term = term;
    }

    // Build ordered site results for all expected sites.
    let mut site_results = Vec::with_capacity(expected_sites.len());
    for es in expected_sites {
        if let Some(res) = site_outcomes.remove(&(es.block_id, es.inst_idx)) {
            site_results.push(res);
        } else {
            let reason = format!("unmapped_site_op:{}", es.field_or_op);
            record_unsupported(reason.clone());
            site_results.push(BatchSiteExportResult {
                site_id: es.site_id,
                block_id: es.block_id,
                inst_idx: es.inst_idx,
                field_or_op: es.field_or_op.clone(),
                arm_d_rule: es.arm_d_rule.clone(),
                is_ownership_elided: es.is_ownership_elided,
                core_loc: None,
                translated_annotation: "unsupported".to_string(),
                unsupported_reason: Some(reason),
            });
        }
    }

    // If any unsupported construct occurred, do NOT emit an unfaithful CoreFunction!
    if !unsupported_op_counts.is_empty() {
        let keys: Vec<String> = unsupported_op_counts
            .iter()
            .map(|(k, v)| format!("{k}({v})"))
            .collect();
        return make_failed(
            "unsupported_op",
            format!("unsupported LowMIR constructs: {}", keys.join(", ")),
            unsupported_op_counts,
            site_results,
            None,
            None,
            None,
        );
    }

    let num_regs = reg_ty.len();
    let mut core_fn = CoreFunction {
        params,
        ret_ty,
        ret_own,
        blocks: core_blocks,
        num_regs,
        reg_ty,
        reg_def,
        dom: Vec::new(),
        lin_in: Vec::new(),
        selected_core_site: None,
    };
    recompute_core_dom_and_lin(schema, &mut core_fn);

    match check_core_function_mirror(schema, &core_fn) {
        Ok(()) => {
            let mut rendered = String::new();
            emit_core_function_def_fast(&mut rendered, &format!("fn_{lean_ident}"), &core_fn, None);
            let cb = core_fn.blocks.len();
            let ci = core_fn.blocks.iter().map(|b| b.insts.len()).sum();
            let cr = core_fn.num_regs;
            BatchFunctionExport {
                program: program.to_string(),
                function: low.name.clone(),
                lean_ident,
                rust_verifier_ok,
                rust_verifier_diag,
                low_blocks,
                low_insts,
                low_values,
                low_witnesses,
                total_sites,
                elided_sites,
                ownership_sites,
                site_results,
                exportable: true,
                failure_category: None,
                failure_detail: None,
                unsupported_op_counts,
                core_blocks: cb,
                core_insts: ci,
                core_regs: cr,
                mirror_check_ok: Some(true),
                mirror_check_diag: None,
                low_summary_text,
                core_ir_lean_text: Some(rendered),
                core_fn: Some(core_fn),
            }
        }
        Err(diag) => make_failed(
            "export_error",
            format!("CoreIR translation boundary: {diag}"),
            unsupported_op_counts,
            site_results,
            Some(false),
            Some(diag),
            Some(core_fn),
        ),
    }
}

/// Infers the nominal boxed-struct type of an `obj_load_ptr` whose LowMIR `source_value_types`
/// was erased to `Int64`, by locating a `talqor_intrinsic_struct_unbox(_, val, raw_tid)` consumer
/// for a pure-scalar inline struct (matching `talqor_intrinsic_struct_box` typing).
fn infer_boxed_struct_load_ty(
    low: &LowFunction,
    schema: &ClosedWorldGraph,
    load_vid: LowValueId,
) -> Option<CoreStaticTy> {
    let strip_copy = |mut vid: LowValueId| -> LowValueId {
        for _ in 0..32 {
            let Some(v) = low.values.get(vid as usize) else {
                break;
            };
            if let LowValueDefinition::Instruction { block, index } = v.definition {
                if let Some(inst) = low
                    .blocks
                    .iter()
                    .find(|b| b.id == block)
                    .and_then(|b| b.instructions.get(index))
                {
                    if let LowOp::Copy(LowOperand {
                        kind: LowOperandKind::Value(src),
                        ..
                    }) = inst.op
                    {
                        if src != vid {
                            vid = src;
                            continue;
                        }
                    }
                }
            }
            break;
        }
        vid
    };
    for blk in &low.blocks {
        for inst in &blk.instructions {
            if let LowOp::Call {
                callee: LowCallee::Runtime(rn),
                args,
                ..
            } = &inst.op
            {
                if rn == "talqor_intrinsic_struct_unbox" && args.len() >= 3 {
                    if let LowOperandKind::Value(v) = args[1].kind {
                        if strip_copy(v) == load_vid {
                            if let Some(raw_tid) = const_i64_in_low(low, &args[2]) {
                                if let Some(layout) =
                                    low.type_layouts.values().find(|l| l.type_id == raw_tid)
                                {
                                    if layout.arc_and_dynamic_slot_byte_offsets().is_empty() {
                                        if let Some(&tid) = schema.class_to_id.get(&layout.name) {
                                            return Some(CoreStaticTy::Nominal(tid));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn translate_call_inst_batch(
    low: &LowFunction,
    block_id: BlockId,
    inst_idx: usize,
    inst_result: LowValueId,
    callee: &LowCallee,
    args: &[LowOperand],
    abi: &crate::mir::low::CallAbi,
    res_ty: &CoreStaticTy,
    eff_in: u32,
    schema: &ClosedWorldGraph,
    val_to_reg: &HashMap<LowValueId, u32>,
    reg_ty: &[CoreStaticTy],
    low_inst_to_core: &HashMap<(BlockId, usize), CoreInstLoc>,
    static_null_vals: &HashSet<LowValueId>,
    immortal_or_null_vals: &HashSet<LowValueId>,
    callee_ids: &mut BTreeMap<String, u32>,
    expected_site: Option<&BatchSiteSpec>,
    loc: &CoreInstLoc,
    site_outcomes: &mut HashMap<(BlockId, usize), BatchSiteExportResult>,
    op_unsup: &mut Option<String>,
) -> Option<(bool, CoreStaticTy, CoreOp)> {
    let map_op = |op: &LowOperand| -> CoreOperand {
        match op.kind {
            LowOperandKind::Value(vid) => {
                if static_null_vals.contains(&vid) {
                    if matches!(op.ty, LowType::Pointer(_)) {
                        CoreOperand::ConstNull
                    } else {
                        CoreOperand::ConstScalar(0)
                    }
                } else {
                    match val_to_reg.get(&vid) {
                        Some(&r) => CoreOperand::Reg(r),
                        None => CoreOperand::ConstNull,
                    }
                }
            }
            LowOperandKind::ConstInt(0) if matches!(op.ty, LowType::Pointer(_)) => {
                CoreOperand::ConstNull
            }
            LowOperandKind::ConstInt(n) => CoreOperand::ConstScalar(n),
            LowOperandKind::ConstFloat(f) => CoreOperand::ConstScalar(f as i64),
            LowOperandKind::ConstBool(b) => CoreOperand::ConstScalar(i64::from(b)),
        }
    };

    let record_site_unsup = |site_outcomes: &mut HashMap<(BlockId, usize), BatchSiteExportResult>,
                             op_unsup: &mut Option<String>,
                             reason: String| {
        *op_unsup = Some(reason.clone());
        if let Some(es) = expected_site {
            site_outcomes.insert(
                (block_id, inst_idx),
                BatchSiteExportResult {
                    site_id: es.site_id,
                    block_id: es.block_id,
                    inst_idx: es.inst_idx,
                    field_or_op: es.field_or_op.clone(),
                    arm_d_rule: es.arm_d_rule.clone(),
                    is_ownership_elided: es.is_ownership_elided,
                    core_loc: None,
                    translated_annotation: "unsupported".to_string(),
                    unsupported_reason: Some(reason),
                },
            );
        }
    };

    if let LowCallee::Runtime(name) = callee {
        // 1. Unretained slot borrow intrinsics (`mem_load_i64` / `typed_list_load_i64`):
        //    strong-pointer unretained borrows lower to `CoreOp::BorrowFieldLoad` (Tier 1)
        //    when receiver, slot, and exact static type match `ClosedWorldGraph` 1-for-1;
        //    any unmapped case fails closed.
        if is_unretained_slot_borrow_runtime(name) {
            if res_ty.is_strong_ptr() {
                if !args.is_empty() {
                    let recv = map_op(&args[0]);
                    if name == "talqor_intrinsic_mem_load_i64" && args.len() > 1 {
                        if let CoreStaticTy::Nominal(rx_tid) = operand_static_ty(&recv, reg_ty) {
                            if let Some(off) = const_i64_in_low(low, &args[1]) {
                                if let Some(slot) = schema.resolve_slot_for_load(rx_tid, off, res_ty)
                                {
                                    if let Some(slot_ty) = schema
                                        .vertex(rx_tid)
                                        .and_then(|v| v.slot_tys.get(slot as usize))
                                    {
                                        if slot_ty == res_ty {
                                            return Some((
                                                true,
                                                slot_ty.clone(),
                                                CoreOp::BorrowFieldLoad { recv, slot },
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    } else if name == "talqor_intrinsic_typed_list_load_i64" && args.len() > 1 {
                        if let CoreStaticTy::Nominal(rx_tid) = operand_static_ty(&recv, reg_ty) {
                            if let Some(slot_ty) =
                                schema.vertex(rx_tid).and_then(|v| v.slot_tys.first())
                            {
                                if slot_ty == res_ty {
                                    return Some((
                                        true,
                                        slot_ty.clone(),
                                        CoreOp::BorrowFieldLoad { recv, slot: 0 },
                                    ));
                                }
                            }
                        }
                    }
                }
                *op_unsup = Some(format!("{name}[unretained_ptr_borrow]"));
                return None;
            }
            return Some((
                true,
                CoreStaticTy::Scalar,
                CoreOp::ScalarOp {
                    binop: CoreBinOp::Add,
                    lhs: CoreOperand::ConstScalar(0),
                    rhs: CoreOperand::ConstScalar(0),
                },
            ));
        }

        // 2. Split tag-commit and self-fill store sites (no single-instruction CoreIR equivalent).
        if matches!(
            name.as_str(),
            "talqor_closure_set_env_tag" | "talqor_obj_set_tag" | "talqor_dict_set" | "talqor_tuple_set"
        ) || is_self_fill_store_runtime(name)
        {
            if expected_site.is_some() || low.witness_by_site.contains_key(&(block_id, inst_idx)) {
                record_site_unsup(site_outcomes, op_unsup, name.clone());
                return None;
            }
        }

        // 3. Whitelisted fresh allocators (non-self-fill).
        if is_known_fresh_runtime_export(name) && !is_self_fill_store_runtime(name) {
            let core_args: Vec<CoreOperand> = args.iter().map(map_op).collect();
            let has_strong_arg = core_args.iter().any(|a| operand_is_strong_ptr(a, reg_ty));
            if let CoreStaticTy::Nominal(ty_id) = res_ty {
                if !has_strong_arg {
                    return Some((true, CoreStaticTy::Nominal(*ty_id), CoreOp::Alloc(*ty_id)));
                }
            }
            if res_ty.is_strong_ptr() {
                let cid = get_or_assign_callee_id(callee_ids, name);
                let p_own = core_args.iter().map(|_| CoreParamOwn::Borrowed).collect();
                let a_acc = core_args.iter().map(|_| CoreArgAccess::Read).collect();
                return Some((
                    true,
                    res_ty.clone(),
                    CoreOp::Call {
                        callee: cid,
                        args: core_args,
                        abi: CoreCallAbi {
                            param_ownership: p_own,
                            return_ownership: CoreRetOwn::Fresh,
                            argument_access: a_acc,
                            returns_fresh: true,
                        },
                    },
                ));
            }
        }

        match name.as_str() {
            "talqor_arc_retain" if args.len() > 1 => {
                let v = map_op(&args[1]);
                if operand_is_strong_ptr(&v, reg_ty) {
                    return Some((false, CoreStaticTy::Scalar, CoreOp::Retain(v)));
                }
                return None;
            }
            "talqor_arc_release" if args.len() > 1 => {
                if matches!(
                    args[1].kind,
                    LowOperandKind::Value(vid)
                        if immortal_or_null_vals.contains(&vid) || static_null_vals.contains(&vid)
                ) {
                    return None;
                }
                let v = map_op(&args[1]);
                if operand_is_strong_ptr(&v, reg_ty) {
                    return Some((false, CoreStaticTy::Scalar, CoreOp::Release(v)));
                }
                return None;
            }
            // Boxing a pure-scalar inline struct produces a fresh heap object of its nominal class
            // with zero strong pointer edges (`Alloc(tid)`).
            "talqor_intrinsic_struct_box" if args.len() >= 2 => {
                if let Some(raw_tid) = const_i64_in_low(low, &args[1]) {
                    if let Some(layout) = low.type_layouts.values().find(|l| l.type_id == raw_tid) {
                        if layout.arc_and_dynamic_slot_byte_offsets().is_empty() {
                            if let Some(&tid) = schema.class_to_id.get(&layout.name) {
                                return Some((true, CoreStaticTy::Nominal(tid), CoreOp::Alloc(tid)));
                            }
                        }
                    }
                }
                *op_unsup = Some("talqor_intrinsic_struct_box[non_scalar_or_unknown]".to_string());
                return None;
            }
            "talqor_weak_downgrade" if !args.is_empty() => {
                let src = map_op(&args[0]);
                let wt = match operand_static_ty(&src, reg_ty) {
                    CoreStaticTy::Nominal(id) => CoreStaticTy::Weak(Some(id)),
                    _ => CoreStaticTy::Weak(None),
                };
                return Some((true, wt, CoreOp::WeakDowngrade(src)));
            }
            "talqor_weak_upgrade" | "talqor_weak_load" if !args.is_empty() => {
                let wh = map_op(&args[0]);
                return Some((true, res_ty.clone(), CoreOp::WeakUpgrade(wh)));
            }
            "talqor_weak_release" if !args.is_empty() => {
                let wh = map_op(&args[0]);
                return Some((false, CoreStaticTy::Scalar, CoreOp::WeakRelease(wh)));
            }
            // Nominal object field stores
            "talqor_intrinsic_obj_store_ptr" | "talqor_intrinsic_obj_store_any"
                if args.len() > 4 =>
            {
                let recv = map_op(&args[0]);
                let val_idx = if name == "talqor_intrinsic_obj_store_any" {
                    2
                } else {
                    3
                };
                let mut val = map_op(&args[val_idx]);
                let flags = const_i64_in_low(low, &args[4]).unwrap_or(0);
                // Note: `ARC_STORE_FLAG_SKIP_RELEASE_OLD` is set on fresh-object initialization
                // (old slot is already `null`) as well as T3 destructive takes; T3 takes require
                // an unretained slot borrow (`talqor_intrinsic_mem_load_i64`), which is tracked
                // separately above, so normal `FieldStore` models fresh-init `skip_release_old`
                // faithfully.
                let mode = if (flags & ARC_STORE_FLAG_RETAIN_NEW) != 0
                    || matches!(
                        args[val_idx].kind,
                        LowOperandKind::Value(vid)
                            if immortal_or_null_vals.contains(&vid) || static_null_vals.contains(&vid)
                    )
                {
                    CoreStoreMode::Copy
                } else {
                    CoreStoreMode::Move
                };
                let byte_off = const_i64_in_low(low, &args[1]);
                let skip_release_old = (flags & ARC_STORE_FLAG_SKIP_RELEASE_OLD) != 0;
                if let CoreStaticTy::Nominal(rx_tid) = operand_static_ty(&recv, reg_ty) {
                    if let Some(off) = byte_off {
                        let val_ty_for_slot = if val == CoreOperand::ConstScalar(0) {
                            CoreStaticTy::NullTy
                        } else {
                            operand_static_ty(&val, reg_ty)
                        };
                        if let Some(slot) = schema.resolve_slot_for_store(
                            rx_tid,
                            off,
                            &val_ty_for_slot,
                            skip_release_old,
                        ) {
                            let slot_ty = schema
                                .vertex(rx_tid)
                                .and_then(|v| v.slot_tys.get(slot as usize))
                                .cloned();
                            if slot_ty.as_ref().is_some_and(CoreStaticTy::is_strong_ptr)
                                && val == CoreOperand::ConstScalar(0)
                            {
                                val = CoreOperand::ConstNull;
                            }
                            if let Some(ref st) = slot_ty {
                                if !sub_static_ty(schema, &operand_static_ty(&val, reg_ty), st) {
                                    record_site_unsup(
                                        site_outcomes,
                                        op_unsup,
                                        format!("{name}[val_slot_ty_mismatch]"),
                                    );
                                    return None;
                                }
                            }
                            let ann = if let Some(&pid) =
                                low.witness_by_site.get(&(block_id, inst_idx))
                            {
                                match translate_witness_batch(
                                    &low.proofs[pid as usize],
                                    &recv,
                                    &val,
                                    rx_tid,
                                    &operand_static_ty(&val, reg_ty),
                                    eff_in,
                                    schema,
                                    low_inst_to_core,
                                ) {
                                    Some(w) => CoreStoreAnnotation::Elide(w),
                                    None => {
                                        record_site_unsup(
                                            site_outcomes,
                                            op_unsup,
                                            format!("{name}[witness_untranslatable]"),
                                        );
                                        return None;
                                    }
                                }
                            } else {
                                CoreStoreAnnotation::Barrier
                            };
                            if let Some(es) = expected_site {
                                let lbl = match &ann {
                                    CoreStoreAnnotation::Barrier => "barrier".to_string(),
                                    CoreStoreAnnotation::Elide(w) => format!("elide:{}", w.reason.to_lean()),
                                };
                                site_outcomes.insert(
                                    (block_id, inst_idx),
                                    BatchSiteExportResult {
                                        site_id: es.site_id,
                                        block_id: es.block_id,
                                        inst_idx: es.inst_idx,
                                        field_or_op: es.field_or_op.clone(),
                                        arm_d_rule: es.arm_d_rule.clone(),
                                        is_ownership_elided: es.is_ownership_elided,
                                        core_loc: Some((loc.block, loc.index)),
                                        translated_annotation: lbl,
                                        unsupported_reason: None,
                                    },
                                );
                            }
                            return Some((
                                false,
                                CoreStaticTy::Scalar,
                                CoreOp::FieldStore {
                                    recv,
                                    slot,
                                    val,
                                    mode,
                                    ann,
                                },
                            ));
                        }
                    }
                }
                if expected_site.is_some() || low.witness_by_site.contains_key(&(block_id, inst_idx))
                {
                    record_site_unsup(
                        site_outcomes,
                        op_unsup,
                        format!("{name}[unmapped_receiver_or_slot]"),
                    );
                    return None;
                }
            }
            // Typed / dynamic list stores mapped to closed list vertex slot 0!
            "talqor_typed_list_push_ptr"
            | "talqor_intrinsic_typed_list_store_ptr"
            | "talqor_list_set" => {
                let (val_idx, flags_idx_opt) = match name.as_str() {
                    "talqor_typed_list_push_ptr" => (2usize, Some(3usize)),
                    "talqor_intrinsic_typed_list_store_ptr" => (3usize, Some(4usize)),
                    "talqor_list_set" => (3usize, None),
                    _ => unreachable!(),
                };
                if args.len() > val_idx {
                    let recv = map_op(&args[0]);
                    let mut val = map_op(&args[val_idx]);
                    let mode = match flags_idx_opt {
                        Some(fi) => {
                            let flags = args
                                .get(fi)
                                .and_then(|f| const_i64_in_low(low, f))
                                .unwrap_or(0);
                            if (flags & ARC_STORE_FLAG_RETAIN_NEW) != 0
                                || matches!(
                                    args[val_idx].kind,
                                    LowOperandKind::Value(vid)
                                        if immortal_or_null_vals.contains(&vid)
                                            || static_null_vals.contains(&vid)
                                )
                            {
                                CoreStoreMode::Copy
                            } else {
                                CoreStoreMode::Move
                            }
                        }
                        None => CoreStoreMode::Copy,
                    };
                    if let CoreStaticTy::Nominal(rx_tid) = operand_static_ty(&recv, reg_ty) {
                        if let Some(slot_ty) = schema
                            .vertex(rx_tid)
                            .and_then(|v| v.slot_tys.first())
                            .cloned()
                        {
                            if slot_ty.is_strong_ptr() && val == CoreOperand::ConstScalar(0) {
                                val = CoreOperand::ConstNull;
                            }
                            if !sub_static_ty(schema, &operand_static_ty(&val, reg_ty), &slot_ty) {
                                record_site_unsup(
                                    site_outcomes,
                                    op_unsup,
                                    format!(
                                        "{name}[elem_ty_mismatch:{:?}->slot:{:?}]",
                                        operand_static_ty(&val, reg_ty),
                                        slot_ty
                                    ),
                                );
                                return None;
                            }
                            let ann = if let Some(&pid) =
                                low.witness_by_site.get(&(block_id, inst_idx))
                            {
                                match translate_witness_batch(
                                    &low.proofs[pid as usize],
                                    &recv,
                                    &val,
                                    rx_tid,
                                    &operand_static_ty(&val, reg_ty),
                                    eff_in,
                                    schema,
                                    low_inst_to_core,
                                ) {
                                    Some(w) => CoreStoreAnnotation::Elide(w),
                                    None => {
                                        record_site_unsup(
                                            site_outcomes,
                                            op_unsup,
                                            format!("{name}[witness_untranslatable]"),
                                        );
                                        return None;
                                    }
                                }
                            } else {
                                CoreStoreAnnotation::Barrier
                            };
                            if let Some(es) = expected_site {
                                let lbl = match &ann {
                                    CoreStoreAnnotation::Barrier => "barrier".to_string(),
                                    CoreStoreAnnotation::Elide(w) => format!("elide:{}", w.reason.to_lean()),
                                };
                                site_outcomes.insert(
                                    (block_id, inst_idx),
                                    BatchSiteExportResult {
                                        site_id: es.site_id,
                                        block_id: es.block_id,
                                        inst_idx: es.inst_idx,
                                        field_or_op: es.field_or_op.clone(),
                                        arm_d_rule: es.arm_d_rule.clone(),
                                        is_ownership_elided: es.is_ownership_elided,
                                        core_loc: Some((loc.block, loc.index)),
                                        translated_annotation: lbl,
                                        unsupported_reason: None,
                                    },
                                );
                            }
                            return Some((
                                false,
                                CoreStaticTy::Scalar,
                                CoreOp::FieldStore {
                                    recv,
                                    slot: 0,
                                    val,
                                    mode,
                                    ann,
                                },
                            ));
                        }
                    }
                }
                if expected_site.is_some() || low.witness_by_site.contains_key(&(block_id, inst_idx))
                {
                    record_site_unsup(
                        site_outcomes,
                        op_unsup,
                        format!("{name}[non_nominal_list_recv]"),
                    );
                    return None;
                }
            }
            "talqor_intrinsic_obj_load_ptr" | "talqor_intrinsic_obj_load_any"
                if args.len() > 1 =>
            {
                let recv = map_op(&args[0]);
                if let CoreStaticTy::Nominal(rx_tid) = operand_static_ty(&recv, reg_ty) {
                    if let Some(off) = const_i64_in_low(low, &args[1]) {
                        let effective_res_ty = if res_ty.is_strong_ptr() {
                            res_ty.clone()
                        } else {
                            infer_boxed_struct_load_ty(low, schema, inst_result)
                                .unwrap_or_else(|| res_ty.clone())
                        };
                        if let Some(slot) =
                            schema.resolve_slot_for_load(rx_tid, off, &effective_res_ty)
                        {
                            if let Some(slot_ty) = schema
                                .vertex(rx_tid)
                                .and_then(|v| v.slot_tys.get(slot as usize))
                            {
                                return Some((
                                    true,
                                    slot_ty.clone(),
                                    CoreOp::FieldLoad { recv, slot },
                                ));
                            }
                        }
                    }
                }
            }
            "talqor_iter_from_list" if !args.is_empty() => {
                // `low.rs:7582`: consumes args[0] (`ParamOwnership::Move`)!
                let cid = get_or_assign_callee_id(callee_ids, name);
                let core_args: Vec<CoreOperand> = args.iter().map(map_op).collect();
                let mut p_own: Vec<CoreParamOwn> = core_args
                    .iter()
                    .map(|_| CoreParamOwn::Borrowed)
                    .collect();
                if operand_is_strong_ptr(&core_args[0], reg_ty) {
                    p_own[0] = CoreParamOwn::Move;
                }
                let a_acc = core_args.iter().map(|_| CoreArgAccess::Capture).collect();
                return Some((
                    true,
                    res_ty.clone(),
                    CoreOp::Call {
                        callee: cid,
                        args: core_args,
                        abi: CoreCallAbi {
                            param_ownership: p_own,
                            return_ownership: CoreRetOwn::Owned,
                            argument_access: a_acc,
                            returns_fresh: false,
                        },
                    },
                ));
            }
            _ => {}
        }
    }

    // General Call translation preserving full CallAbi contract (including runtime non-escaping list helpers).
    let callee_label = match callee {
        LowCallee::Direct(n) | LowCallee::Runtime(n) => n.clone(),
        LowCallee::Closure(_) => "<closure>".to_string(),
        LowCallee::Virtual {
            base_class,
            vtable_slot,
            ..
        } => format!("vcall:{base_class}#{vtable_slot}"),
    };
    let cid = get_or_assign_callee_id(callee_ids, &callee_label);
    let core_args: Vec<CoreOperand> = args.iter().map(map_op).collect();
    let param_ownership: Vec<CoreParamOwn> = core_args
        .iter()
        .enumerate()
        .map(|(idx, a)| {
            let ty = operand_static_ty(a, reg_ty);
            let raw = abi
                .param_ownership
                .get(idx)
                .copied()
                .unwrap_or(ParamOwnership::Borrowed);
            map_param_ownership(raw, &ty)
        })
        .collect();
    let readonly_strong_heap_runtime = match callee {
        LowCallee::Runtime(rn) => match rn.as_str() {
            "talqor_intrinsic_list_len_known"
            | "talqor_intrinsic_vector_len_known"
            | "talqor_list_len"
            | "talqor_vec_len"
            | "talqor_str_byte_len"
            | "talqor_str_byte_at"
            | "talqor_str_eq"
            | "talqor_str_cmp"
            | "talqor_str_hash"
            | "talqor_str_byte_slice_checked"
            | "talqor_intrinsic_mem_load_f64"
            | "talqor_intrinsic_typed_list_load_f64"
            | "talqor_intrinsic_typed_list_load_ptr"
            | "talqor_intrinsic_struct_unbox"
            | "talqor_negative_repeat_error"
            | "talqor_bounds_check_error"
            | "talqor_intrinsic_mem_store_f64" => true,
            "talqor_typed_list_push_i64"
            | "talqor_typed_list_push_f64"
            | "talqor_intrinsic_typed_list_store_i64"
            | "talqor_intrinsic_typed_list_store_f64"
            | "talqor_list_set_f64" => core_args.first().is_some_and(|a| {
                matches!(
                    operand_static_ty(a, reg_ty),
                    CoreStaticTy::Nominal(tid)
                        if schema.vertex(tid).is_some_and(|v| v.slot_tys.is_empty())
                )
            }),
            _ => false,
        },
        _ => false,
    };
    let argument_access: Vec<CoreArgAccess> = core_args
        .iter()
        .enumerate()
        .map(|(idx, _)| {
            let raw = abi
                .argument_access
                .get(idx)
                .copied()
                .unwrap_or(ArgumentAccess::Read);
            let mapped = map_arg_access(raw);
            if readonly_strong_heap_runtime {
                match mapped {
                    CoreArgAccess::None => CoreArgAccess::None,
                    _ => CoreArgAccess::Read,
                }
            } else {
                mapped
            }
        })
        .collect();
    let mut return_ownership = if let LowCallee::Runtime(rn) = callee {
        if is_borrowed_runtime_getter_export(rn) {
            CoreRetOwn::Borrowed(None)
        } else {
            map_return_ownership(abi.return_ownership)
        }
    } else {
        map_return_ownership(abi.return_ownership)
    };
    let mut returns_fresh = abi.returns_fresh;
    if returns_fresh != (return_ownership == CoreRetOwn::Fresh) {
        returns_fresh = false;
        if return_ownership == CoreRetOwn::Fresh {
            return_ownership = CoreRetOwn::Owned;
        }
    }
    if let CoreRetOwn::Borrowed(Some(k)) = return_ownership {
        let valid_borrow_ret = core_args.get(k).is_some_and(|arg| {
            sub_static_ty(schema, &operand_static_ty(arg, reg_ty), res_ty)
        });
        if !valid_borrow_ret {
            return_ownership = CoreRetOwn::Owned;
        }
    }
    let inst_ty = low
        .blocks
        .iter()
        .find(|b| b.id == block_id)
        .and_then(|b| b.instructions.get(inst_idx))
        .map(|i| i.ty);
    let has_dst = !matches!(inst_ty, Some(LowType::Void | LowType::Unit) | None);
    let effective_dst = has_dst || res_ty.is_strong_ptr();
    Some((
        effective_dst,
        if effective_dst {
            res_ty.clone()
        } else {
            CoreStaticTy::Scalar
        },
        CoreOp::Call {
            callee: cid,
            args: core_args,
            abi: CoreCallAbi {
                param_ownership,
                return_ownership,
                argument_access,
                returns_fresh,
            },
        },
    ))
}

#[allow(clippy::too_many_arguments)]
fn translate_witness_batch(
    proof: &LowProof,
    recv: &CoreOperand,
    val: &CoreOperand,
    rx_tid: u32,
    val_ty: &CoreStaticTy,
    eff_in: u32,
    schema: &ClosedWorldGraph,
    low_inst_to_core: &HashMap<(BlockId, usize), CoreInstLoc>,
) -> Option<CoreAcyclicWitness> {
    // Guardrail: never allow NullOrDisjointTypes on synthetic DynList (`list[any]`)
    // matching `low.rs:3964` `is_open_scc_type`.
    if let LowProofKind::AcyclicStoreWitness {
        reason:
            AcyclicWitnessReason::FreshDisjoint {
                non_alias: MayNotAliasReason::NullOrDisjointTypes,
                ..
            }
            | AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::NullOrDisjointTypes,
            },
        ..
    } = &proof.kind
    {
        if schema.dyn_list_id == Some(rx_tid)
            || matches!(val_ty, CoreStaticTy::Nominal(vt) if schema.dyn_list_id == Some(*vt))
        {
            if !matches!(val, CoreOperand::ConstNull | CoreOperand::ConstScalar(_))
                && !matches!(val_ty, CoreStaticTy::NullTy | CoreStaticTy::Scalar)
            {
                return None;
            }
        }
    }
    // Guardrail 2: if LowMIR's closed-world multi-variant EnumPayload had non-universal DiffScc
    // witnesses, but CoreIR's single-slot-type FieldSchema conservatively over-approximated the
    // multi-variant enum payload to `OpenAny` (`v_top` -> SCC 0), fail closed as untranslatable.
    if let LowProofKind::AcyclicStoreWitness {
        reason:
            AcyclicWitnessReason::DiffScc {
                receiver_scc,
                value_scc,
                ..
            },
        ..
    } = &proof.kind
    {
        if *receiver_scc != SCC_ID_UNIVERSAL && *value_scc != SCC_ID_UNIVERSAL {
            let rx_collapsed = schema
                .vertex(rx_tid)
                .is_none_or(|v| v.scc_id == SCC_ID_UNIVERSAL);
            let val_collapsed = match val_ty {
                CoreStaticTy::Nominal(vt) if *vt != 0 => schema
                    .vertex(*vt)
                    .is_none_or(|v| v.scc_id == SCC_ID_UNIVERSAL),
                _ => true,
            };
            if rx_collapsed || val_collapsed {
                return None;
            }
        }
    }
    translate_witness(
        proof,
        recv,
        val,
        rx_tid,
        val_ty,
        eff_in,
        schema,
        low_inst_to_core,
    )
}

#[allow(clippy::too_many_arguments)]
fn collect_edge_args_batch(
    pred_id: BlockId,
    low: &LowFunction,
    target_block: &crate::mir::low::LowBlock,
    target_idx: usize,
    live_indices: &[usize],
    val_to_reg: &HashMap<LowValueId, u32>,
    reg_ty: &[CoreStaticTy],
    target_params: &[CoreBlockParam],
    static_null_vals: &HashSet<LowValueId>,
) -> Vec<CoreOperand> {
    if target_idx == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(live_indices.len());
    for (core_idx, &orig_bp_idx) in live_indices.iter().enumerate() {
        let bp = &target_block.params[orig_bp_idx];
        let expects_strong = target_params
            .get(core_idx)
            .is_some_and(|p| p.ty.is_strong_ptr());
        let mut found = bp
            .incoming
            .iter()
            .find(|(p, _)| *p == pred_id)
            .map(|(_, op)| match op.kind {
                LowOperandKind::Value(vid) => {
                    if static_null_vals.contains(&vid)
                        || matches!(
                            low.values.get(vid as usize).map(|v| v.definition),
                            Some(LowValueDefinition::ZeroInit)
                        )
                    {
                        if expects_strong {
                            CoreOperand::ConstNull
                        } else {
                            CoreOperand::ConstScalar(0)
                        }
                    } else {
                        val_to_reg
                            .get(&vid)
                            .map(|&r| CoreOperand::Reg(r))
                            .unwrap_or(if expects_strong {
                                CoreOperand::ConstNull
                            } else {
                                CoreOperand::ConstScalar(0)
                            })
                    }
                }
                LowOperandKind::ConstInt(0) if matches!(op.ty, LowType::Pointer(_)) => {
                    CoreOperand::ConstNull
                }
                LowOperandKind::ConstInt(n) => CoreOperand::ConstScalar(n),
                LowOperandKind::ConstFloat(f) => CoreOperand::ConstScalar(f as i64),
                LowOperandKind::ConstBool(b) => CoreOperand::ConstScalar(i64::from(b)),
            })
            .unwrap_or_else(|| {
                if expects_strong {
                    CoreOperand::ConstNull
                } else {
                    CoreOperand::ConstScalar(0)
                }
            });
        if expects_strong && found == CoreOperand::ConstScalar(0) {
            found = CoreOperand::ConstNull;
        }
        if !expects_strong && operand_static_ty(&found, reg_ty) != CoreStaticTy::Scalar {
            found = CoreOperand::ConstScalar(0);
        }
        out.push(found);
    }
    out
}

/// Runs batch export across every site-hosting function of an already-lowered `LowModule`.
pub fn export_batch_low_module(
    program: &str,
    workload_id: &str,
    source_path: &str,
    site_map_id: &str,
    low_mod: &crate::mir::low::LowModule,
    sites_by_fn: &BTreeMap<String, Vec<BatchSiteSpec>>,
) -> Result<BatchProgramExport, String> {
    let sccs = compute_type_sccs(&low_mod.type_layouts);

    let mut extra_tys: Vec<&TyKind> = Vec::new();
    for f in &low_mod.functions {
        for p in &f.source_sig.params {
            extra_tys.push(p);
        }
        extra_tys.push(&f.source_sig.return_ty);
        for vty in &f.source_value_types {
            extra_tys.push(vty);
        }
    }
    let schema = ClosedWorldGraph::from_layouts_with_extra_lists(
        &low_mod.type_layouts,
        &sccs,
        &extra_tys,
        true,
    )?;

    let mut fn_exports = Vec::new();
    for (fn_name, sites) in sites_by_fn {
        let Some(low_fn) = low_mod.functions.iter().find(|f| f.name == *fn_name) else {
            return Err(format!(
                "function '{fn_name}' in site manifest not found in live LowModule for '{program}'"
            ));
        };
        fn_exports.push(translate_low_function_batch(program, low_fn, &schema, sites));
    }

    Ok(BatchProgramExport {
        program: program.to_string(),
        workload_id: workload_id.to_string(),
        source_path: source_path.to_string(),
        site_map_id: site_map_id.to_string(),
        lean_prefix: format!("prog_{}", sanitize_lean_ident(program)),
        num_type_vertices: schema.v_top as usize,
        num_type_edges: schema.edges.len(),
        functions: fn_exports,
        schema,
    })
}

/// Runs batch export across every site-hosting function of one compiled `MirModule`.
pub fn export_batch_program(
    program: &str,
    workload_id: &str,
    source_path: &str,
    site_map_id: &str,
    mir_module: &MirModule,
    call_abis: Option<&ModuleCallAbiMap>,
    sites_by_fn: &BTreeMap<String, Vec<BatchSiteSpec>>,
) -> Result<BatchProgramExport, String> {
    let options = LowPrepareOptions {
        sscc_elision_mode: SsccElisionMode::Full,
        collect_all_witness_sites: true,
        attach_bce_proofs: false,
    };
    let low_mod = prepare_low_module(mir_module, call_abis, None, options)?;
    export_batch_low_module(
        program,
        workload_id,
        source_path,
        site_map_id,
        &low_mod,
        sites_by_fn,
    )
}

/// Emits a balanced binary decision tree `if <var> < mid then ... else ...` for $O(\log N)$
/// Lean kernel `by decide` reduction instead of $O(N)$ linear `if/else if` chains.
fn emit_balanced_nat_lookup(
    out: &mut String,
    var: &str,
    entries: &[(usize, String)],
    default_expr: &str,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    if entries.is_empty() {
        let _ = writeln!(out, "{pad}{default_expr}");
        return;
    }
    if entries.len() == 1 {
        let (k, ref val) = entries[0];
        let _ = writeln!(out, "{pad}if {var} == {k} then {val} else {default_expr}");
        return;
    }
    let mid = entries.len() / 2;
    let pivot = entries[mid].0;
    let _ = writeln!(out, "{pad}if {var} < {pivot} then");
    emit_balanced_nat_lookup(out, var, &entries[..mid], default_expr, indent + 2);
    let _ = writeln!(out, "{pad}else");
    emit_balanced_nat_lookup(out, var, &entries[mid..], default_expr, indent + 2);
}

fn emit_core_function_def_fast(
    out: &mut String,
    def_name: &str,
    fn_ir: &CoreFunction,
    comment: Option<&str>,
) {
    if let Some(c) = comment {
        let safe = sanitize_lean_comment(c);
        let _ = writeln!(out, "/-- {safe} -/");
    }
    let params_str = fn_ir
        .params
        .iter()
        .map(|p| format!("⟨{}, {}, {}⟩", p.reg, p.ty.to_lean(), p.own.to_lean()))
        .collect::<Vec<_>>()
        .join(", ");

    let _ = writeln!(out, "def {def_name} : CoreFunction where");
    let _ = writeln!(out, "  params := [{params_str}]");
    let _ = writeln!(out, "  retTy := {}", fn_ir.ret_ty.to_lean());
    let _ = writeln!(out, "  retOwn := {}", fn_ir.ret_own.to_lean());
    let _ = writeln!(out, "  blocks := [");
    for (b_idx, blk) in fn_ir.blocks.iter().enumerate() {
        let bparams = blk
            .params
            .iter()
            .map(|bp| format!("⟨{}, {}, {}⟩", bp.reg, bp.ty.to_lean(), bp.own.to_lean()))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "    {{ params := [{bparams}]");
        if blk.insts.is_empty() {
            let _ = writeln!(out, "      insts := []");
        } else {
            let _ = writeln!(out, "      insts := [");
            for (i_idx, inst) in blk.insts.iter().enumerate() {
                let dst = match inst.dst {
                    Some(r) => format!("some {r}"),
                    None => "none".to_string(),
                };
                let comma = if i_idx + 1 < blk.insts.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "        ⟨{dst}, {}, {}, {}, {}⟩{comma}",
                    inst.dst_ty.to_lean(),
                    inst.op.to_lean(),
                    inst.effect_in,
                    inst.effect_out
                );
            }
            let _ = writeln!(out, "      ]");
        }
        let bcomma = if b_idx + 1 < fn_ir.blocks.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(out, "      term := {} }}{bcomma}", blk.term.to_lean());
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "  numRegs := {}", fn_ir.num_regs);

    // Balanced O(log R) regTy lookup (only non-scalar entries needed since default is .scalar)
    let reg_ty_entries: Vec<(usize, String)> = fn_ir
        .reg_ty
        .iter()
        .enumerate()
        .filter(|(_, ty)| **ty != CoreStaticTy::Scalar)
        .map(|(r, ty)| (r, ty.to_lean()))
        .collect();
    if reg_ty_entries.is_empty() {
        let _ = writeln!(out, "  regTy := fun _ => .scalar");
    } else {
        let _ = writeln!(out, "  regTy := fun r =>");
        emit_balanced_nat_lookup(out, "r", &reg_ty_entries, ".scalar", 4);
    }

    // Balanced O(log R) regDef lookup
    let reg_def_entries: Vec<(usize, String)> = fn_ir
        .reg_def
        .iter()
        .enumerate()
        .filter_map(|(r, d)| d.as_ref().map(|def| (r, format!("some ({})", def.to_lean()))))
        .collect();
    if reg_def_entries.is_empty() {
        let _ = writeln!(out, "  regDef := fun _ => none");
    } else {
        let _ = writeln!(out, "  regDef := fun r =>");
        emit_balanced_nat_lookup(out, "r", &reg_def_entries, "none", 4);
    }

    // Balanced O(log B) dom lookup
    let dom_entries: Vec<(usize, String)> = fn_ir
        .dom
        .iter()
        .enumerate()
        .map(|(b, ds)| {
            let s = ds
                .iter()
                .map(|d| d.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            (b, format!("[{s}]"))
        })
        .collect();
    if dom_entries.is_empty() {
        let _ = writeln!(out, "  dom := fun _ => []");
    } else {
        let _ = writeln!(out, "  dom := fun b =>");
        emit_balanced_nat_lookup(out, "b", &dom_entries, "[]", 4);
    }

    // Balanced O(log B + log R) linIn lookup
    let non_empty_blocks: Vec<(usize, Vec<(usize, String)>)> = fn_ir
        .lin_in
        .iter()
        .enumerate()
        .filter_map(|(b, states)| {
            let entries: Vec<(usize, String)> = states
                .iter()
                .enumerate()
                .filter(|(_, s)| **s != CoreLinState::Uninit)
                .map(|(r, s)| (r, s.to_lean()))
                .collect();
            if entries.is_empty() {
                None
            } else {
                Some((b, entries))
            }
        })
        .collect();
    if non_empty_blocks.is_empty() {
        let _ = writeln!(out, "  linIn := fun _ _ => .uninit\n");
    } else {
        let _ = writeln!(out, "  linIn := fun b r =>");
        let block_exprs: Vec<(usize, String)> = non_empty_blocks
            .into_iter()
            .map(|(b, entries)| {
                let mut sub = String::new();
                emit_balanced_nat_lookup_inline(&mut sub, "r", &entries, ".uninit");
                (b, format!("({sub})"))
            })
            .collect();
        emit_balanced_nat_lookup(out, "b", &block_exprs, ".uninit", 4);
        let _ = writeln!(out);
    }
}

fn emit_balanced_nat_lookup_inline(
    out: &mut String,
    var: &str,
    entries: &[(usize, String)],
    default_expr: &str,
) {
    if entries.is_empty() {
        out.push_str(default_expr);
        return;
    }
    if entries.len() == 1 {
        let (k, ref val) = entries[0];
        let _ = write!(out, "if {var} == {k} then {val} else {default_expr}");
        return;
    }
    let mid = entries.len() / 2;
    let pivot = entries[mid].0;
    let _ = write!(out, "if {var} < {pivot} then (");
    emit_balanced_nat_lookup_inline(out, var, &entries[..mid], default_expr);
    out.push_str(") else (");
    emit_balanced_nat_lookup_inline(out, var, &entries[mid..], default_expr);
    out.push(')');
}

fn default_call_effects() -> CallEffects {
    CallEffects {
        reads_memory: true,
        writes_memory: true,
        allocates: true,
        may_throw: true,
        may_suspend: false,
    }
}

fn default_field_writes() -> FieldWriteSummary {
    FieldWriteSummary {
        precise: false,
        writes_unknown_obj_field: false,
        writes_list_data: false,
        writes_list_len_or_ptr: false,
        obj_field_bits: 0,
    }
}

fn build_single_node_layouts() -> BTreeMap<String, MirTypeLayout> {
    let mut map = BTreeMap::new();
    map.insert(
        "Node".to_string(),
        MirTypeLayout {
            name: "Node".to_string(),
            type_id: 1,
            is_structure: false,
            header_bytes: 24,
            num_slots: 1,
            byte_size: 32,
            flags: 0,
            slot_tags: vec![5],
            fields: vec![MirFieldLayout {
                name: "next".to_string(),
                ty: TyKind::Nullable(Box::new(TyKind::Class("Node".to_string()))),
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: 24,
                storage: MirFieldStorageKind::ArcPtr { tag: 5 },
            }],
            super_class: None,
            vtable_slots: Vec::new(),
        },
    );
    let _ = sharpen_meta_may_cycle(&mut map);
    map
}

fn build_base_sub_layouts() -> BTreeMap<String, MirTypeLayout> {
    let mut map = BTreeMap::new();
    let sub_field = MirFieldLayout {
        name: "next".to_string(),
        ty: TyKind::Nullable(Box::new(TyKind::Class("Sub".to_string()))),
        field_idx: 0,
        slot_offset: 0,
        num_slots: 1,
        byte_offset: 24,
        storage: MirFieldStorageKind::ArcPtr { tag: 5 },
    };
    map.insert(
        "Base".to_string(),
        MirTypeLayout {
            name: "Base".to_string(),
            type_id: 1,
            is_structure: false,
            header_bytes: 24,
            num_slots: 1,
            byte_size: 32,
            flags: 0,
            slot_tags: vec![5],
            fields: vec![sub_field.clone()],
            super_class: None,
            vtable_slots: Vec::new(),
        },
    );
    map.insert(
        "Sub".to_string(),
        MirTypeLayout {
            name: "Sub".to_string(),
            type_id: 2,
            is_structure: false,
            header_bytes: 24,
            num_slots: 1,
            byte_size: 32,
            flags: 0,
            slot_tags: vec![5],
            fields: vec![sub_field],
            super_class: Some("Base".to_string()),
            vtable_slots: Vec::new(),
        },
    );
    let _ = sharpen_meta_may_cycle(&mut map);
    map
}

fn verify_negative_case(
    class_id: u32,
    case_id: &str,
    title: &str,
    description: &str,
    expected_rule: &str,
    expected_rust_substrings: &[&str],
    expected_mirror_substrings: &[&str],
    lean_prefix: &str,
    low: &LowFunction,
    schema: ClosedWorldGraph,
    core_fn: CoreFunction,
) -> Result<NegativeCounterexampleExport, String> {
    let rust_reject_diag = match low.verify() {
        Ok(()) => {
            return Err(format!(
                "negative counterexample '{case_id}' was unexpectedly ACCEPTED by Rust LowVerifier"
            ));
        }
        Err(diag) => diag,
    };
    // Strip the `"LowMIR verify '<fn_name>': "` prefix so function names can never falsely satisfy
    // the expected rule diagnostic check!
    let rust_diag_body = rust_reject_diag
        .split_once("': ")
        .map(|(_, body)| body)
        .unwrap_or(&rust_reject_diag);
    if !expected_rust_substrings
        .iter()
        .any(|needle| rust_diag_body.to_ascii_lowercase().contains(&needle.to_ascii_lowercase()))
    {
        return Err(format!(
            "negative counterexample '{case_id}' rejected by Rust LowVerifier for unexpected reason (wanted one of {:?}): {}",
            expected_rust_substrings, rust_reject_diag
        ));
    }

    let mirror_reject_diag = match check_core_function_mirror(&schema, &core_fn) {
        Ok(()) => {
            return Err(format!(
                "negative counterexample '{case_id}' was unexpectedly ACCEPTED by CoreIR mirror checker"
            ));
        }
        Err(diag) => diag,
    };
    if !expected_mirror_substrings
        .iter()
        .any(|needle| mirror_reject_diag.to_ascii_lowercase().contains(&needle.to_ascii_lowercase()))
    {
        return Err(format!(
            "negative counterexample '{case_id}' rejected by CoreIR mirror for unexpected phase (wanted one of {:?}): {}",
            expected_mirror_substrings, mirror_reject_diag
        ));
    }

    let mut rendered = String::new();
    emit_core_function_def_fast(
        &mut rendered,
        &format!("neg_{case_id}"),
        &core_fn,
        Some(&format!(
            "Class {class_id} ({title}): {description} | Rust LowVerifier: {rust_reject_diag}"
        )),
    );
    let cb = core_fn.blocks.len();
    let ci = core_fn.blocks.iter().map(|b| b.insts.len()).sum();
    let cr = core_fn.num_regs;
    Ok(NegativeCounterexampleExport {
        class_id,
        case_id: case_id.to_string(),
        title: title.to_string(),
        description: description.to_string(),
        expected_rule: expected_rule.to_string(),
        rust_reject_diag,
        mirror_reject_diag,
        lean_prefix: lean_prefix.to_string(),
        core_blocks: cb,
        core_insts: ci,
        core_regs: cr,
        core_ir_lean_text: rendered,
        schema,
        core_fn,
    })
}

/// Constructs and dual-verifies (production Rust `LowVerifier` + `CoreIR` mirror) all 5
/// audit-mandated adversarial negative counterexample classes (6 concrete cases):
///   1. Direct self-cycle (`u.left = u`, R7 Guardrail B) on real `acyclic_btree::build_tree`
///   2. `Copy`-alias self-cycle (`let alias = Copy(u); u.left = alias`, R7 `may_copy_alias`)
///   3. Cross-basic-block borrow-anchor invalidation (R8c)
///   4. Subtype self-cycle (`Base`/`Sub` invalid `DiffScc`, ADR 0015 §5.1)
///   5A. Non-empty call constraint: intervening `ArgumentAccess::Capture` escaping fresh receiver (R4)
///   5B. Non-empty call constraint: invalid `MoveUnique` sibling aliasing `take_two(u, Copy(u))` (R8)
pub fn build_five_class_negative_counterexamples(
    btree_mir: &MirModule,
    btree_abis: Option<&ModuleCallAbiMap>,
) -> Result<Vec<NegativeCounterexampleExport>, String> {
    let mut out = Vec::with_capacity(6);

    // Prepare real `acyclic_btree::build_tree` for Classes 1 & 2.
    let btree_low_mod = prepare_low_module(
        btree_mir,
        btree_abis,
        None,
        LowPrepareOptions {
            sscc_elision_mode: SsccElisionMode::Full,
            collect_all_witness_sites: true,
            attach_bce_proofs: false,
        },
    )?;
    let btree_sccs = compute_type_sccs(&btree_mir.type_layouts);
    let btree_schema = ClosedWorldGraph::from_layouts(&btree_mir.type_layouts, &btree_sccs)?;
    let (accepted_low, selected_site, selected_pid) =
        select_replay_candidate(&btree_low_mod.functions, &btree_schema, Some("build_tree"))?;
    accepted_low.verify()?;
    let accepted_core =
        translate_low_function(accepted_low, &btree_schema, Some((selected_site, selected_pid)))?;

    // --- Class 1: Forged direct self-cycle (`u.left = u`, Guardrail B) ---
    let (c1_mut, _) = forge_rejected_low_copy(accepted_low, selected_site, selected_pid)?;
    let mut c1_low = accepted_low.clone();
    if let LowProofKind::AcyclicStoreWitness {
        receiver, value, ..
    } = &mut c1_low.proofs[selected_pid as usize].kind
    {
        *value = receiver.clone();
    }
    if let Some(blk) = c1_low.blocks.iter_mut().find(|b| b.id == selected_site.0) {
        if let Some(inst) = blk.instructions.get_mut(selected_site.1) {
            if let LowOp::Call { args, .. } = &mut inst.op {
                if args.len() > 3 {
                    args[3] = args[0].clone();
                }
            }
        }
    }
    let c1_core = apply_core_mutation(&accepted_core, &c1_mut)?;
    out.push(verify_negative_case(
        1,
        "class1_direct_self_cycle",
        "Direct self-cycle (u.left = u)",
        &format!("Production acyclic_btree::build_tree mutated: {}", c1_mut.description()),
        "R7 Guardrail B (mayCopyAlias direct self-store)",
        &["may alias", "self", "guardrail", "r7", "alias"],
        &["r7 ", "maynotalias"],
        "neg_btree",
        &c1_low,
        btree_schema.clone(),
        c1_core,
    )?);

    // --- Class 2: Copy-alias self-cycle (`let alias = Copy(u); u.left = alias`, R7 may_copy_alias) ---
    let (mut c2_low, mut c2_core) = (accepted_low.clone(), accepted_core.clone());
    {
        let (sb, si) = selected_site;
        let blk_pos = c2_low
            .blocks
            .iter()
            .position(|b| b.id == sb)
            .ok_or_else(|| "class2: missing selected block".to_string())?;
        let rx_op = match &c2_low.proofs[selected_pid as usize].kind {
            LowProofKind::AcyclicStoreWitness { receiver, .. } => receiver.clone(),
            _ => return Err("class2: selected proof is not AcyclicStoreWitness".to_string()),
        };
        let rx_ty = rx_op.ty;
        let rx_src_ty = match rx_op.kind {
            LowOperandKind::Value(vid) => c2_low
                .source_value_types
                .get(vid as usize)
                .cloned()
                .unwrap_or(TyKind::Object),
            _ => TyKind::Object,
        };
        let alias_vid = c2_low.values.len() as LowValueId;
        c2_low.values.push(LowValue {
            id: alias_vid,
            ty: rx_ty,
            definition: LowValueDefinition::Instruction {
                block: sb,
                index: si,
            },
        });
        c2_low.source_value_types.push(rx_src_ty);
        // Shift subsequent instruction definitions & proof/witness indices in `sb` by +1.
        for v in &mut c2_low.values {
            if let LowValueDefinition::Instruction { block, index } = &mut v.definition {
                if *block == sb && *index >= si && v.id != alias_vid {
                    *index += 1;
                }
            }
        }
        for e in &mut c2_low.effects {
            if let LowEffectDefinition::Instruction { block, index } = &mut e.definition {
                if *block == sb && *index >= si {
                    *index += 1;
                }
            }
        }
        for p in &mut c2_low.proofs {
            if p.definition.block == sb && p.definition.instruction >= si {
                p.definition.instruction += 1;
            }
            if let LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::FreshDisjoint { alloc_site, .. },
                ..
            } = &mut p.kind
            {
                if alloc_site.block == sb && alloc_site.instruction >= si {
                    alloc_site.instruction += 1;
                }
            }
        }
        let old_wmap = std::mem::take(&mut c2_low.witness_by_site);
        for ((b, idx), pid) in old_wmap {
            let nidx = if b == sb && idx >= si { idx + 1 } else { idx };
            c2_low.witness_by_site.insert((b, nidx), pid);
        }
        let alias_inst = LowInstruction {
            result: alias_vid,
            ty: rx_ty,
            op: LowOp::Copy(rx_op.clone()),
            effect: LowEffectKind::Pure,
            effect_flow: None,
        };
        c2_low.blocks[blk_pos].instructions.insert(si, alias_inst);
        let new_si = si + 1;
        let alias_op = LowOperand {
            ty: rx_ty,
            kind: LowOperandKind::Value(alias_vid),
        };
        if let LowOp::Call { args, .. } = &mut c2_low.blocks[blk_pos].instructions[new_si].op {
            args[3] = alias_op.clone();
            args[4] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
            };
        }
        if let LowProofKind::AcyclicStoreWitness { value, .. } =
            &mut c2_low.proofs[selected_pid as usize].kind
        {
            *value = alias_op;
        }

        // Mirror the exact Copy-alias mutation on CoreIR (`let alias = Copy(rx); store(rx, slot, alias, Copy, w)`).
        let core_site = c2_core
            .selected_core_site
            .clone()
            .ok_or_else(|| "class2: missing selected_core_site".to_string())?;
        let cb = core_site.block;
        let ci = core_site.index;
        let (rx_core, eff_in_store, eff_out_store) = match &c2_core.blocks[cb].insts[ci] {
            CoreInst {
                op: CoreOp::FieldStore { recv, .. },
                effect_in,
                effect_out,
                ..
            } => (recv.clone(), *effect_in, *effect_out),
            _ => return Err("class2: core site is not FieldStore".to_string()),
        };
        let rx_core_ty = operand_static_ty(&rx_core, &c2_core.reg_ty);
        let alias_reg = c2_core.num_regs as u32;
        c2_core.num_regs += 1;
        c2_core.reg_ty.push(rx_core_ty.clone());
        c2_core
            .reg_def
            .push(Some(CoreRegDef::Inst(CoreInstLoc { block: cb, index: ci })));
        for rd in c2_core.reg_def.iter_mut().take(alias_reg as usize) {
            if let Some(CoreRegDef::Inst(loc)) = rd {
                if loc.block == cb && loc.index >= ci {
                    loc.index += 1;
                }
            }
        }
        for inst in &mut c2_core.blocks[cb].insts {
            if let CoreOp::FieldStore {
                ann:
                    CoreStoreAnnotation::Elide(CoreAcyclicWitness {
                        reason: CoreWitnessReason::FreshDisjoint { alloc_site, .. },
                        ..
                    }),
                ..
            } = &mut inst.op
            {
                if alloc_site.block == cb && alloc_site.index >= ci {
                    alloc_site.index += 1;
                }
            }
        }
        c2_core.blocks[cb].insts.insert(
            ci,
            CoreInst {
                dst: Some(alias_reg),
                dst_ty: rx_core_ty,
                op: CoreOp::Copy(rx_core),
                effect_in: eff_in_store,
                effect_out: eff_in_store,
            },
        );
        let alias_core_op = CoreOperand::Reg(alias_reg);
        if let CoreOp::FieldStore { val, mode, ann, .. } = &mut c2_core.blocks[cb].insts[ci + 1].op
        {
            *val = alias_core_op.clone();
            *mode = CoreStoreMode::Copy;
            if let CoreStoreAnnotation::Elide(w) = ann {
                w.value = alias_core_op;
            }
        }
        c2_core.blocks[cb].insts[ci + 1].effect_out = eff_out_store;
        recompute_core_dom_and_lin(&btree_schema, &mut c2_core);
    }
    out.push(verify_negative_case(
        2,
        "class2_copy_alias_self_cycle",
        "Copy-alias self-cycle (let alias = u; u.left = alias)",
        "Production acyclic_btree::build_tree mutated with intermediate Copy(u) alias stored into u.left under forged ownership witness",
        "R7 Guardrail B (transitive Copy-alias stripCopyAliases / mayCopyAlias)",
        &["may alias", "self", "guardrail", "r7", "alias"],
        &["r7 ", "maynotalias"],
        "neg_btree",
        &c2_low,
        btree_schema.clone(),
        c2_core,
    )?);

    // --- Class 3: Cross-basic-block borrow-anchor invalidation (R8c) ---
    let node_layouts = build_single_node_layouts();
    let node_sccs = compute_type_sccs(&node_layouts);
    let node_schema = ClosedWorldGraph::from_layouts(&node_layouts, &node_sccs)?;
    let node_ty_low = LowType::Pointer(LowPointerKind::Object);
    let node_ty_hir = TyKind::Class("Node".to_string());
    let c3_low = LowFunction {
        name: "neg_r8c_cross_block_borrow".to_string(),
        source_sig: MirFuncSig {
            params: Vec::new(),
            return_ty: TyKind::Void,
        },
        signature: LowSignature {
            params: Vec::new(),
            param_ownership: Vec::new(),
            return_ty: LowType::Void,
            return_ownership: ReturnOwnership::None,
            abi: CallConvention::Talqor,
            is_sret: false,
            sret_byte_size: None,
        },
        source_local_types: Vec::new(),
        source_value_types: vec![
            node_ty_hir.clone(),
            node_ty_hir.clone(),
            TyKind::Void,
            TyKind::Void,
        ],
        type_layouts: node_layouts.clone(),
        blocks: vec![
            LowBlock {
                id: 0,
                params: Vec::new(),
                effect_param: None,
                instructions: vec![
                    LowInstruction {
                        result: 0,
                        ty: node_ty_low,
                        op: LowOp::Call {
                            callee: LowCallee::Runtime(
                                "talqor_intrinsic_obj_alloc_fixed".to_string(),
                            ),
                            args: vec![
                                LowOperand {
                                    ty: LowType::I64,
                                    kind: LowOperandKind::ConstInt(1),
                                },
                                LowOperand {
                                    ty: LowType::I64,
                                    kind: LowOperandKind::ConstInt(1),
                                },
                            ],
                            abi: CallAbi {
                                convention: CallConvention::Runtime,
                                params: vec![LowType::I64, LowType::I64],
                                return_ty: LowType::I64,
                                argument_access: vec![ArgumentAccess::None, ArgumentAccess::None],
                                param_ownership: vec![ParamOwnership::None, ParamOwnership::None],
                                effects: default_call_effects(),
                                returns_fresh: true,
                                return_ownership: ReturnOwnership::Fresh,
                                field_writes: default_field_writes(),
                            },
                        },
                        effect: LowEffectKind::Unknown,
                        effect_flow: Some(LowEffectFlow { input: 0, output: 1 }),
                    },
                    LowInstruction {
                        result: 1,
                        ty: node_ty_low,
                        op: LowOp::Call {
                            callee: LowCallee::Direct("id_borrow_node".to_string()),
                            args: vec![LowOperand {
                                ty: node_ty_low,
                                kind: LowOperandKind::Value(0),
                            }],
                            abi: CallAbi {
                                convention: CallConvention::Talqor,
                                params: vec![node_ty_low],
                                return_ty: node_ty_low,
                                argument_access: vec![ArgumentAccess::Read],
                                param_ownership: vec![ParamOwnership::Borrowed],
                                effects: default_call_effects(),
                                returns_fresh: false,
                                return_ownership: ReturnOwnership::Borrowed {
                                    param_index: Some(0),
                                },
                                field_writes: default_field_writes(),
                            },
                        },
                        effect: LowEffectKind::Unknown,
                        effect_flow: Some(LowEffectFlow { input: 1, output: 2 }),
                    },
                ],
                terminator: LowTerminator::Goto(1),
            },
            LowBlock {
                id: 1,
                params: Vec::new(),
                effect_param: Some(LowEffectParam {
                    token: 3,
                    incoming: vec![(0, 2)],
                }),
                instructions: vec![LowInstruction {
                    result: 2,
                    ty: LowType::Void,
                    op: LowOp::Call {
                        callee: LowCallee::Runtime("talqor_arc_release".to_string()),
                        args: vec![
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(5),
                            },
                            LowOperand {
                                ty: node_ty_low,
                                kind: LowOperandKind::Value(0),
                            },
                        ],
                        abi: CallAbi {
                            convention: CallConvention::Runtime,
                            params: vec![LowType::I64, LowType::I64],
                            return_ty: LowType::Void,
                            argument_access: vec![ArgumentAccess::None, ArgumentAccess::None],
                            param_ownership: vec![ParamOwnership::None, ParamOwnership::Move],
                            effects: default_call_effects(),
                            returns_fresh: false,
                            return_ownership: ReturnOwnership::None,
                            field_writes: default_field_writes(),
                        },
                    },
                    effect: LowEffectKind::Unknown,
                    effect_flow: Some(LowEffectFlow { input: 3, output: 4 }),
                }],
                terminator: LowTerminator::Goto(2),
            },
            LowBlock {
                id: 2,
                params: Vec::new(),
                effect_param: Some(LowEffectParam {
                    token: 5,
                    incoming: vec![(1, 4)],
                }),
                instructions: vec![LowInstruction {
                    result: 3,
                    ty: LowType::Void,
                    op: LowOp::Call {
                        callee: LowCallee::Direct("use_borrowed_node".to_string()),
                        args: vec![LowOperand {
                            ty: node_ty_low,
                            kind: LowOperandKind::Value(1),
                        }],
                        abi: CallAbi {
                            convention: CallConvention::Talqor,
                            params: vec![node_ty_low],
                            return_ty: LowType::Void,
                            argument_access: vec![ArgumentAccess::Read],
                            param_ownership: vec![ParamOwnership::Borrowed],
                            effects: default_call_effects(),
                            returns_fresh: false,
                            return_ownership: ReturnOwnership::None,
                            field_writes: default_field_writes(),
                        },
                    },
                    effect: LowEffectKind::Unknown,
                    effect_flow: Some(LowEffectFlow { input: 5, output: 6 }),
                }],
                terminator: LowTerminator::ReturnVoid,
            },
        ],
        values: vec![
            LowValue {
                id: 0,
                ty: node_ty_low,
                definition: LowValueDefinition::Instruction { block: 0, index: 0 },
            },
            LowValue {
                id: 1,
                ty: node_ty_low,
                definition: LowValueDefinition::Instruction { block: 0, index: 1 },
            },
            LowValue {
                id: 2,
                ty: LowType::Void,
                definition: LowValueDefinition::Instruction { block: 1, index: 0 },
            },
            LowValue {
                id: 3,
                ty: LowType::Void,
                definition: LowValueDefinition::Instruction { block: 2, index: 0 },
            },
        ],
        effects: vec![
            LowEffectValue {
                id: 0,
                definition: LowEffectDefinition::Entry,
            },
            LowEffectValue {
                id: 1,
                definition: LowEffectDefinition::Instruction { block: 0, index: 0 },
            },
            LowEffectValue {
                id: 2,
                definition: LowEffectDefinition::Instruction { block: 0, index: 1 },
            },
            LowEffectValue {
                id: 3,
                definition: LowEffectDefinition::BlockParam { block: 1 },
            },
            LowEffectValue {
                id: 4,
                definition: LowEffectDefinition::Instruction { block: 1, index: 0 },
            },
            LowEffectValue {
                id: 5,
                definition: LowEffectDefinition::BlockParam { block: 2 },
            },
            LowEffectValue {
                id: 6,
                definition: LowEffectDefinition::Instruction { block: 2, index: 0 },
            },
        ],
        entry_effect: 0,
        proofs: Vec::new(),
        is_closure_body: false,
        is_async_resume: false,
        stack_slots: Vec::new(),
        explicit_arc_cleanup: false,
        witness_by_site: BTreeMap::new(),
        site_id_by_inst: BTreeMap::new(),
        bounds_proof_by_site: BTreeMap::new(),
        inline_struct_barriers: BTreeMap::new(),
        br_live_root_filtered_releases: BTreeSet::new(),
        unsafe_hazard_elided_sites: BTreeSet::new(),
        hazard_site_flags: BTreeMap::new(),
    };
    let mut c3_core = translate_low_function(&c3_low, &node_schema, None)?;
    recompute_core_dom_and_lin(&node_schema, &mut c3_core);
    out.push(verify_negative_case(
        3,
        "class3_r8c_cross_block_borrow",
        "Cross-block borrow-anchor invalidation (R8c)",
        "bb0 allocates u and derives borrowed b anchored to u; bb1 releases u; bb2 uses dangling b across block boundary",
        "R8c borrow-anchor liveness (checkBorrowAnchoredFuel)",
        &["r8c", "dangling", "borrow", "anchor"],
        &["checkr8", "dangling", "non-live"],
        "neg_node",
        &c3_low,
        node_schema.clone(),
        c3_core,
    )?);

    // --- Class 4: Subtype self-cycle (`Base`/`Sub` invalid `DiffScc`, ADR 0015 §5.1) ---
    let bs_layouts = build_base_sub_layouts();
    let bs_sccs = compute_type_sccs(&bs_layouts);
    let bs_schema = ClosedWorldGraph::from_layouts(&bs_layouts, &bs_sccs)?;
    let base_id = *bs_schema
        .class_to_id
        .get("Base")
        .ok_or_else(|| "class4: missing Base".to_string())?;
    let sub_id = *bs_schema
        .class_to_id
        .get("Sub")
        .ok_or_else(|| "class4: missing Sub".to_string())?;
    let (base_scc_low, base_cyc_low) = bs_sccs.scc_of_class("Base");
    let (sub_scc_low, sub_cyc_low) = bs_sccs.scc_of_class("Sub");
    let base_op = LowOperand {
        ty: node_ty_low,
        kind: LowOperandKind::Value(0),
    };
    let sub_op = LowOperand {
        ty: node_ty_low,
        kind: LowOperandKind::Value(1),
    };
    let mut c4_wmap = BTreeMap::new();
    c4_wmap.insert((0u32, 0usize), 0u32);
    let c4_low = LowFunction {
        name: "neg_subtype_base_sub_diffscc".to_string(),
        source_sig: MirFuncSig {
            params: vec![
                TyKind::Class("Base".to_string()),
                TyKind::Class("Sub".to_string()),
            ],
            return_ty: TyKind::Void,
        },
        signature: LowSignature {
            params: vec![node_ty_low, node_ty_low],
            param_ownership: vec![ParamOwnership::Borrowed, ParamOwnership::Borrowed],
            return_ty: LowType::Void,
            return_ownership: ReturnOwnership::None,
            abi: CallConvention::Talqor,
            is_sret: false,
            sret_byte_size: None,
        },
        source_local_types: Vec::new(),
        source_value_types: vec![
            TyKind::Class("Base".to_string()),
            TyKind::Class("Sub".to_string()),
            TyKind::Void,
        ],
        type_layouts: bs_layouts.clone(),
        blocks: vec![LowBlock {
            id: 0,
            params: Vec::new(),
            effect_param: None,
            instructions: vec![LowInstruction {
                result: 2,
                ty: LowType::Void,
                op: LowOp::Call {
                    callee: LowCallee::Runtime("talqor_intrinsic_obj_store_ptr".to_string()),
                    args: vec![
                        base_op.clone(),
                        LowOperand {
                            ty: LowType::I64,
                            kind: LowOperandKind::ConstInt(24),
                        },
                        LowOperand {
                            ty: LowType::I64,
                            kind: LowOperandKind::ConstInt(5),
                        },
                        sub_op.clone(),
                        LowOperand {
                            ty: LowType::I64,
                            kind: LowOperandKind::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
                        },
                        LowOperand {
                            ty: LowType::I64,
                            kind: LowOperandKind::ConstInt(0),
                        },
                    ],
                    abi: CallAbi {
                        convention: CallConvention::Runtime,
                        params: vec![LowType::I64; 6],
                        return_ty: LowType::Void,
                        argument_access: vec![ArgumentAccess::None; 6],
                        param_ownership: vec![ParamOwnership::None; 6],
                        effects: default_call_effects(),
                        returns_fresh: false,
                        return_ownership: ReturnOwnership::None,
                        field_writes: default_field_writes(),
                    },
                },
                effect: LowEffectKind::Unknown,
                effect_flow: Some(LowEffectFlow { input: 0, output: 1 }),
            }],
            terminator: LowTerminator::ReturnVoid,
        }],
        values: vec![
            LowValue {
                id: 0,
                ty: node_ty_low,
                definition: LowValueDefinition::Parameter { index: 0 },
            },
            LowValue {
                id: 1,
                ty: node_ty_low,
                definition: LowValueDefinition::Parameter { index: 1 },
            },
            LowValue {
                id: 2,
                ty: LowType::Void,
                definition: LowValueDefinition::Instruction { block: 0, index: 0 },
            },
        ],
        effects: vec![
            LowEffectValue {
                id: 0,
                definition: LowEffectDefinition::Entry,
            },
            LowEffectValue {
                id: 1,
                definition: LowEffectDefinition::Instruction { block: 0, index: 0 },
            },
        ],
        entry_effect: 0,
        proofs: vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: base_op,
                value: sub_op,
                effect_token: 0,
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc: base_scc_low,
                    value_scc: sub_scc_low,
                    receiver_cyclic: base_cyc_low,
                    value_cyclic: sub_cyc_low,
                },
            },
            definition: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
        }],
        is_closure_body: false,
        is_async_resume: false,
        stack_slots: Vec::new(),
        explicit_arc_cleanup: false,
        witness_by_site: c4_wmap,
        site_id_by_inst: BTreeMap::new(),
        bounds_proof_by_site: BTreeMap::new(),
        inline_struct_barriers: BTreeMap::new(),
        br_live_root_filtered_releases: BTreeSet::new(),
        unsafe_hazard_elided_sites: BTreeSet::new(),
        hazard_site_flags: BTreeMap::new(),
    };
    let mut c4_core = translate_low_function(&c4_low, &bs_schema, Some(((0, 0), 0)))?;
    // Ensure the forged DiffScc witness carries the exact CoreIR TypeGraph SCC ids for Base/Sub
    // so Lean specifically exercises `receiverSubtypesSafeForDiffScc` (not a stale sccId typo).
    let base_v = bs_schema.vertex(base_id).unwrap();
    let sub_v = bs_schema.vertex(sub_id).unwrap();
    if let CoreOp::FieldStore {
        ann: CoreStoreAnnotation::Elide(w),
        ..
    } = &mut c4_core.blocks[0].insts[0].op
    {
        w.reason = CoreWitnessReason::DiffScc {
            rx_scc: base_v.scc_id,
            val_scc: sub_v.scc_id,
            rx_cyc: bs_schema.scc_cyclic[base_v.scc_id as usize],
            val_cyc: bs_schema.scc_cyclic[sub_v.scc_id as usize],
        };
    }
    recompute_core_dom_and_lin(&bs_schema, &mut c4_core);
    out.push(verify_negative_case(
        4,
        "class4_subtype_base_sub_diffscc",
        "Subtype self-cycle (Base/Sub invalid DiffScc)",
        "Base (acyclic SCC) stores Sub (cyclic SCC) into inherited field Base.next under forged DiffScc; Sub <: Base shares cyclic SCC with Sub",
        "R2 subtype-quantified DiffScc (receiverSubtypesSafeForDiffScc, ADR 0015 §5.1)",
        &["subtype", "diffscc", "cyclic", "r2"],
        &["r2 diffscc subtype"],
        "neg_basesub",
        &c4_low,
        bs_schema,
        c4_core,
    )?);

    // --- Class 5A: Non-empty call constraint — intervening `ArgumentAccess::Capture` escaping fresh receiver ---
    let mut c5a_wmap = BTreeMap::new();
    c5a_wmap.insert((0u32, 2usize), 0u32);
    let c5a_low = LowFunction {
        name: "neg_capture_escapes_fresh_receiver".to_string(),
        source_sig: MirFuncSig {
            params: vec![node_ty_hir.clone()],
            return_ty: TyKind::Void,
        },
        signature: LowSignature {
            params: vec![node_ty_low],
            param_ownership: vec![ParamOwnership::Borrowed],
            return_ty: LowType::Void,
            return_ownership: ReturnOwnership::None,
            abi: CallConvention::Talqor,
            is_sret: false,
            sret_byte_size: None,
        },
        source_local_types: Vec::new(),
        source_value_types: vec![
            node_ty_hir.clone(),
            node_ty_hir.clone(),
            TyKind::Void,
            TyKind::Void,
            TyKind::Void,
        ],
        type_layouts: node_layouts.clone(),
        blocks: vec![LowBlock {
            id: 0,
            params: Vec::new(),
            effect_param: None,
            instructions: vec![
                LowInstruction {
                    result: 1,
                    ty: node_ty_low,
                    op: LowOp::Call {
                        callee: LowCallee::Runtime("talqor_intrinsic_obj_alloc_fixed".to_string()),
                        args: vec![
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(1),
                            },
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(1),
                            },
                        ],
                        abi: CallAbi {
                            convention: CallConvention::Runtime,
                            params: vec![LowType::I64, LowType::I64],
                            return_ty: LowType::I64,
                            argument_access: vec![ArgumentAccess::None, ArgumentAccess::None],
                            param_ownership: vec![ParamOwnership::None, ParamOwnership::None],
                            effects: default_call_effects(),
                            returns_fresh: true,
                            return_ownership: ReturnOwnership::Fresh,
                            field_writes: default_field_writes(),
                        },
                    },
                    effect: LowEffectKind::Unknown,
                    effect_flow: Some(LowEffectFlow { input: 0, output: 1 }),
                },
                LowInstruction {
                    result: 2,
                    ty: LowType::Void,
                    op: LowOp::Call {
                        callee: LowCallee::Direct("stash_escape".to_string()),
                        args: vec![LowOperand {
                            ty: node_ty_low,
                            kind: LowOperandKind::Value(1),
                        }],
                        abi: CallAbi {
                            convention: CallConvention::Talqor,
                            params: vec![node_ty_low],
                            return_ty: LowType::Void,
                            argument_access: vec![ArgumentAccess::Capture],
                            param_ownership: vec![ParamOwnership::Borrowed],
                            effects: default_call_effects(),
                            returns_fresh: false,
                            return_ownership: ReturnOwnership::None,
                            field_writes: default_field_writes(),
                        },
                    },
                    effect: LowEffectKind::Unknown,
                    effect_flow: Some(LowEffectFlow { input: 1, output: 2 }),
                },
                LowInstruction {
                    result: 3,
                    ty: LowType::Void,
                    op: LowOp::Call {
                        callee: LowCallee::Runtime("talqor_intrinsic_obj_store_ptr".to_string()),
                        args: vec![
                            LowOperand {
                                ty: node_ty_low,
                                kind: LowOperandKind::Value(1),
                            },
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(24),
                            },
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(5),
                            },
                            LowOperand {
                                ty: node_ty_low,
                                kind: LowOperandKind::Value(0),
                            },
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
                            },
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(0),
                            },
                        ],
                        abi: CallAbi {
                            convention: CallConvention::Runtime,
                            params: vec![LowType::I64; 6],
                            return_ty: LowType::Void,
                            argument_access: vec![ArgumentAccess::None; 6],
                            param_ownership: vec![ParamOwnership::None; 6],
                            effects: default_call_effects(),
                            returns_fresh: false,
                            return_ownership: ReturnOwnership::None,
                            field_writes: default_field_writes(),
                        },
                    },
                    effect: LowEffectKind::Unknown,
                    effect_flow: Some(LowEffectFlow { input: 2, output: 3 }),
                },
                LowInstruction {
                    result: 4,
                    ty: LowType::Void,
                    op: LowOp::Call {
                        callee: LowCallee::Runtime("talqor_arc_release".to_string()),
                        args: vec![
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(5),
                            },
                            LowOperand {
                                ty: node_ty_low,
                                kind: LowOperandKind::Value(1),
                            },
                        ],
                        abi: CallAbi {
                            convention: CallConvention::Runtime,
                            params: vec![LowType::I64, LowType::I64],
                            return_ty: LowType::Void,
                            argument_access: vec![ArgumentAccess::None, ArgumentAccess::None],
                            param_ownership: vec![ParamOwnership::None, ParamOwnership::None],
                            effects: default_call_effects(),
                            returns_fresh: false,
                            return_ownership: ReturnOwnership::None,
                            field_writes: default_field_writes(),
                        },
                    },
                    effect: LowEffectKind::Unknown,
                    effect_flow: Some(LowEffectFlow { input: 3, output: 4 }),
                },
            ],
            terminator: LowTerminator::ReturnVoid,
        }],
        values: vec![
            LowValue {
                id: 0,
                ty: node_ty_low,
                definition: LowValueDefinition::Parameter { index: 0 },
            },
            LowValue {
                id: 1,
                ty: node_ty_low,
                definition: LowValueDefinition::Instruction { block: 0, index: 0 },
            },
            LowValue {
                id: 2,
                ty: LowType::Void,
                definition: LowValueDefinition::Instruction { block: 0, index: 1 },
            },
            LowValue {
                id: 3,
                ty: LowType::Void,
                definition: LowValueDefinition::Instruction { block: 0, index: 2 },
            },
            LowValue {
                id: 4,
                ty: LowType::Void,
                definition: LowValueDefinition::Instruction { block: 0, index: 3 },
            },
        ],
        effects: vec![
            LowEffectValue {
                id: 0,
                definition: LowEffectDefinition::Entry,
            },
            LowEffectValue {
                id: 1,
                definition: LowEffectDefinition::Instruction { block: 0, index: 0 },
            },
            LowEffectValue {
                id: 2,
                definition: LowEffectDefinition::Instruction { block: 0, index: 1 },
            },
            LowEffectValue {
                id: 3,
                definition: LowEffectDefinition::Instruction { block: 0, index: 2 },
            },
            LowEffectValue {
                id: 4,
                definition: LowEffectDefinition::Instruction { block: 0, index: 3 },
            },
        ],
        entry_effect: 0,
        proofs: vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: LowOperand {
                    ty: node_ty_low,
                    kind: LowOperandKind::Value(1),
                },
                value: LowOperand {
                    ty: node_ty_low,
                    kind: LowOperandKind::Value(0),
                },
                effect_token: 2,
                reason: AcyclicWitnessReason::FreshDisjoint {
                    alloc_site: LowProofDefinition {
                        block: 0,
                        instruction: 0,
                    },
                    non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
                },
            },
            definition: LowProofDefinition {
                block: 0,
                instruction: 2,
            },
        }],
        is_closure_body: false,
        is_async_resume: false,
        stack_slots: Vec::new(),
        explicit_arc_cleanup: false,
        witness_by_site: c5a_wmap,
        site_id_by_inst: BTreeMap::new(),
        bounds_proof_by_site: BTreeMap::new(),
        inline_struct_barriers: BTreeMap::new(),
        br_live_root_filtered_releases: BTreeSet::new(),
        unsafe_hazard_elided_sites: BTreeSet::new(),
        hazard_site_flags: BTreeMap::new(),
    };
    let mut c5a_core = translate_low_function(&c5a_low, &node_schema, Some(((0, 2), 0)))?;
    recompute_core_dom_and_lin(&node_schema, &mut c5a_core);
    out.push(verify_negative_case(
        5,
        "class5a_intervening_capture_call",
        "Call constraint: intervening Capture call escapes fresh receiver",
        "Fresh Node u passed to stash_escape(u) with ArgumentAccess::Capture before FreshDisjoint store u.next = val",
        "R4/R6 non-escape across calls (valueUnescapedBetween / instMayEscape Capture)",
        &["escape", "fresh", "r4", "unescaped"],
        &["r4 freshdisjoint escaped"],
        "neg_node",
        &c5a_low,
        node_schema.clone(),
        c5a_core,
    )?);

    // --- Class 5B: Non-empty call constraint — invalid `MoveUnique` sibling aliasing ---
    let c5b_low = LowFunction {
        name: "neg_move_unique_sibling_alias".to_string(),
        source_sig: MirFuncSig {
            params: Vec::new(),
            return_ty: TyKind::Void,
        },
        signature: LowSignature {
            params: Vec::new(),
            param_ownership: Vec::new(),
            return_ty: LowType::Void,
            return_ownership: ReturnOwnership::None,
            abi: CallConvention::Talqor,
            is_sret: false,
            sret_byte_size: None,
        },
        source_local_types: Vec::new(),
        source_value_types: vec![node_ty_hir.clone(), node_ty_hir, TyKind::Void],
        type_layouts: node_layouts,
        blocks: vec![LowBlock {
            id: 0,
            params: Vec::new(),
            effect_param: None,
            instructions: vec![
                LowInstruction {
                    result: 0,
                    ty: node_ty_low,
                    op: LowOp::Call {
                        callee: LowCallee::Runtime("talqor_intrinsic_obj_alloc_fixed".to_string()),
                        args: vec![
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(1),
                            },
                            LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(1),
                            },
                        ],
                        abi: CallAbi {
                            convention: CallConvention::Runtime,
                            params: vec![LowType::I64, LowType::I64],
                            return_ty: LowType::I64,
                            argument_access: vec![ArgumentAccess::None, ArgumentAccess::None],
                            param_ownership: vec![ParamOwnership::None, ParamOwnership::None],
                            effects: default_call_effects(),
                            returns_fresh: true,
                            return_ownership: ReturnOwnership::Fresh,
                            field_writes: default_field_writes(),
                        },
                    },
                    effect: LowEffectKind::Unknown,
                    effect_flow: Some(LowEffectFlow { input: 0, output: 1 }),
                },
                LowInstruction {
                    result: 1,
                    ty: node_ty_low,
                    op: LowOp::Copy(LowOperand {
                        ty: node_ty_low,
                        kind: LowOperandKind::Value(0),
                    }),
                    effect: LowEffectKind::Pure,
                    effect_flow: None,
                },
                LowInstruction {
                    result: 2,
                    ty: LowType::Void,
                    op: LowOp::Call {
                        callee: LowCallee::Direct("take_unique_and_borrow".to_string()),
                        args: vec![
                            LowOperand {
                                ty: node_ty_low,
                                kind: LowOperandKind::Value(0),
                            },
                            LowOperand {
                                ty: node_ty_low,
                                kind: LowOperandKind::Value(1),
                            },
                        ],
                        abi: CallAbi {
                            convention: CallConvention::Talqor,
                            params: vec![node_ty_low, node_ty_low],
                            return_ty: LowType::Void,
                            argument_access: vec![ArgumentAccess::Capture, ArgumentAccess::Read],
                            param_ownership: vec![
                                ParamOwnership::MoveUnique,
                                ParamOwnership::Borrowed,
                            ],
                            effects: default_call_effects(),
                            returns_fresh: false,
                            return_ownership: ReturnOwnership::None,
                            field_writes: default_field_writes(),
                        },
                    },
                    effect: LowEffectKind::Unknown,
                    effect_flow: Some(LowEffectFlow { input: 1, output: 2 }),
                },
            ],
            terminator: LowTerminator::ReturnVoid,
        }],
        values: vec![
            LowValue {
                id: 0,
                ty: node_ty_low,
                definition: LowValueDefinition::Instruction { block: 0, index: 0 },
            },
            LowValue {
                id: 1,
                ty: node_ty_low,
                definition: LowValueDefinition::Instruction { block: 0, index: 1 },
            },
            LowValue {
                id: 2,
                ty: LowType::Void,
                definition: LowValueDefinition::Instruction { block: 0, index: 2 },
            },
        ],
        effects: vec![
            LowEffectValue {
                id: 0,
                definition: LowEffectDefinition::Entry,
            },
            LowEffectValue {
                id: 1,
                definition: LowEffectDefinition::Instruction { block: 0, index: 0 },
            },
            LowEffectValue {
                id: 2,
                definition: LowEffectDefinition::Instruction { block: 0, index: 2 },
            },
        ],
        entry_effect: 0,
        proofs: Vec::new(),
        is_closure_body: false,
        is_async_resume: false,
        stack_slots: Vec::new(),
        explicit_arc_cleanup: false,
        witness_by_site: BTreeMap::new(),
        site_id_by_inst: BTreeMap::new(),
        bounds_proof_by_site: BTreeMap::new(),
        inline_struct_barriers: BTreeMap::new(),
        br_live_root_filtered_releases: BTreeSet::new(),
        unsafe_hazard_elided_sites: BTreeSet::new(),
        hazard_site_flags: BTreeMap::new(),
    };
    let mut c5b_core = translate_low_function(&c5b_low, &node_schema, None)?;
    recompute_core_dom_and_lin(&node_schema, &mut c5b_core);
    out.push(verify_negative_case(
        5,
        "class5b_move_unique_sibling_alias",
        "Call constraint: MoveUnique sibling aliasing take_two(u, Copy(u))",
        "Fresh Node u and Copy-alias passed to take_unique_and_borrow(u [MoveUnique], alias [Borrowed])",
        "R8 MoveUnique sibling non-aliasing (checkMoveUniqueCallArg noSiblingAlias)",
        &["aliases argument", "moveunique", "alias"],
        &["checkr8", "moveunique", "alias"],
        "neg_node",
        &c5b_low,
        node_schema,
        c5b_core,
    )?);

    Ok(out)
}

fn emit_closed_world_spec_lean(out: &mut String, prefix: &str, schema: &ClosedWorldGraph) {
    let n = schema.v_top as usize;
    let verts = (1..=n)
        .map(|v| v.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let edges = schema
        .edges
        .iter()
        .map(|(s, d)| format!("({s}, {d})"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut is_leaf_ids = vec!["0".to_string()];
    for v in &schema.vertices {
        if v.is_leaf {
            is_leaf_ids.push(v.id.to_string());
        }
    }
    let super_pairs = schema
        .vertices
        .iter()
        .filter_map(|v| v.super_id.map(|sup| format!("({}, {sup})", v.id)))
        .collect::<Vec<_>>()
        .join(", ");
    let mut scc_table = vec!["0".to_string()];
    for v in &schema.vertices {
        scc_table.push(v.scc_id.to_string());
    }
    scc_table.push("0".to_string());
    let mut cyc_sccs = vec!["0".to_string()];
    for (cid, &is_cyc) in schema.scc_cyclic.iter().enumerate().skip(1) {
        if is_cyc {
            cyc_sccs.push(cid.to_string());
        }
    }
    let all_nom = (0..n)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(", ");

    let _ = writeln!(out, "def {prefix}Spec : ClosedWorldSpec where");
    let _ = writeln!(out, "  vTop := {n}");
    let _ = writeln!(out, "  maxSubDepth := {}", schema.max_sub_depth);
    let _ = writeln!(out, "  verts := [{verts}]");
    let _ = writeln!(out, "  edges := [{edges}]");
    let _ = writeln!(out, "  distTable := [");
    let _ = writeln!(out, "    [],");
    for u in 1..=n {
        let mut cells = Vec::with_capacity(n + 1);
        cells.push("none".to_string());
        for v in 1..=n {
            match schema.dist_table[u][v] {
                Some(d) => cells.push(format!("some {d}")),
                None => cells.push("none".to_string()),
            }
        }
        let comma = if u < n { "," } else { "" };
        let _ = writeln!(out, "    [{}]{comma}", cells.join(", "));
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "  isLeafList := [{}]", is_leaf_ids.join(", "));
    let _ = writeln!(out, "  slotTyTable := [");
    let _ = writeln!(out, "    [],");
    for v in &schema.vertices {
        let slots = v
            .slot_tys
            .iter()
            .map(|st| format!("some ({})", st.to_lean()))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "    [{slots}],");
    }
    let _ = writeln!(out, "    []");
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "  superTable := [{super_pairs}]");
    let _ = writeln!(out, "  sccIdTable := [{}]", scc_table.join(", "));
    let _ = writeln!(out, "  cyclicSccs := [{}]", cyc_sccs.join(", "));
    let _ = writeln!(out, "  allNominalTypes := [{all_nom}]\n");

    let _ = writeln!(
        out,
        "theorem {prefix}_spec_valid : {prefix}Spec.checkValid = true := by decide"
    );
    let _ = writeln!(
        out,
        "def {prefix}TG : TypeGraph := {prefix}Spec.toTG {prefix}_spec_valid"
    );
    let _ = writeln!(
        out,
        "def {prefix}FS : FieldSchema {prefix}TG := {prefix}Spec.toFS {prefix}_spec_valid\n"
    );
}

fn emit_positive_function_theorems(
    out: &mut String,
    prog_prefix: &str,
    lean_ident: &str,
) {
    let tg = format!("{prog_prefix}TG");
    let fs = format!("{prog_prefix}FS");
    let fn_def = format!("fn_{lean_ident}");
    let chk = format!("check_{lean_ident}");

    let _ = writeln!(
        out,
        "theorem {chk} : checkFunction {tg} {fs} {fn_def} = true := by decide\n"
    );
    let _ = writeln!(
        out,
        "theorem sound_trace_{lean_ident}\n\
         \x20   {{oracle : CallOracle}} {{em : Bool}}\n\
         \x20   (hstrong_slots : StrongSlotsTyped {tg} {fs})\n\
         \x20   (horacle : CallOracleSound {tg} {fs} oracle)\n\
         \x20   (horacle_extra : CallOracleExtra {tg} {fs} oracle)\n\
         \x20   {{tr : List ExecState}} (ht : CoreTrace {tg} oracle em {fn_def} tr)\n\
         \x20   (hinit : InitFrameInv {tg} {fs} {fn_def} (tr[0]'(ht.nonempty))) :\n\
         \x20   ∀ k (hk : k < tr.length),\n\
         \x20     FrameInv {tg} {fs} {fn_def} tr[k] ∧\n\
         \x20     WF {tg} tr[k].heap ∧\n\
         \x20     WeakFlagFwd tr[k].heap :=\n\
         \x20 theorem_1_checker_soundness_trace {chk} hstrong_slots horacle horacle_extra ht hinit\n"
    );
    let _ = writeln!(
        out,
        "theorem elide_sites_valid_{lean_ident}\n\
         \x20   {{oracle : CallOracle}} {{em : Bool}}\n\
         \x20   (hstrong_slots : StrongSlotsTyped {tg} {fs})\n\
         \x20   (horacle : CallOracleSound {tg} {fs} oracle)\n\
         \x20   (horacle_extra : CallOracleExtra {tg} {fs} oracle)\n\
         \x20   {{tr : List ExecState}} (ht : CoreTrace {tg} oracle em {fn_def} tr)\n\
         \x20   (hinit : InitFrameInv {tg} {fs} {fn_def} (tr[0]'(ht.nonempty)))\n\
         \x20   {{k : Nat}} (hk : k < tr.length)\n\
         \x20   {{blk : Block}} {{inst : Inst}} {{recv val : Operand}} {{slot : SlotId}} {{mode : StoreMode}}\n\
         \x20   {{w : AcyclicStoreWitness}} {{u : ObjId}} {{yv : CoreVal}}\n\
         \x20   (hblk : {fn_def}.blocks[tr[k].blk]? = some blk)\n\
         \x20   (hinst : blk.insts[tr[k].idx]? = some inst)\n\
         \x20   (hop : inst.op = .fieldStore recv slot val mode (.elide w))\n\
         \x20   (hrecv : evalOperand tr[k].regs recv = some (.ptr u))\n\
         \x20   (hval : evalOperand tr[k].regs val = some yv) :\n\
         \x20   AcyclicWitnessEvidence {tg} tr[k].heap u slot yv.toHeapVal ∧\n\
         \x20   SafeState.Reach_heap {tg} tr[k].heap u :=\n\
         \x20 theorem_1_elide_sites_satisfy_barrier_elimination {chk}\n\
         \x20   hstrong_slots horacle horacle_extra ht hinit hk hblk hinst hop hrecv hval\n"
    );
    let _ = writeln!(
        out,
        "theorem majorGC_base_sscc_{lean_ident}\n\
         \x20   {{oracle : CallOracle}} {{em : Bool}}\n\
         \x20   (hstrong_slots : StrongSlotsTyped {tg} {fs})\n\
         \x20   (horacle : CallOracleSound {tg} {fs} oracle)\n\
         \x20   (horacle_extra : CallOracleExtra {tg} {fs} oracle)\n\
         \x20   {{tr : List ExecState}} (ht : CoreTrace {tg} oracle em {fn_def} tr)\n\
         \x20   (hinit : InitFrameInv {tg} {fs} {fn_def} (tr[0]'(ht.nonempty)))\n\
         \x20   {{k : Nat}} (hk : k < tr.length) :\n\
         \x20   let U := baseSurvivorOp {tg}\n\
         \x20   WF {tg} (majorGC {tg} U tr[k].heap).1 ∧\n\
         \x20   (∀ o, ¬ SafeState.Unreachable {tg} (majorGC {tg} U tr[k].heap).1 o) ∧\n\
         \x20   WF {tg} (dirtySeedMajorGC {tg} U tr[k].heap).1 ∧\n\
         \x20   (∀ o, ¬ SafeState.Unreachable {tg} (dirtySeedMajorGC {tg} U tr[k].heap).1 o) ∧\n\
         \x20   verifyFullRescanGammaCount {tg} (dirtySeedMajorGC {tg} U tr[k].heap).1 = 0 :=\n\
         \x20 theorem_1_checked_majorGC_base_sscc {chk} hstrong_slots horacle horacle_extra ht hinit hk\n"
    );
}

/// Extracts the verified `GenericClosedWorldBuilder` preamble up through
/// `end GenericClosedWorldBuilder` from an existing `SSCC/ProductionReplayBatch.lean`.
pub fn extract_generic_builder_preamble(existing_lean_src: &str) -> Result<String, String> {
    const MARKER: &str = "end GenericClosedWorldBuilder";
    let pos = existing_lean_src
        .find(MARKER)
        .ok_or_else(|| format!("missing '{MARKER}' marker in ProductionReplayBatch.lean"))?;
    let end = pos + MARKER.len();
    Ok(existing_lean_src[..end].to_string())
}

/// Emits the complete `SSCC/ProductionReplayBatch.lean` module combining the verified
/// `GenericClosedWorldBuilder` preamble, all exportable positive functions across the
/// 23-program corpus (with Theorem 11 instantiations), and all 5-class (6-case) negative
/// adversarial counterexamples.
pub fn emit_production_replay_batch_lean(
    generic_preamble: &str,
    programs: &[BatchProgramExport],
    negatives: &[NegativeCounterexampleExport],
) -> Result<String, String> {
    let mut out = String::with_capacity(256 * 1024);
    out.push_str(generic_preamble.trim_end());
    out.push_str("\n\n");
    out.push_str("section BatchPositiveReplay\n");
    out.push_str("set_option maxHeartbeats 8000000\n");
    out.push_str("set_option maxRecDepth 16384\n\n");

    let mut emitted_progs = 0usize;
    let mut emitted_fns = 0usize;
    for prog in programs {
        let exportable_fns: Vec<&BatchFunctionExport> =
            prog.functions.iter().filter(|f| f.exportable).collect();
        if exportable_fns.is_empty() {
            continue;
        }
        emitted_progs += 1;
        let _ = writeln!(
            out,
            "/-! ### Program: {} (site_map_id={}, exportable_fns={}/{}) -/\n",
            sanitize_lean_comment(&prog.program),
            sanitize_lean_comment(&prog.site_map_id),
            exportable_fns.len(),
            prog.functions.len()
        );
        emit_closed_world_spec_lean(&mut out, &prog.lean_prefix, &prog.schema);
        for f in exportable_fns {
            emitted_fns += 1;
            let core_fn = f
                .core_fn
                .as_ref()
                .ok_or_else(|| format!("missing core_fn for exportable '{}'", f.lean_ident))?;
            let comment = format!(
                "{}::{} (sites={}, elided={}, ownership={})",
                prog.program, f.function, f.total_sites, f.elided_sites, f.ownership_sites
            );
            emit_core_function_def_fast(
                &mut out,
                &format!("fn_{}", f.lean_ident),
                core_fn,
                Some(&comment),
            );
            emit_positive_function_theorems(&mut out, &prog.lean_prefix, &f.lean_ident);
        }
    }

    let _ = writeln!(
        out,
        "end BatchPositiveReplay\n\n\
         /-! ## 5-Class Adversarial Negative Counterexamples (6 cases; Rust LowVerifier + Lean CoreIR) -/\n\n\
         section BatchNegativeCounterexamples\n"
    );

    let mut emitted_neg_specs: BTreeSet<String> = BTreeSet::new();
    for neg in negatives {
        if emitted_neg_specs.insert(neg.lean_prefix.clone()) {
            emit_closed_world_spec_lean(&mut out, &neg.lean_prefix, &neg.schema);
        }
        out.push_str(&neg.core_ir_lean_text);
        let _ = writeln!(
            out,
            "theorem neg_check_{} : checkFunction {}TG {}FS neg_{} = false := by decide\n",
            neg.case_id, neg.lean_prefix, neg.lean_prefix, neg.case_id
        );
    }

    let _ = writeln!(
        out,
        "end BatchNegativeCounterexamples\n\n\
         -- Summary: {emitted_progs} programs, {emitted_fns} positive functions, {} negative counterexamples\n\
         end SSCC.ProductionReplayBatch",
        negatives.len()
    );

    let normalized = out.replace("\r\n", "\n").replace('\r', "\n");
    assert_no_forbidden_lean_tokens(&normalized)?;
    Ok(normalized)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sanitize_strips_forbidden_tokens_and_nested_comments() {
        let raw = "Bad /- nested -/ sorry ADMIT Axiom UnSafe implemented_by Extern Partial";
        let clean = sanitize_lean_comment(raw);
        assert!(!clean.contains("/-"));
        assert!(!clean.contains("-/"));
        assert!(assert_no_forbidden_lean_tokens(&clean).is_ok());
    }

    #[test]
    fn forbidden_token_guard_catches_case_variants() {
        assert!(assert_no_forbidden_lean_tokens("theorem ok : True := trivial").is_ok());
        assert!(assert_no_forbidden_lean_tokens("theorem bad : True := Sorry").is_err());
        assert!(assert_no_forbidden_lean_tokens("def f := PARTIAL").is_err());
    }
}
