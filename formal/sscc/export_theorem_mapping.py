#!/usr/bin/env python3
"""Lean 4 <-> Paper theorem correspondence extractor and verifier for SSCC (Phase 7A).

Uses compiled Lean 4 `.olean` artifacts via `lake env lean --stdin` (`import Lean`)
to extract for every mapped theorem/lemma/proposition/corollary (and every Phase 7A
regression counterexample):
  1. Exact fully-qualified Lean constant name;
  2. Exact source file and 1-based line number (via `verify_all_axioms.parse_module_theorems`);
  3. Exact kernel-elaborated Lean 4 type signature (`Meta.ppExpr`);
  4. Direct Lean constant dependencies (split into statement vs proof `SSCC.*` deps);
  5. Exact `#print axioms` and `Lean.collectAxioms` verification (only standard axioms
     `{propext, Classical.choice, Quot.sound}` permitted);
  6. Quantifier scope classification (`graph-combinatorial`, `single-step`, `single-round`,
     `multi-round`, `finite-trace`, `infinite-trace`, `counterexample-witness`,
     `regression-test`, `meta-arithmetic`).

Outputs UTF-8 (no BOM) + LF JSON and Markdown reports to:
  docs/research/2026-12-21-phase7a-formal/lean_paper_theorem_mapping.json
  docs/research/2026-12-21-phase7a-formal/lean_paper_theorem_mapping.md

Uses Python 3.10+ standard library only.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import json
import pathlib
import re
import subprocess
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
sys.path.insert(0, str(SCRIPT_DIR))
import verify_all_axioms as vaa  # noqa: E402

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

# ---------------------------------------------------------------------------
# Curated Paper <-> Lean mapping specification.
# Each entry maps a paper statement (or counterexample / regression) to one
# primary and zero or more supporting Lean theorems.
# Keep exact fully-qualified Lean names (without guessing!). Any theorem listed
# with `required=True` MUST exist in the compiled Lean environment.
# ---------------------------------------------------------------------------

def _item(
    name: str,
    role: str,
    scope: str,
    quantifier_note: str,
    *,
    required: bool = True,
) -> Dict[str, Any]:
    return {
        "lean_name": name,
        "role": role,
        "scope": scope,
        "quantifier_note": quantifier_note,
        "required": required,
    }


PAPER_MAPPINGS: List[Dict[str, Any]] = [
    # ---- Section 3: Formal Operational Semantics ----
    {
        "paper_id": "Lemma 3.1",
        "latex_label": "lem:cascade",
        "paper_section": "03_semantics.tex",
        "paper_title": "Iterative CascadeRelease (and reachable in-degree > 0)",
        "primary_scope": "multi-round",
        "summary": "Iterative CascadeRelease terminates, restores (I1)-(I4)&(I6), preserves Reach/self-loops, and satisfies deletion monotonicity on DFVS witnesses.",
        "audit_ref": "A5 (deg^-_root + deg^-_heap > 0 clarification)",
        "theorems": [
            _item("SSCC.lemma_1_1_cascadeRelease", "primary", "multi-round", "forall pre-release state sigma_hat and queue Q, iterative loop restores WF invariants and preserves Reach"),
            _item("SSCC.cascadeStep_preserves", "supporting", "single-step", "single cascade pop preserves PreReleaseWF, Reach, and DFVS"),
            _item("SSCC.lemma_3_1_reachable_total_inDeg_pos", "primary", "graph-combinatorial", "forall Reach_heap TG sigma o: 0 < roots o + inDeg (G_heap TG sigma) o"),
            _item("SSCC.lemma_3_1_reachable_nonimmortal_pos", "supporting", "graph-combinatorial", "under StructuralWF, reachable non-immortal o satisfies total in-degree > 0 and rc > 0"),
            _item("SSCC.lemma_3_1_prerelease_reachable_pos", "supporting", "multi-round", "under PreReleaseWF, reachable non-immortal o has total in-degree > 0 and survives CascadeRelease"),
            _item("SSCC.lemma_3_1_root_zero_heap_inDeg_witness", "counterexample-witness", "single-step", "fresh root in execAlloc initState has heap inDeg = 0 yet roots = 1"),
        ],
    },
    {
        "paper_id": "Theorem 3.2",
        "latex_label": "thm:arc",
        "paper_section": "03_semantics.tex",
        "paper_title": "ARC Accounting Preservation (incl. Axiom A1 deferred gate)",
        "primary_scope": "single-step",
        "summary": "Mutator transitions preserve (I1)-(I4)&(I6) under explicit (I6) typing/validity/freshness premises and receiver anchoring; StoreMove success vs null/OOB discard split.",
        "audit_ref": "A5 (I6 premises & StoreMoveNullOrOOB split)",
        "theorems": [
            _item("SSCC.theorem_1_arc_preservation", "primary", "single-step", "forall WF sigma and single mutator transition sigma -> sigma' with anchoring"),
            _item("SSCC.theorem_3_2_successful_storeMove", "primary", "single-step", "successful valid-slot StoreMove(u,s,y,pi): operand live, StructuralWF, u anchored & survives mu4"),
            _item("SSCC.theorem_3_2_storeMoveNullOrOOB_discard", "primary", "single-step", "failed/invalid-slot StoreMoveNullOrOOB: consumed root released, zero heap store, zero witness insert, no u survival claim"),
            _item("SSCC.theorem_1_storeCopy_preservation", "supporting", "single-step", "StoreCopy single macro-step mu1..mu4 with external-root anchor"),
            _item("SSCC.theorem_1_storeMove_preservation", "supporting", "single-step", "StoreMove single macro-step mu1..mu4 with move anchor"),
            _item("SSCC.theorem_1_clearSlot_preservation", "supporting", "single-step", "ClearSlot single macro-step"),
            _item("SSCC.store_barrier_preserves_wf", "supporting", "single-step", "mu1..mu5 barrier store preserves full WF including (I5)"),
            _item("SSCC.storeCopy_barrier_preserves_wf", "supporting", "single-step", "StoreCopy with mu5 barrier preserves full WF"),
            _item("SSCC.storeMove_barrier_preserves_wf", "supporting", "single-step", "StoreMove with mu5 barrier preserves full WF"),
            _item("SSCC.e4_unanchored_receiver_freed_in_micro4", "counterexample-witness", "single-step", "shows receiver freed in mu4 without external-root anchoring precondition"),
            _item("SSCC.deferGate_blocks_nested", "supporting", "single-step", "Axiom A1 TLS gate blocks nested GC execution"),
            _item("SSCC.deferGate_major_dominates", "supporting", "single-step", "Axiom A1 PENDING_GC_KIND Major strictly dominates Minor"),
            _item("SSCC.deferGate_outermost_flushes", "supporting", "single-step", "Axiom A1 flushes pending GC strictly at outermost depth 1 -> 0"),
        ],
    },
    # ---- Section 4: Deletion Robustness & Checked Barrier Elimination ----
    {
        "paper_id": "Lemma 4.1",
        "latex_label": "lem:homog",
        "paper_section": "04_theory.tex",
        "paper_title": "Cycle Homogeneity in G_T",
        "primary_scope": "graph-combinatorial",
        "summary": "Every vertex of a strong heap cycle under (I6) is non-prim, non-leaf, MayCycle=true, and shares one non-trivial SCC in G_T.",
        "audit_ref": "Baseline; invoked directly by LeafVal (u=y)",
        "theorems": [
            _item("SSCC.lemma_2_0_cycle_homogeneity", "primary", "graph-combinatorial", "forall WF/I6 state sigma and strong cycle C in G_heap(sigma)"),
            _item("SSCC.lemma_2_0_cycle_homogeneity_graph", "supporting", "graph-combinatorial", "graph-level cycle homogeneity under TypeGraphSound"),
        ],
    },
    {
        "paper_id": "Theorem 4.2",
        "latex_label": "thm:lwe",
        "paper_section": "04_theory.tex",
        "paper_title": "Single-Step FVS Edge Addition / Last-Written Edge",
        "primary_scope": "single-step",
        "summary": "Adding edge (u,s,y) either restores DFVS by adding u or exposes necessary pre-store conditions (C1)-(C3); lifted to trace last-written edge.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_2_1a_unconditional_restoration", "primary", "single-step", "forall G, W with IsDFVS(G,W), adding (u,s,y) yields IsDFVS(G', W union {u})"),
            _item("SSCC.theorem_2_1a_necessary_conditions", "primary", "single-step", "negated IsDFVS(G',W) implies pre-store (C1)-(C3)"),
            _item("SSCC.theorem_2_1b_trace_last_written_edge", "supporting", "finite-trace", "forall finite trace sigma_0 -> ... -> sigma_t, last-written edge satisfies (C1)-(C3)"),
        ],
    },
    {
        "paper_id": "Lemma 4.3",
        "latex_label": "lem:delmono",
        "paper_section": "04_theory.tex",
        "paper_title": "Deletion Monotonicity",
        "primary_scope": "graph-combinatorial",
        "summary": "IsDFVS(G, W) is preserved under taking any subgraph G' <= G.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.lemma_2_2_deletion_monotonicity", "primary", "graph-combinatorial", "forall subgraph G' of G, IsDFVS(G, W) -> IsDFVS(G', W)"),
            _item("SSCC.lemma_2_2_deletion_monotonicity_inter", "supporting", "graph-combinatorial", "intersection form W inter V(G')"),
        ],
    },
    {
        "paper_id": "Theorem 4.4",
        "latex_label": "thm:dfvs",
        "paper_section": "04_theory.tex",
        "paper_title": "Deletion-Robust Witness Coverage",
        "primary_scope": "graph-combinatorial",
        "summary": "For any finite directed multigraph G and subset W, DelRob_cyc(G,W) <-> DelRob(G,W) <-> IsDFVS(G,W).",
        "audit_ref": "Retained core pillar",
        "theorems": [
            _item("SSCC.theorem_4_deletion_robust_coverage", "primary", "graph-combinatorial", "forall finite multigraph G and W: DeletionRobustCoverage G W <-> IsDFVS G W"),
            _item("SSCC.theorem_4_cyclic_deletion_robust_coverage", "primary", "graph-combinatorial", "forall G, W: CyclicDeletionRobustCoverage G W <-> IsDFVS G W"),
            _item("SSCC.theorem_4_cyclic_all_iff_dfvs", "supporting", "graph-combinatorial", "combined equivalence"),
        ],
    },
    {
        "paper_id": "Corollary 4.5",
        "latex_label": "cor:dfvs-bound",
        "paper_section": "04_theory.tex",
        "paper_title": "Tight Lower Bound |W| >= tau_DFVS(G)",
        "primary_scope": "graph-combinatorial",
        "summary": "Every deletion-robust witness set has cardinality at least tau_DFVS(G), achieved tightly by a minimum DFVS.",
        "audit_ref": "Baseline (note Remark 1: not a runtime scan-time bound)",
        "theorems": [
            _item("SSCC.corollary_4_1_lower_bound", "primary", "graph-combinatorial", "forall G, W: DeletionRobustCoverage G W -> tauDFVS G <= card G W"),
            _item("SSCC.corollary_4_1_tightness", "supporting", "graph-combinatorial", "exists minimum DFVS achieving equality"),
        ],
    },
    {
        "paper_id": "Corollary 4.6",
        "latex_label": "cor:mixed",
        "paper_section": "04_theory.tex",
        "paper_title": "Mixed Graphs and Immutable-DAG Sandwich",
        "primary_scope": "graph-combinatorial",
        "summary": "When IsDAG(I), ARC- and ARC+Tarjan-resistant mixed coverage coincide with the sandwich criterion; sharp 3-vertex minimality.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.corollary_4_2_dag_sandwich_cyclic", "primary", "graph-combinatorial", "forall mixed (G,I) with IsDAG(I): cyclic mixed coverage <-> sandwich"),
            _item("SSCC.corollary_4_2_dag_sandwich_arc", "primary", "graph-combinatorial", "forall mixed (G,I) with IsDAG(I): ARC mixed coverage <-> sandwich"),
            _item("SSCC.corollary_4_2_pure_mutable_collapses", "supporting", "graph-combinatorial", "empty I collapses to DFVS"),
            _item("SSCC.corollary_4_2_immutable_scc_sufficient", "supporting", "graph-combinatorial", "non-trivial immutable SCCs are sufficient for |W| < tau_DFVS"),
            _item("SSCC.corollary_4_2_sharp_three_vertex_minimality", "supporting", "graph-combinatorial", "sharp |V|=3 minimality combining self-loop and loop-free K3"),
            _item("SSCC.ex3Loop_strict_gap", "counterexample-witness", "graph-combinatorial", "3-vertex self-loop witness |W|=1 < tau_DFVS=2"),
            _item("SSCC.ex3K3_strict_gap", "counterexample-witness", "graph-combinatorial", "3-vertex loop-free K3 witness |W|=1 < tau_DFVS=2"),
        ],
    },
    {
        "paper_id": "Proposition 4.7",
        "latex_label": "prop:2v-imp",
        "paper_section": "04_theory.tex",
        "paper_title": "2-Vertex Impossibility under IsDAG(I)",
        "primary_scope": "graph-combinatorial",
        "summary": "For |V| <= 2 and IsDAG(I), mixed coverage implies IsDFVS(G,W) and |W| >= tau_DFVS(G).",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_two_vertex_impossibility", "primary", "graph-combinatorial", "forall (G,I) with |V| <= 2 and IsDAG(I)"),
            _item("SSCC.theorem_two_vertex_no_strict_gap", "supporting", "graph-combinatorial", "no witness set has |W| < tau_DFVS"),
            _item("SSCC.theorem_two_vertex_sandwich_iff_dfvs", "supporting", "graph-combinatorial", "sandwich <-> IsDFVS"),
            _item("SSCC.theorem_two_vertex_arc_iff_dfvs", "supporting", "graph-combinatorial", "ARC coverage <-> IsDFVS"),
            _item("SSCC.theorem_two_vertex_cyclic_iff_dfvs", "supporting", "graph-combinatorial", "cyclic coverage <-> IsDFVS"),
        ],
    },
    {
        "paper_id": "Theorem 4.8",
        "latex_label": "thm:4a-gen",
        "paper_section": "04_theory.tex",
        "paper_title": "General Mixed Coverage Without IsDAG(I)",
        "primary_scope": "graph-combinatorial",
        "summary": "Exact per-cycle criteria for ARC+Tarjan-resistant and ARC-resistant coverage on arbitrary mixed multigraphs without IsDAG(I).",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_4A_general_mixed_cyclic_iff", "primary", "graph-combinatorial", "forall finite mixed (G,I) and W: MixedCyclicCoverage <-> cycle formula"),
            _item("SSCC.theorem_4A_general_mixed_arc_iff", "primary", "graph-combinatorial", "forall finite mixed (G,I) and W: MixedARCCoverage <-> cycle formula"),
        ],
    },
    {
        "paper_id": "Theorem 4.9",
        "latex_label": "thm:4a-collapse",
        "paper_section": "04_theory.tex",
        "paper_title": "Unconditional Global Collapse",
        "primary_scope": "graph-combinatorial",
        "summary": "Global equivalence MixedARCCoverage(G,I,W) <-> MixedCyclicCoverage(G,I,W) without IsDAG(I) (Remark 2 gives 3-vertex per-cycle witness separation).",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_4A_global_arc_iff_cyclic", "primary", "graph-combinatorial", "forall finite mixed (G,I) and W: global ARC <-> cyclic"),
            _item("SSCC.ex3Sep_per_cycle_arc_not_cyclic", "counterexample-witness", "graph-combinatorial", "Remark 2: 3-vertex per-cycle witness in CycleReach \\ Cyclic"),
        ],
    },
    {
        "paper_id": "Theorem 4.10",
        "latex_label": "thm:4a-decomp",
        "paper_section": "04_theory.tex",
        "paper_title": "Exact Source-SCC Residual-DAG Decomposition (W \\ Z & 3-SAT Note)",
        "primary_scope": "graph-combinatorial",
        "summary": "Peeling Z = CycleReach(I) yields acyclic I_dag and exact decomposition into source cyclic SCCs plus residual MixedSandwich on W \\ Z (upstream acyclic vertices permitted).",
        "audit_ref": "A5 (W \\ Z, 2-node immutable self-loop warning, 4n+8m 3-SAT reduction)",
        "theorems": [
            _item("SSCC.theorem_4A_exact_decomposition", "primary", "graph-combinatorial", "forall finite mixed (G,I) and W: exact decomposition via source cyclic SCCs + residual DAG sandwich"),
            _item("SSCC.theorem_4_10_exact_decomposition_residual_diff", "primary", "graph-combinatorial", "ARC decomposition explicitly using (W inter Z) and residual witness set (W \\ Z)"),
            _item("SSCC.theorem_4_10_exact_decomposition_cyclic_residual_diff", "supporting", "graph-combinatorial", "cyclic decomposition explicitly using (W inter Z) and residual witness set (W \\ Z)"),
            _item("SSCC.isSourceCyclic_allows_upstream_acyclic", "counterexample-witness", "graph-combinatorial", "witnesses acyclic vertex 0 upstream of source cyclic vertex 1 in I = {0->1, 1->1}"),
            _item("SSCC.theorem_4A_pure_immutable_source_sccs", "supporting", "graph-combinatorial", "pure-immutable Verona endpoint (E_mut = empty)"),
            _item("SSCC.residualImmDAG_isDAG", "supporting", "graph-combinatorial", "I[V \\ CycleReach(I)] is unconditionally a DAG"),
            _item("SSCC.theorem_2node_immutable_self_loop_warning", "counterexample-witness", "graph-combinatorial", "A->A, B->B, A->B all immutable: W={A} covers I yet reclaiming unrooted A leaves W'=empty and leaks B on root drop"),
            _item("SSCC.theorem_4_10_sat3_mixedSandwich_reduction", "primary", "graph-combinatorial", "general 4n+8m 3-SAT coNP-completeness reduction (Appendix Theorem A.1 / thm:app-conp): Sat3Satisfiable phi <-> not MixedSandwich G_phi I_phi W"),
            _item("SSCC.sat3Verts_length", "supporting", "graph-combinatorial", "exact vertex count |V(G_phi)| = 4n + 8m for all n, m"),
            _item("SSCC.sat3ImmGraph_isDAG", "supporting", "graph-combinatorial", "tripartite immutable subgraph I_phi is unconditionally a DAG"),
            _item("SSCC.sat3ImmGraph_max_path_len_two", "supporting", "graph-combinatorial", "immutable subgraph I_phi has maximum directed path length <= 2"),
            _item("SSCC.sat3_satisfiable_implies_not_mixedSandwich", "supporting", "graph-combinatorial", "forward direction of 4n+8m 3-SAT reduction"),
            _item("SSCC.not_mixedSandwich_implies_sat3_satisfiable", "supporting", "graph-combinatorial", "reverse direction of 4n+8m 3-SAT reduction"),
        ],
    },
    {
        "paper_id": "Proposition 4.11",
        "latex_label": "prop:4a-2v-nondag",
        "paper_section": "04_theory.tex",
        "paper_title": "Sharp 2-Vertex Threshold Without IsDAG(I)",
        "primary_scope": "graph-combinatorial",
        "summary": "Without IsDAG(I), |V| <= 1 forces IsDFVS while |V| = 2 achieves |W|=1 < tau_DFVS=2.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_4A_sharp_two_vertex_non_dag", "primary", "graph-combinatorial", "combines |V|<=1 impossibility with |V|=2 strict gap"),
            _item("SSCC.theorem_one_vertex_impossibility_general", "supporting", "graph-combinatorial", "|V|<=1 general impossibility"),
            _item("SSCC.ex2NonDAG_strict_gap", "counterexample-witness", "graph-combinatorial", "2-vertex non-DAG strict gap witness"),
        ],
    },
    {
        "paper_id": "Lemma 4.12",
        "latex_label": "lem:alias",
        "paper_section": "04_theory.tex",
        "paper_title": "Soundness of Four MayNotAlias Rules (Guardrail B)",
        "primary_scope": "single-step",
        "summary": "Each of the four MayNotAlias rules proves u != y when both operands are non-null.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.lemma_2_4_mayNotAlias", "primary", "single-step", "forall WF state and verified store u.s <- y satisfying one of the 4 MayNotAlias rules"),
        ],
    },
    {
        "paper_id": "Theorem 4.13",
        "latex_label": "thm:elim",
        "paper_section": "04_theory.tex",
        "paper_title": "Static Barrier-Elimination Soundness & Guardrails A/B",
        "primary_scope": "single-step",
        "summary": "Eliding mu5 barrier under LeafVal, subtype-quantified DiffScc (with intermediate b_s path), FreshDisjoint, or UniqueOwnedDisjoint preserves WF including (I5).",
        "audit_ref": "A5 (LeafVal u=y via Lemma 4.1, DiffScc b_s path, FreshDisjoint instance dom, UniqueOwnedDisjoint distinct slots, gamma_O vs linear-use)",
        "theorems": [
            _item("SSCC.theorem_2_3_storeCopy_elide_preserves_wf", "primary", "single-step", "forall WF sigma, StoreCopy with valid ElideReason preserves full WF"),
            _item("SSCC.theorem_2_3_storeMove_elide_preserves_wf", "primary", "single-step", "forall WF sigma, StoreMove with valid ElideReason preserves full WF"),
            _item("SSCC.theorem_4_13_leafVal_direct", "supporting", "graph-combinatorial", "LeafVal invoking Lemma 4.1 directly on v in C.verts (covers u = y uniformly)"),
            _item("SSCC.declaredFieldTypePath_explicit_chain", "supporting", "graph-combinatorial", "explicit intermediate b_s path alpha_dyn(R') -> b_s ->* alpha(T_val) ->* alpha_dyn(V')"),
            _item("SSCC.theorem_4_13_diffScc_via_declared_field", "supporting", "graph-combinatorial", "DiffScc soundness via DeclaredFieldTypePath and SubclassInheritedFieldExpansion"),
            _item("SSCC.theorem_4_13_fresh_and_uniqueOwned_explicit", "supporting", "single-step", "explicit FreshDisjoint & UniqueOwnedDisjoint preconditions (incl. DistinctOwningRootSlots)"),
            _item("SSCC.elided_edge_preserves_dfvs", "supporting", "single-step", "core edge-level DFVS preservation under the 4 rules"),
            _item("SSCC.gammaO_mono", "supporting", "single-step", "ownership lattice concretization monotonicity"),
            _item("SSCC.gammaO_val_mono", "supporting", "single-step", "unconditional monotonicity of value concretization gammaO_val (consumed = True)"),
            _item("SSCC.gammaO_val_join_sound", "supporting", "single-step", "gammaO_val soundness under lattice join"),
            _item("SSCC.gammaO_val_iff_gammaO_of_ne_consumed", "supporting", "single-step", "agrees with gammaO on all states != consumed"),
            _item("SSCC.linearUseAdmissible_consumed_prohibited", "supporting", "single-step", "orthogonal LinearUseAdmissible forbids using consumed values"),
            _item("SSCC.linearUseAdmissible_borrowed_requires_anchor", "supporting", "single-step", "orthogonal LinearUseAdmissible requires live anchor for borrowed values"),
            _item("SSCC.gammaO_val_implies_admissible_nonBorrowed", "supporting", "single-step", "value concretization implies admissibility for non-borrowed live states"),
            _item("SSCC.ownership_loop_fixpoint_sound", "supporting", "multi-round", "Kleene iteration from bot converges in <= 6*n steps to least fixpoint"),
            _item("SSCC.gammaO_unique_inDeg_zero", "supporting", "single-step", "Fresh/UniqueOwned concretization implies inDeg_heap = 0"),
            _item("SSCC.subtype_diffScc_falsifies_C1", "supporting", "graph-combinatorial", "subtype-quantified DiffScc falsifies (C1) via G_T simulation"),
            _item("SSCC.guardrail_A_ce1_borrowed_rc1_unsound", "counterexample-witness", "single-step", "Guardrail A CE1: Borrowed rc=1 unsound"),
            _item("SSCC.guardrail_A_ce2_weak_upgrade_breaks_fresh", "counterexample-witness", "single-step", "Guardrail A CE2: WeakUpgrade breaks Fresh"),
            _item("SSCC.guardrail_B_fresh_self_cycle_unsound", "counterexample-witness", "single-step", "Guardrail B: Fresh self-cycle unsound without u != y"),
            _item("SSCC.unquantified_diffScc_unsound_on_inheritance", "counterexample-witness", "single-step", "unquantified DiffScc unsound under subclassing"),
        ],
    },
    {
        "paper_id": "Theorem 4.14",
        "latex_label": "thm:coreir-sound",
        "paper_section": "04_theory.tex",
        "paper_title": "Core-IR Checker Soundness",
        "primary_scope": "finite-trace",
        "summary": "Under FieldSchema, CallOracleSound, and InitFrameInv, every reachable state of a checkFunction-accepted Core-IR function preserves FrameInv, WF, barrier-elimination preconditions, and MajorGC completeness.",
        "audit_ref": "Audit p. 15 full Lean correspondence",
        "theorems": [
            _item("SSCC.CoreIR.theorem_1_checker_soundness_trace", "primary", "finite-trace", "forall finite CoreTrace accepted by checkFunction under TCB interfaces"),
            _item("SSCC.CoreIR.theorem_1_checker_soundness_step", "supporting", "single-step", "inductive single-step preservation of FrameInv & WF"),
            _item("SSCC.CoreIR.theorem_1_elide_sites_satisfy_barrier_elimination", "supporting", "finite-trace", "every elided FieldStore site in an accepted trace satisfies Theorem 4.13"),
            _item("SSCC.CoreIR.theorem_1_checked_majorGC_complete", "supporting", "finite-trace", "subsequent parametric MajorGC achieves U(sigma*) = empty"),
            _item("SSCC.CoreIR.theorem_1_checked_majorGC_base_sscc", "supporting", "finite-trace", "Base SSCC instantiation"),
            _item("SSCC.CoreIR.theorem_1_checked_majorGC_dfs_fvs", "supporting", "finite-trace", "DFS-FVS instantiation"),
            _item("SSCC.CoreIR.dominators_trace_visited", "supporting", "finite-trace", "trace-level dominator soundness"),
            _item("SSCC.CoreIR.strictlyDominates_last_exec", "supporting", "finite-trace", "strict dominance last-execution extraction"),
            _item("SSCC.CoreIR.unescaped_between_trace_sound", "supporting", "finite-trace", "CFG-wide non-escape trace soundness"),
            _item("SSCC.CoreIR.defined_strictly_before_no_redef", "supporting", "finite-trace", "strict SSA definition ordering without redefinition"),
            _item("SSCC.CoreIR.regRootCount_distinct_rootSlots", "supporting", "single-step", "explicit Pigeonhole distinct root-slot accounting"),
            _item("SSCC.CoreIR.r8_guarantees_E4_receiver_anchor", "supporting", "finite-trace", "R8/R8c guarantees E4 external-root receiver anchoring"),
        ],
    },
    {
        "paper_id": "Theorem 4.15 (2A)",
        "latex_label": "thm:coreir-equiv",
        "paper_section": "04_theory.tex",
        "paper_title": "Lockstep Full-Heap Bisimulation (elideMode true vs false)",
        "primary_scope": "finite-trace",
        "summary": "Lockstep mutator and synchronized MajorGC execution under elideMode=true vs false yields HeapWitnessEquiv (identical live heap, roots, weak blocks, PCs, regs, return value; differing only in S_new/S_old).",
        "audit_ref": "Audit p. 4 (2A retained; CallOracleSound audit)",
        "theorems": [
            _item("SSCC.CoreIR.theorem_2A_lockstep_obs_equiv", "primary", "finite-trace", "forall finite CoreTrace under elideMode=true with synchronized MajorGC and deterministic CallOracle"),
            _item("SSCC.CoreIR.theorem_2A_lockstep_step", "supporting", "single-step", "single lockstep mutator/Call/MajorGC step preserves ExecWitnessEquiv"),
        ],
    },
    {
        "paper_id": "Theorem 4.15 (2B)",
        "latex_label": "thm:coreir-equiv",
        "paper_section": "04_theory.tex",
        "paper_title": "Asynchronous GC-Stuttering Bisimulation (StrongSafeCoreStep fragment)",
        "primary_scope": "finite-trace",
        "summary": "Restricted strictly to StrongSafeCoreStep (excluding WeakUpgrade, raw address/refcount inspection, GC timing) plus CallOracleSound preserving ExecReachObsEquiv; independent MinorGC/MajorGC stutter silently preserving reachable-heap equivalence.",
        "audit_ref": "A1 (P0: StrongSafeCoreStep restriction, CallOracle soundness, ObjId renaming, weak self-loop counterexample)",
        "theorems": [
            _item("SSCC.CoreIR.theorem_2B_async_gc_obs_equiv", "primary", "finite-trace", "forall finite CoreTrace whose mutator steps lie in StrongSafeCoreStep interleaved with arbitrary GCStep"),
            _item("SSCC.CoreIR.theorem_2B_async_gc_obs_equiv_two_sided", "primary", "finite-trace", "arbitrary independent GC schedules on BOTH sides under StrongSafeCoreStep"),
            _item("SSCC.CoreIR.theorem_2B_async_gc_obs_iso", "primary", "finite-trace", "two-sided async GC bisimulation modulo dynamic fresh-object bijection ObjRenaming"),
            _item("SSCC.CoreIR.theorem_2B_strong_step", "supporting", "single-step", "single StrongSafeCoreStep preserves ExecReachObsEquiv"),
            _item("SSCC.CoreIR.theorem_2B_strong_iso_step", "supporting", "single-step", "single StrongSafeCoreStep preserves ExecReachObsIso modulo ObjRenaming"),
            _item("SSCC.CoreIR.execAlloc_reachObsIso", "supporting", "single-step", "fresh allocation with arbitrary distinct ObjIds o1, o2 preserves ReachObsIso via extendFresh"),
            _item("SSCC.CoreIR.reachObsIso_id_iff", "supporting", "graph-combinatorial", "ReachObsIso with identity renaming coincides with ReachObsEquiv"),
            _item("SSCC.CoreIR.theorem_2B_async_gc_stutter_left", "supporting", "single-round", "left-side async MinorGC/MajorGC stutters silently under ExecReachObsEquiv"),
            _item("SSCC.CoreIR.theorem_2B_async_gc_stutter_right", "supporting", "single-round", "right-side async MinorGC/MajorGC stutters silently under ExecReachObsEquiv"),
            _item("SSCC.CoreIR.theorem_2B_async_gc_inject_right", "supporting", "finite-trace", "closure of AsyncGCEquivTrace under injecting right-side GCStep"),
            _item("SSCC.CoreIR.theorem_2B_async_gc_inject_right_list", "supporting", "finite-trace", "injects finite list of right-side MinorGC/MajorGC steps at a safe point"),
            _item("SSCC.CoreIR.strongSafeCoreStep_excludes_weak", "supporting", "single-step", "StrongSafeCoreStep strictly excludes weakDowngrade, weakUpgrade, and weakRelease"),
            _item("SSCC.CoreIR.callOracleSound_det_implies_reachObsCongruent", "supporting", "single-step", "CallOracleSound + CallOracleDeterministic implies CallOracleReachObsCongruent"),
            _item("SSCC.CoreIR.call_step_preserves_execReachObsEquiv", "supporting", "single-step", "existential Call step simulation preserving ExecReachObsEquiv"),
            _item("SSCC.CoreIR.call_step_det_preserves_execReachObsEquiv", "supporting", "single-step", "universal all-runs Call non-interference (no divergent scalars from inWitness/GC metadata)"),
            _item("SSCC.CoreIR.witnessInspectingOracle_deterministic", "supporting", "single-step", "witnessInspectingOracle is functionally deterministic on raw states"),
            _item("SSCC.CoreIR.witnessInspectingOracle_abi_sound", "supporting", "single-step", "witnessInspectingOracle satisfies ABI soundness (FrameInv & WF preservation)"),
            _item("SSCC.CoreIR.witnessInspectingOracle_not_sound", "counterexample-witness", "single-step", "deterministic ABI-sound oracle inspecting inWitness violates CallOracleSound"),
            _item("SSCC.CoreIR.weakSelfLoopFn_checked", "supporting", "graph-combinatorial", "5-line weak self-loop CoreIR program accepted by checkFunction with zero elided barriers"),
            _item("SSCC.CoreIR.weakLoopFork_wf_and_unreachable", "supporting", "graph-combinatorial", "post-drop_root state satisfies WF and Unreachable 0"),
            _item("SSCC.CoreIR.theorem_2B_weak_self_loop_gc_vs_nogc_separation", "counterexample-witness", "finite-trace", "MajorGC before WeakUpgrade yields null/false vs no-GC yields ptr 0/true (for all admissible U)"),
            _item("SSCC.CoreIR.theorem_weak_self_loop_no_gc_recovery", "counterexample-witness", "finite-trace", "no subsequent GC sequence can restore invalidated weakCB 0.target"),
            _item("SSCC.CoreIR.theorem_gc_no_finalizer_resurrection_vs_weak_upgrade_resurrection", "supporting", "single-round", "distinguishes no user-finalizer resurrection during GC from WeakUpgrade resurrection before GC"),
        ],
    },
    # ---- Section 5: Generational CSR Collector, Refinement, Liveness & Compression ----
    {
        "paper_id": "Lemma 5.1",
        "latex_label": "lem:trichotomy",
        "paper_section": "05_collector.tex",
        "paper_title": "Closure, Exact Trial-RC, and Cycle Trichotomy",
        "primary_scope": "single-round",
        "summary": "M and D are out-closed in G_cyc; trial_rc equals external root + outside-M in-degree; every cycle lies wholly in D, Gamma, or V \\ M; Phase 2b maintains DFVS.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.lemma_2_5_M_out_closed", "supporting", "single-round", "M is closed under outgoing G_cyc edges"),
            _item("SSCC.lemma_2_5_D_out_closed", "supporting", "single-round", "D is closed under outgoing G_cyc edges"),
            _item("SSCC.lemma_2_5_trialRc_exact", "primary", "single-round", "exact trial_rc = root + inDeg_{V \\ M}"),
            _item("SSCC.lemma_2_5_trialRc_pos_iff", "supporting", "single-round", "positivity characterization of trial_rc"),
            _item("SSCC.lemma_2_5_cycle_trichotomy", "primary", "single-round", "every strong cycle lies wholly in D, Gamma, or V \\ M"),
            _item("SSCC.lemma_2_5_phase2b_dfvs", "primary", "single-round", "Phase 2b yields DFVS on V \\ Gamma"),
            _item("SSCC.lemma_2_5_base_discarded_acyclic", "supporting", "single-round", "Base SSCC admissibility helper"),
        ],
    },
    {
        "paper_id": "Theorem 5.2",
        "latex_label": "thm:sound",
        "paper_section": "05_collector.tex",
        "paper_title": "Parametric Collector Soundness",
        "primary_scope": "single-round",
        "summary": "For any WF sigma and admissible SurvivorOperator U, CollectRound, MinorGC, full-drain MajorGC, and Dirty-Seed MajorGC preserve roots, Reach, surviving reachable subgraph, and full WF.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_2_collectRound_sound", "primary", "single-round", "forall WF sigma and admissible U, single CollectRound preserves Reach & WF"),
            _item("SSCC.theorem_2_minorGC_sound", "supporting", "single-round", "MinorGC instantiation"),
            _item("SSCC.theorem_2_majorGC_sound", "supporting", "multi-round", "full-drain MajorGC loop soundness"),
            _item("SSCC.theorem_2_dirtySeedMajorGC_sound", "supporting", "multi-round", "2-tier Dirty-Seed CSR MajorGC soundness"),
        ],
    },
    {
        "paper_id": "Lemma 5.3",
        "latex_label": "lem:source-scc",
        "paper_section": "05_collector.tex",
        "paper_title": "Source-SCC and Seeded Progress",
        "primary_scope": "single-round",
        "summary": "Every source SCC K of G_heap[U(sigma)] has zero roots/external edges, is non-trivial in V_cyc, intersects W(sigma), and is collected into Gamma whenever K intersects Seeds.",
        "audit_ref": "Referenced by refined 5.9 proof (direct MinorGC reclaim)",
        "theorems": [
            _item("SSCC.lemma_3_1_exists_sourceSCC", "supporting", "graph-combinatorial", "nonempty U contains a source SCC"),
            _item("SSCC.lemma_3_1_sourceSCC_props", "primary", "graph-combinatorial", "zero roots, zero external in-edges, non-trivial, subset V_cyc, hits W"),
            _item("SSCC.lemma_3_2_seeded_sourceSCC_progress", "primary", "single-round", "K inter Seeds != empty implies K subset Gamma"),
            _item("SSCC.lemma_3_2_fullDrain_deletes_all_sources", "supporting", "single-round", "full-drain round deletes every source SCC of U"),
        ],
    },
    {
        "paper_id": "Theorem 5.4",
        "latex_label": "thm:complete",
        "paper_section": "05_collector.tex",
        "paper_title": "Unified Parametric MajorGC Completeness",
        "primary_scope": "multi-round",
        "summary": "For any WF sigma and admissible U (incl. Base SSCC & DFS-FVS), full-drain MajorGC terminates with U(sigma*) = empty.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_3A_majorGC_complete", "primary", "multi-round", "forall WF sigma and admissible U, full-drain MajorGC achieves U(sigma*) = empty"),
            _item("SSCC.theorem_3A_majorGC_height_bound", "supporting", "multi-round", "round bound min(|V|, h) + 1"),
            _item("SSCC.uniform_instantiation_base_sscc", "supporting", "multi-round", "Base SSCC instantiation"),
            _item("SSCC.uniform_instantiation_dfs_fvs", "supporting", "multi-round", "DFS-FVS instantiation"),
        ],
    },
    {
        "paper_id": "Theorem 5.5",
        "latex_label": "thm:dirty",
        "paper_section": "05_collector.tex",
        "paper_title": "Dirty-Seed MajorGC Refinement",
        "primary_scope": "multi-round",
        "summary": "2-tier Dirty-Seed CSR MajorGC terminates with WF, U(sigma*) = empty, exact same reclaimed set U(sigma) as full-drain, and zero verify-full-rescan residue.",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_3C_dirtySeedMajorGC_refinement", "primary", "multi-round", "forall WF sigma and admissible U, exact set equivalence with full-drain"),
            _item("SSCC.theorem_3C_verify_full_rescan_zero", "supporting", "multi-round", "independent full rescan reclaims 0 extra objects"),
            _item("SSCC.dirtySeed_step_preserves_IH", "supporting", "single-round", "inductive invariant that P_r hits every source SCC of U(sigma^{(r)})"),
        ],
    },
    {
        "paper_id": "Theorem 5.6",
        "latex_label": "thm:term",
        "paper_section": "05_collector.tex",
        "paper_title": "Parametric Termination",
        "primary_scope": "multi-round",
        "summary": "CascadeRelease, single round, full-drain MajorGC, and Dirty-Seed CSR MajorGC terminate in finite steps/rounds (bounded by min(|V|, h) + 1).",
        "audit_ref": "Baseline",
        "theorems": [
            _item("SSCC.theorem_5_1_cascadeRelease_termination", "supporting", "multi-round", "lexicographic (|V|, |Q|) termination of CascadeRelease"),
            _item("SSCC.theorem_5_2_single_round_finite_termination", "supporting", "single-round", "single CollectRound terminates finitely"),
            _item("SSCC.theorem_5_3_majorGC_termination", "primary", "multi-round", "full-drain MajorGC terminates in <= min(|V|, h) + 1 rounds"),
            _item("SSCC.theorem_5_3_dirtySeedMajorGC_termination", "primary", "multi-round", "Dirty-Seed CSR MajorGC terminates finitely"),
        ],
    },
    {
        "paper_id": "Theorem 5.7",
        "latex_label": "thm:narrow-dirty",
        "paper_section": "05_collector.tex",
        "paper_title": "Cascade-Only Narrow Dirty-Seed Refinement (exact white-set formula)",
        "primary_scope": "multi-round",
        "summary": "P_r^{casc+} and P_r^{casc} preserve exact per-round white set Gamma = C \\ Reach_{G[C]}(A_0) on identical heap inputs and identical final surviving heap U(sigma*) = empty; inter-round S_old metadata and trailing empty scans may differ (see {A,B,X,Q} counterexample).",
        "audit_ref": "A4 (P0: exact white-set formula & {A,B,X,Q} metadata-divergence CE)",
        "theorems": [
            _item("SSCC.theorem_4B_narrowDirtySeedMajorGC_refinement", "primary", "multi-round", "forall WF sigma and admissible U, narrow dirty-seed achieves exact same final live heap as full-drain"),
            _item("SSCC.theorem_5_7_exact_whiteGamma_formula", "primary", "single-round", "exact white-set formula whiteGamma = V_cyc \\ Reach_{G_cyc}(A_0) whenever seeds hit all unreachable source SCCs"),
            _item("SSCC.theorem_5_7_round0_exact_whiteGamma", "supporting", "single-round", "Round 0 instantiation of exact white-set formula"),
            _item("SSCC.theorem_5_7_dirtySeed_round_exact_whiteGamma", "supporting", "single-round", "Dirty-seed round instantiation of exact white-set formula"),
            _item("SSCC.theorem_5_7_per_round_same_white_and_survivors", "primary", "single-round", "any two admissible operators & source-covering seed modes from HeapCoreEquiv yield identical Gamma, reclaimed count, and HeapCoreEquiv heap"),
            _item("SSCC.whiteGamma_subset_exactSourceGamma", "supporting", "single-round", "whiteGamma subset V_cyc \\ Reach_{G_cyc}(A_0)"),
            _item("SSCC.theorem_4B_dirtySeedMajorGCNarrow_sound", "supporting", "multi-round", "narrow dirty-seed soundness"),
            _item("SSCC.theorem_4B_verify_full_rescan_zero", "supporting", "multi-round", "verifyFullRescanGammaCount = 0"),
            _item("SSCC.collectRoundNarrow_eq_collectRound_state", "supporting", "single-round", "identical post-cascade state for same heap input"),
            _item("SSCC.collectRoundNarrow_dirty_spec", "supporting", "single-round", "narrow seed specification"),
            _item("SSCC.narrowDirtySeed_step_preserves_IH", "supporting", "single-round", "IH: P_r^{casc+} hits every source SCC of U(sigma^{(r)})"),
            _item("SSCC.uniform_instantiation_narrow_base_sscc", "supporting", "multi-round", "Base SSCC instantiation"),
            _item("SSCC.uniform_instantiation_narrow_dfs_fvs", "supporting", "multi-round", "DFS-FVS instantiation"),
            _item("SSCC.narrow_eliminates_live_target_rescan", "counterexample-witness", "single-round", "witnesses elimination of direct Gamma -> V_cyc rescan"),
            _item("SSCC.ce57_wf", "supporting", "graph-combinatorial", "4-node {A,B,X,Q} counterexample initial state satisfies WF"),
            _item("SSCC.ce57_wide_vs_narrow_metadata_divergence", "counterexample-witness", "multi-round", "Wide vs Narrow vs Full-Drain yield liveIds=[3] (HeapCoreEquiv) while sOld diverges ([] vs [3]) and round counts diverge (2 vs 3)"),
            _item("SSCC.sepLiveTargetState_wf", "supporting", "graph-combinatorial", "trailing empty-scan separation state satisfies WF"),
            _item("SSCC.ce57_wide_vs_narrow_trailing_empty_scan_divergence", "counterexample-witness", "multi-round", "Wide takes 2 rounds (trailing empty scan) vs Narrow 1 round with identical liveIds=[1]"),
        ],
    },
    {
        "paper_id": "Proposition 5.8",
        "latex_label": "prop:4b-sharp",
        "paper_section": "05_collector.tex",
        "paper_title": "Sharpness of P_r^{casc+} (CE1 & CE2)",
        "primary_scope": "counterexample-witness",
        "summary": "CE1 (witness-only filter; 0->0 self-loop, no roots, Box 1, 2<->3, W={0,3}) and CE2 (non-V_cyc parent filter) both fail completeness.",
        "audit_ref": "A4 (CE1 explicit 0->0 self-loop, zero roots, Box, WF verification)",
        "theorems": [
            _item("SSCC.ce4b1_wf", "supporting", "counterexample-witness", "CE1 initial state satisfies WF (I1)-(I6)"),
            _item("SSCC.ce4b1_audit_props", "supporting", "counterexample-witness", "explicitly verifies 0->0 self-loop, zero external roots, non-MayCycle Box bridge 1, sNew=[0], sOld=[3]"),
            _item("SSCC.sharpness_ce1_witness_only_filter_incomplete", "primary", "counterexample-witness", "witness-only filter leaks {2,3} on ce4b1_state"),
            _item("SSCC.ce4b2_wf", "supporting", "counterexample-witness", "CE2 initial state satisfies WF (I1)-(I6)"),
            _item("SSCC.sharpness_ce2_noncyc_cascade_parent_only_incomplete", "primary", "counterexample-witness", "non-V_cyc parent filter leaks {3,4} on ce4b2_state"),
        ],
    },
    {
        "paper_id": "Theorem 5.9",
        "latex_label": "thm:liveness",
        "paper_section": "05_collector.tex",
        "paper_title": "Automatic Scheduling Liveness (Coupled 2|S_old|)",
        "primary_scope": "infinite-trace",
        "summary": "Under (F1)+(F2)+(F3) on GenTrace, every persistently strongly unreachable object is automatically reclaimed; S_new unreachable source SCCs may be reclaimed directly by MinorGC/5.3. Includes Remark 3 quiescence fallback and Boundaries 1-4.",
        "audit_ref": "A3 (proof note: S_new source SCCs can be reclaimed directly by 5.3/MinorGC)",
        "theorems": [
            _item("SSCC.theorem_3B_automatic_liveness", "primary", "infinite-trace", "forall infinite GenTrace tr, t0, o: persistent Unreachable + F1 + F2 + F3 -> exists t2 >= t0, o not live"),
            _item("SSCC.theorem_3B_reclaimed_or_weak_resurrected", "supporting", "infinite-trace", "tightened disjunctive form on coupled GenTrace (requires initial Unreachable + explicit WeakResurrected)"),
            _item("SSCC.minorGC_reclaims_sNew_seeded_sourceSCC", "supporting", "single-round", "S_new-seeded unreachable source SCC reclaimed directly by MinorGC (no forced S_old promotion)"),
            _item("SSCC.minorGC_sOld_empty_reclaims_all_sources", "supporting", "single-round", "when S_old = empty, MinorGC directly reclaims every unreachable source SCC"),
            _item("SSCC.weakUpgradeAncestorStep_implies_reach", "supporting", "single-step", "WeakUpgrade of unreachable ancestor places descendant into Reach_heap"),
            _item("SSCC.execWeakUpgrade_reentry_iff_ancestor", "supporting", "single-step", "characterizes re-entry into Reach_heap under execWeakUpgrade via ancestor relation"),
            _item("SSCC.collectRound_preserves_unreachable", "supporting", "single-round", "CollectRound never turns an unreachable object reachable"),
            _item("SSCC.explicit_k_star_crosses_T_major", "supporting", "meta-arithmetic", "explicit crossing bound k* for coupled T_major"),
            _item("SSCC.theorem_3B_quiescence_explicit_majorGC_fallback", "supporting", "multi-round", "Remark 3: explicit MajorGC fallback on quiescence"),
            _item("SSCC.theorem_3B_trace_explicit_majorGC_fallback", "supporting", "infinite-trace", "Remark 3 trace-level explicit MajorGC fallback"),
            _item("SSCC.boundary_1_small_sNew_quiescence", "counterexample-witness", "infinite-trace", "Boundary 1: small S_new quiescence"),
            _item("SSCC.boundary_2_leaf_only_allocs", "counterexample-witness", "infinite-trace", "Boundary 2: leaf-only allocations"),
            _item("SSCC.boundary_3_critical_growth_rate_half", "counterexample-witness", "infinite-trace", "Boundary 3: growth rate rho >= 1/2"),
            _item("SSCC.boundary_4_weak_resurrection", "counterexample-witness", "infinite-trace", "Boundary 4: WeakUpgrade resurrection"),
        ],
    },
    {
        "paper_id": "Theorem 5.10",
        "latex_label": "thm:anti-inv-sched",
        "paper_section": "05_collector.tex",
        "paper_title": "Zero Direct |S_old| Dependence (Anti-Inversion Scheduling)",
        "primary_scope": "meta-arithmetic",
        "summary": "T_major_AI has zero direct dependence on |S_old| for fixed (L, L_base, b_maj); cross-variant alloc_idx equality holds under exogenous shared clock or identical trigger-input trajectory; indirect Minor feedback causes 2N vs 4N-2 divergence at N=2^20.",
        "audit_ref": "A3 (P0: tighten quantifier + N=2^20 indirect Minor-feedback CE)",
        "theorems": [
            _item("SSCC.theorem_5_10_T_major_AI_no_direct_sOld_dependence", "primary", "meta-arithmetic", "for fixed (L_base, L, b_maj) and HeapCoreEquiv states, T_major_AI and aiMajorTriggerPred have zero direct |S_old| dependence"),
            _item("SSCC.theorem_5_10_cross_variant_major_index_equality", "primary", "infinite-trace", "under identical exogenous/trigger-input trajectory, tr1.isMajor t <-> tr2.isMajor t and equal Major alloc_idx"),
            _item("SSCC.majorGC_same_liveCycCount_across_operators", "supporting", "multi-round", "equal post-MajorGC liveCycCount across admissible operators"),
            _item("SSCC.ce510_pair_compression_gap", "counterexample-witness", "single-round", "per rooted 2-cycle: Base retains 2 witnesses vs DFS-FVS retains 1"),
            _item("SSCC.ce510_pair_parallel_write_and_minor_divergence", "counterexample-witness", "single-round", "parallel writes + root drops give Base sNew=[] vs FVS sNew=[1]; Minor reclaims {0,1} on FVS"),
            _item("SSCC.ce510_indirect_minor_feedback_divergence", "counterexample-witness", "meta-arithmetic", "N=B_max=2^20: for all b_min, b_maj, Minor drops FVS L 2N->2; next Major crosses at 2N (2,097,152) vs 4N-2 (4,194,302)"),
        ],
    },
    {
        "paper_id": "Lemma 5.11",
        "latex_label": "lem:ai-cross",
        "paper_section": "05_collector.tex",
        "paper_title": "Unconditional Decoupled Threshold Crossing",
        "primary_scope": "meta-arithmetic",
        "summary": "Explicit k* crosses T_major_AI for any 0 <= a < b and any |S_old|/rho; Boundary 3 eliminated (L=4096, L_base=4096, b_maj=4096, alloc_ctr=0: first integer-floor crossing k=8190, exact zero-remainder 2L/3 crossing k=8192, universal B_max=2^20 bound).",
        "audit_ref": "A3 (explicit 8190 floor / 8192 exact / 2^20 universal trajectory)",
        "theorems": [
            _item("SSCC.explicit_k_star_crosses_T_major_general", "primary", "meta-arithmetic", "forall rational slope 0 <= a < b and L_base, L1, ctr1, b_maj"),
            _item("SSCC.explicit_k_star_crosses_T_major_AI", "primary", "meta-arithmetic", "instantiation at a=2, b=3"),
            _item("SSCC.boundary_3_eliminated_under_AI", "supporting", "meta-arithmetic", "crossing at k=8192 on Boundary 3 trajectory"),
            _item("SSCC.boundary_3_AI_exact_trajectory", "primary", "meta-arithmetic", "exact trajectory from L=L_base=b_maj=4096, alloc_ctr=0: 8189 fails, 8190 first integer-floor crossing, 8192 exact 2L/3 crossing, B_max=2^20 universal bound"),
        ],
    },
    {
        "paper_id": "Theorem 5.12",
        "latex_label": "thm:liveness-ai",
        "paper_section": "05_collector.tex",
        "paper_title": "Anti-Inversion Automatic Scheduling Liveness (Theorem 3B-AI)",
        "primary_scope": "infinite-trace",
        "summary": "Under FairF2_W alone (zero F1, zero F3), every persistently strongly unreachable o in U(sigma_{t0}) is automatically reclaimed; disjunctive form MUST restrict to initially unreachable o and define explicit WeakResurrected (incl. ancestor upgrade).",
        "audit_ref": "A2 (P0: add initial Unreachable premise + explicit WeakResurrected + permanent-root CE)",
        "theorems": [
            _item("SSCC.theorem_3B_AI_automatic_liveness", "primary", "infinite-trace", "forall DecoupledGenTrace tr, t0, o: persistent Unreachable + FairF2_W -> exists t2 >= t0, o not live"),
            _item("SSCC.theorem_3B_AI_reclaimed_or_weak_resurrected", "primary", "infinite-trace", "Phase 7A tightened: initial SafeState.Unreachable TG (tr.state t0) o + FairF2_W -> Reclaimed or WeakResurrected (incl. ancestor upgrade)"),
            _item("SSCC.ce512_permanent_root_neither_reclaimed_nor_weak_resurrected", "counterexample-witness", "infinite-trace", "permanently rooted 0 with W=empty (vacuous FairF2_W) is neither reclaimed nor weak-resurrected"),
            _item("SSCC.ce512_ancestor_weakUpgrade_resurrects_descendant", "counterexample-witness", "single-step", "upgrading unreachable ancestor 0 resurrects descendant 1 (hasWeak=false) into Reach_heap"),
        ],
    },
    {
        "paper_id": "Theorem 5.13",
        "latex_label": "thm:fvs",
        "paper_section": "05_collector.tex",
        "paper_title": "Major-GC DFS-FVS Admissibility & Inherited Theorems",
        "primary_scope": "multi-round",
        "summary": "3-color DFS back-edge targets hit every cycle per SCC, making --sscc-compress-fvs admissible and monotone (|W'_fvs| <= |W'_base|), inheriting 5.2, 5.4, 5.5, 5.6, 5.7 (refined), 5.9, and 5.12 (refined). Includes single-rep CE2/CE4 exclusions.",
        "audit_ref": "A3 (explicitly list & machine-prove inherited theorems incl. refined 5.7 & 5.12)",
        "theorems": [
            _item("SSCC.DFSForest.lemma_6_1_non_back_edge_finish", "supporting", "graph-combinatorial", "non-back-edges strictly decrease DFS finish time"),
            _item("SSCC.DFSForest.cycle_has_back_edge", "supporting", "graph-combinatorial", "every directed cycle contains a DFS back-edge"),
            _item("SSCC.DFSForest.lemma_6_1_dfvs_targets", "primary", "graph-combinatorial", "back-edge targets form a DFVS"),
            _item("SSCC.DFSForest.lemma_6_1_dfvs_sources", "supporting", "graph-combinatorial", "back-edge sources form a DFVS"),
            _item("SSCC.DFSForest.lemma_6_1_back_edge_same_scc", "supporting", "graph-combinatorial", "back-edge endpoints lie in same SCC"),
            _item("SSCC.DFSForest.lemma_6_1_per_scc_dfvs", "supporting", "graph-combinatorial", "per-SCC back-edge targets form local DFVS"),
            _item("SSCC.baseSurvivors_admissible", "supporting", "single-round", "Base SSCC survivor operator admissible"),
            _item("SSCC.theorem_6_2_dfsFvs_admissible", "primary", "single-round", "DFS-FVS survivor operator admissible"),
            _item("SSCC.theorem_6_2_dfsFvs_monotone", "primary", "single-round", "|W'_surv,fvs| <= |W'_surv,base|"),
            _item("SSCC.theorem_6_2_dfsFvs_nonempty_of_cyclic", "supporting", "single-round", "dfsFvsSurvivors retains >= 1 witness in every cyclic SCC of G[D]"),
            _item("SSCC.theorem_6_2_post_phase3_dfvs", "supporting", "single-round", "post-Phase-3 DFVS preserved"),
            _item("SSCC.runDfsFvsMajor_complete_and_sound", "supporting", "multi-round", "DFS-FVS soundness & completeness across all 3 MajorGC modes (fullDrain, dirtyWide, dirtyNarrow)"),
            _item("SSCC.theorem_5_13_dfs_fvs_instantiates_5_12", "primary", "infinite-trace", "DFS-FVS trace explicitly instantiates tightened Theorem 5.12"),
            _item("SSCC.theorem_5_13_dfs_fvs_full_instantiation", "primary", "infinite-trace", "jointly instantiates 5.2, 5.4, 5.5, 5.6, refined 5.7 (exact white-set formula), h+1 bound, non-empty cyclic retention, and refined 5.12"),
            _item("SSCC.ce2_W_rep_fails_coverage", "counterexample-witness", "graph-combinatorial", "single-rep 2-node self-loop fails coverage"),
            _item("SSCC.ce2_split_leak_mechanism", "counterexample-witness", "graph-combinatorial", "single-rep 2-node split leak mechanism"),
            _item("SSCC.ce4_W_rep_fails_coverage", "counterexample-witness", "graph-combinatorial", "single-rep 4-node asymmetric SCC fails coverage"),
            _item("SSCC.ce4_split_leak_mechanism", "counterexample-witness", "graph-combinatorial", "single-rep 4-node split leak mechanism"),
        ],
    },
    # ---- Core-IR Regression Suite ----
    {
        "paper_id": "Suite CoreIRTests",
        "latex_label": "sec:coreir-sound",
        "paper_section": "04_theory.tex",
        "paper_title": "Mechanized Core-IR Positive & Negative Regression Theorems",
        "primary_scope": "regression-test",
        "summary": "Kernel-checked positive acceptance proofs (4 rules) and negative rejection proofs (Guardrail A1/A2, B, ADR-0015, R8 double-consume, R8c dangling borrow).",
        "audit_ref": "Baseline regression suite",
        "theorems": [
            _item("SSCC.CoreIR.test_pos_fresh_alloc_loop", "regression-test", "regression-test", "positive FreshDisjoint loop"),
            _item("SSCC.CoreIR.test_pos_moveUnique_pigeonhole", "regression-test", "regression-test", "positive UniqueOwnedDisjoint Pigeonhole"),
            _item("SSCC.CoreIR.test_pos_leafVal", "regression-test", "regression-test", "positive LeafVal"),
            _item("SSCC.CoreIR.test_pos_diffScc_closed_acyclic", "regression-test", "regression-test", "positive DiffScc closed acyclic"),
            _item("SSCC.CoreIR.test_neg_guardrail_A1_borrowed_recv", "regression-test", "regression-test", "rejects Borrowed receiver"),
            _item("SSCC.CoreIR.test_neg_guardrail_A2_weak_escape", "regression-test", "regression-test", "rejects weak-escaped Fresh"),
            _item("SSCC.CoreIR.test_neg_guardrail_B_self_cycle", "regression-test", "regression-test", "rejects Fresh self-cycle"),
            _item("SSCC.CoreIR.test_neg_adr0015_base_sub_diffScc", "regression-test", "regression-test", "rejects Base/Sub unquantified DiffScc"),
            _item("SSCC.CoreIR.test_neg_r8_double_consume", "regression-test", "regression-test", "rejects R8 double consume"),
            _item("SSCC.CoreIR.test_neg_r8c_dangling_borrow", "regression-test", "regression-test", "rejects R8c dangling borrow"),
        ],
    },
]

# Explicit tracking for the 4 mandatory Audit p. 15 core counterexamples.
# Populated with exact Phase 7A Lean theorem names once @lean-obsequiv / @lean-sched-coll hand off.
CORE_COUNTEREXAMPLES: List[Dict[str, Any]] = [
    {
        "ce_id": "CE-4.15-WeakSelfLoop",
        "paper_id": "Theorem 4.15 (2B)",
        "audit_ref": "A1 (Talqor-Audit.md p. 4, kit/traces.py L27-31)",
        "description": "x = alloc(); x.next = x; w = weak(x); drop_root(x); return weak_upgrade(w) != null (MajorGC before upgrade -> false; no GC -> true).",
        "excluding_hypothesis": "StrongSafeCoreStep restricts mutator steps to exclude WeakUpgrade, raw address/refcount inspection, and GC timing; CallOracleSound preserves ExecReachObsEquiv.",
        "lean_theorems": [
            "SSCC.CoreIR.weakSelfLoopFn_checked",
            "SSCC.CoreIR.weakLoopFork_wf_and_unreachable",
            "SSCC.CoreIR.theorem_2B_weak_self_loop_gc_vs_nogc_separation",
            "SSCC.CoreIR.theorem_weak_self_loop_no_gc_recovery",
            "SSCC.CoreIR.theorem_gc_no_finalizer_resurrection_vs_weak_upgrade_resurrection",
            "SSCC.CoreIR.strongSafeCoreStep_excludes_weak",
            "SSCC.CoreIR.witnessInspectingOracle_not_sound",
        ],
    },
    {
        "ce_id": "CE-5.12-PermanentRoot",
        "paper_id": "Theorem 5.12",
        "audit_ref": "A2 (Talqor-Audit.md p. 4, kit/traces.py L61-63)",
        "description": "Permanently rooted object r with W = empty (vacuous FairF2_W) and infinite scalar stutter is neither reclaimed nor weak-resurrected.",
        "excluding_hypothesis": "Initial unreachability premise `SafeState.Unreachable TG (tr.state t0) o` added to theorem_3B_AI_reclaimed_or_weak_resurrected.",
        "lean_theorems": [
            "SSCC.ce512_permanent_root_neither_reclaimed_nor_weak_resurrected",
            "SSCC.ce512_ancestor_weakUpgrade_resurrects_descendant",
            "SSCC.theorem_3B_AI_reclaimed_or_weak_resurrected",
        ],
    },
    {
        "ce_id": "CE-5.10-IndirectMinorFeedback",
        "paper_id": "Theorem 5.10",
        "audit_ref": "A3 (Talqor-Audit.md p. 5, kit/traces.py L42-60)",
        "description": "N = 2^20 rooted 2-cycles -> Major leaves Base 2N vs FVS N witnesses -> unproved writes + drops give Base sNew=0 vs FVS sNew=N -> FVS Minor shrinks L from 2N to 2 -> next Major crosses at 2N (2,097,152) vs 4N-2 (4,194,302).",
        "excluding_hypothesis": "Zero direct |S_old| dependence holds for fixed (L, L_base, b_maj); cross-variant alloc_idx equality requires exogenous shared clock or identical trigger-input trajectory.",
        "lean_theorems": [
            "SSCC.ce510_pair_compression_gap",
            "SSCC.ce510_pair_parallel_write_and_minor_divergence",
            "SSCC.ce510_indirect_minor_feedback_divergence",
            "SSCC.theorem_5_10_T_major_AI_no_direct_sOld_dependence",
            "SSCC.theorem_5_10_cross_variant_major_index_equality",
        ],
    },
    {
        "ce_id": "CE-5.7-4NodeABXQ",
        "paper_id": "Theorem 5.7",
        "audit_ref": "A4 (Talqor-Audit.md p. 7, kit/traces.py L32-41)",
        "description": "4-node {A,B,X,Q} with deterministic admissible operator U(D,W0,S_old1) = D if W0!=empty else cyclic(D): wide vs narrow seeds yield identical final live heap {X} but divergent S_old (empty vs {X}).",
        "excluding_hypothesis": "Theorem 5.7 asserts exact per-round white-set formula Gamma = C \\ Reach_{G[C]}(A_0) on identical heap inputs and identical final surviving heap, NOT inter-round W metadata or trailing empty-scan equality.",
        "lean_theorems": [
            "SSCC.ce57_wf",
            "SSCC.ce57_wide_vs_narrow_metadata_divergence",
            "SSCC.sepLiveTargetState_wf",
            "SSCC.ce57_wide_vs_narrow_trailing_empty_scan_divergence",
            "SSCC.theorem_5_7_exact_whiteGamma_formula",
            "SSCC.theorem_5_7_per_round_same_white_and_survivors",
        ],
    },
]

# Extra supplementary counterexamples (A5 2-node immutable self-loop, 4n+8m 3-SAT note, Prop 5.8 CE1/CE2).
EXTRA_ITEMS: List[Dict[str, Any]] = [
    {
        "ce_id": "Warn-2NodeImmSelfLoop",
        "paper_id": "Theorem 4.10 / §7",
        "audit_ref": "A5 (Talqor-Audit.md p. 13)",
        "description": "A->A, B->B, A->B all immutable: W={A} satisfies source-SCC coverage of I, yet if only B is rooted, reclaiming A leaves B->B alive with W'=empty, leaking B upon later root drop without witness re-election.",
        "lean_theorems": ["SSCC.theorem_2node_immutable_self_loop_warning"],
    },
    {
        "ce_id": "Red-4n8m-3SAT-MixedSandwich",
        "paper_id": "Theorem 4.10 / Appendix",
        "audit_ref": "A5 (Talqor-Audit.md p. 6, kit/reduction.py)",
        "description": "General 4n+8m-vertex depth-2 immutable DAG reduction from 3-SAT proving MIXED-SANDWICH-VERIFY is coNP-complete.",
        "lean_theorems": [
            "SSCC.theorem_4_10_sat3_mixedSandwich_reduction",
            "SSCC.sat3Verts_length",
            "SSCC.sat3ImmGraph_isDAG",
            "SSCC.sat3ImmGraph_max_path_len_two",
            "SSCC.sat3_satisfiable_implies_not_mixedSandwich",
            "SSCC.not_mixedSandwich_implies_sat3_satisfiable",
        ],
    },
]


def _collect_source_index(sscc_root: pathlib.Path, modules: Sequence[str]) -> Dict[str, Dict[str, Any]]:
    idx: Dict[str, Dict[str, Any]] = {}
    for mod in modules:
        mp = sscc_root / "SSCC" / f"{mod}.lean"
        text = mp.read_bytes().decode("utf-8")
        pub, priv = vaa.parse_module_theorems(text)
        rel = mp.relative_to(REPO_ROOT).as_posix()
        for d in pub + priv:
            idx[str(d["full_name"])] = {
                "module": f"SSCC.{mod}",
                "path": rel,
                "line": int(d["line"]),
                "kind": str(d["kind"]),
                "is_private": bool(d["is_private"]),
                "is_protected": bool(d["is_protected"]),
            }
    return idx


def _extract_lean_kernel_metadata(
    sscc_root: pathlib.Path,
    modules: Sequence[str],
    target_names: Sequence[str],
) -> Tuple[int, Dict[str, Dict[str, Any]], List[str]]:
    """Query compiled Lean.Environment for exact elaborated types, axioms, and direct SSCC deps."""
    imports = "\n".join(f"import SSCC.{m}" for m in modules)
    name_lits = ", ".join(f"`{nm}" for nm in target_names)
    lean_code = f"""{imports}
import Lean

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let targets : List Name := [{name_lits}]
  let opts := (← getOptions)
    |>.setBool `pp.notation true
    |>.setBool `pp.coercions true
    |>.setBool `pp.unicode.fun true
  withOptions (fun _ => opts) do
    for nm in targets do
      match env.find? nm with
      | none =>
        IO.println s!"MISSING_CONST: {{nm}}"
      | some ci =>
        let tyFmt ← ppExpr ci.type
        let tyStr := tyFmt.pretty 100
        let axs ← Lean.collectAxioms nm
        let axList := (axs.toList.map (·.toString))
        let mut stmtDeps : List String := []
        for d in ci.type.getUsedConstants do
          if d.getRoot == `SSCC && d != nm then
            stmtDeps := stmtDeps.concat d.toString
        let mut proofThmDeps : List String := []
        let mut proofDefDeps : List String := []
        let valOpt : Option Expr := match ci with
          | .thmInfo ti => some ti.value
          | .defnInfo di => some di.value
          | _ => none
        if let some val := valOpt then
          for d in val.getUsedConstants do
            if d.getRoot == `SSCC && d != nm && !d.isInternalDetail then
              match env.find? d with
              | some (.thmInfo _) => proofThmDeps := proofThmDeps.concat d.toString
              | some _ => proofDefDeps := proofDefDeps.concat d.toString
              | none => pure ()
        let kindStr := match ci with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "def"
          | .axiomInfo _ => "axiom"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "ctor"
          | _ => "other"
        IO.println s!"BEGIN_RECORD {{nm}}"
        IO.println s!"KIND:{{kindStr}}"
        IO.println s!"AXIOMS:{{String.intercalate "," axList}}"
        IO.println s!"STMT_DEPS:{{String.intercalate "," stmtDeps}}"
        IO.println s!"PROOF_THM_DEPS:{{String.intercalate "," proofThmDeps}}"
        IO.println s!"PROOF_DEF_DEPS:{{String.intercalate "," proofDefDeps}}"
        IO.println "TYPE_START"
        IO.println tyStr
        IO.println "TYPE_END"
        IO.println "END_RECORD"
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_code.encode("utf-8"),
        cwd=str(sscc_root),
        capture_output=True,
        check=False,
    )
    stdout = proc.stdout.decode("utf-8", errors="replace")
    stderr = proc.stderr.decode("utf-8", errors="replace")

    records: Dict[str, Dict[str, Any]] = {}
    diagnostics: List[str] = []
    cur_name: Optional[str] = None
    cur: Dict[str, Any] = {}
    in_type = False
    type_lines: List[str] = []

    for raw in stdout.splitlines():
        if in_type:
            if raw == "TYPE_END":
                cur["lean_type_exact"] = "\n".join(type_lines).replace("\r", "").strip()
                cur["lean_type_oneline"] = re.sub(r"\s+", " ", cur["lean_type_exact"]).strip()
                in_type = False
                type_lines = []
            else:
                type_lines.append(raw)
            continue

        s = raw.strip()
        if not s:
            continue
        if s.startswith("BEGIN_RECORD "):
            cur_name = s[len("BEGIN_RECORD "):].strip()
            cur = {
                "lean_name": cur_name,
                "axioms": [],
                "stmt_sscc_deps": [],
                "proof_sscc_thm_deps": [],
                "proof_sscc_def_deps": [],
            }
        elif cur_name is not None and s.startswith("KIND:"):
            cur["kernel_kind"] = s[len("KIND:"):].strip()
        elif cur_name is not None and s.startswith("AXIOMS:"):
            payload = s[len("AXIOMS:"):].strip()
            cur["axioms"] = sorted(set(x for x in payload.split(",") if x)) if payload else []
        elif cur_name is not None and s.startswith("STMT_DEPS:"):
            payload = s[len("STMT_DEPS:"):].strip()
            cur["stmt_sscc_deps"] = sorted(set(x for x in payload.split(",") if x)) if payload else []
        elif cur_name is not None and s.startswith("PROOF_THM_DEPS:"):
            payload = s[len("PROOF_THM_DEPS:"):].strip()
            cur["proof_sscc_thm_deps"] = sorted(set(x for x in payload.split(",") if x)) if payload else []
        elif cur_name is not None and s.startswith("PROOF_DEF_DEPS:"):
            payload = s[len("PROOF_DEF_DEPS:"):].strip()
            cur["proof_sscc_def_deps"] = sorted(set(x for x in payload.split(",") if x)) if payload else []
        elif cur_name is not None and s == "TYPE_START":
            in_type = True
            type_lines = []
        elif cur_name is not None and s == "END_RECORD":
            records[cur_name] = cur
            cur_name = None
            cur = {}
        elif s.startswith("MISSING_CONST: "):
            diagnostics.append(s)
        else:
            diagnostics.append(f"stdout: {s}")

    for line in stderr.splitlines():
        s = line.strip()
        if s:
            diagnostics.append(f"stderr: {s}")

    return proc.returncode, records, diagnostics


def _verify_print_axioms_subset(
    sscc_root: pathlib.Path,
    modules: Sequence[str],
    names: Sequence[str],
) -> Tuple[int, Dict[str, List[str]], List[str]]:
    return vaa.run_print_axioms_batch(sscc_root, modules, names)


def _format_axioms_badge(axioms: Sequence[str]) -> str:
    if not axioms:
        return "`[]` (axiom-free)"
    return "`{" + ", ".join(axioms) + "}`"


def render_markdown(payload: Dict[str, Any]) -> str:
    lines: List[str] = []
    meta = payload["meta"]
    audit = payload["axiom_audit_summary"]

    lines.append("# Lean 4 ↔ Paper Theorem Correspondence Table (Phase 7A)")
    lines.append("")
    lines.append(f"- **Generated (UTC)**: `{meta['generated_utc']}`")
    lines.append(f"- **Lean Toolchain**: `{meta['lean_toolchain']}`")
    lines.append(f"- **Axiom Audit Status**: **`{audit['status']}`** (`{audit['modules']}` modules / `{audit['files_checked']}` files / `{audit['total_loc']}` LOC / `{audit['total_theorems_lemmas']}` theorems+lemmas [`{audit['public_theorems_lemmas']}` public, `{audit['private_theorems_lemmas']}` private] / `{audit['env_thm_constants_checked']}` env `thmInfo` + `{audit['env_def_constants_checked']}` env `defnInfo` / `0` custom axioms / `0` `sorry`)")
    lines.append(f"- **Allowed Axioms**: `{{{', '.join(audit['allowed_axioms'])}}}`")
    lines.append(f"- **Mapped Paper Statements**: `{meta['paper_statements_mapped']}` statements covering `{meta['unique_lean_theorems_mapped']}` unique compiled Lean 4 declarations (all `#print axioms` cross-checked against `Lean.collectAxioms`: `{meta['print_axioms_matches']}/{meta['unique_lean_theorems_mapped']}` exact match)")
    lines.append("")

    # 1. Module table
    lines.append("## 1. Compiled Lean 4 Module Summary")
    lines.append("")
    lines.append("| Module | Path | LOC | Public Thms/Lemmas | Private | Total | `#print axioms` Verified | Axioms Used |")
    lines.append("|---|---|---:|---:|---:|---:|---:|---|")
    for m in audit["modules_detail"]:
        axs = ", ".join(m["all_axioms_used"]) if m["all_axioms_used"] else "(none)"
        lines.append(
            f"| `{m['module']}` | `{m['path']}` | {m['loc']} | {m['public_theorems_lemmas']} | "
            f"{m['private_theorems_lemmas']} | {m['total_theorems_lemmas']} | "
            f"{m['print_axioms_verified']}/{m['public_theorems_lemmas']} | `{axs}` |"
        )
    lines.append(
        f"| **Total** | `SSCC.lean` + {audit['modules']} modules | **{audit['total_loc']}** | "
        f"**{audit['public_theorems_lemmas']}** | **{audit['private_theorems_lemmas']}** | "
        f"**{audit['total_theorems_lemmas']}** | **{audit['print_axioms_checked']}/{audit['public_theorems_lemmas']}** | standard only |"
    )
    lines.append("")

    # 2. Core 4 counterexamples summary table
    lines.append("## 2. Four Core Audit Counterexamples & Excluding Hypotheses")
    lines.append("")
    lines.append("| ID | Paper Ref | Audit Ref | Counterexample | Excluding Hypothesis / Fix | Lean Theorem(s) |")
    lines.append("|---|---|---|---|---|---|")
    for ce in payload["core_counterexamples"]:
        thms = ", ".join(f"`{t}`" for t in ce["lean_theorems"]) if ce["lean_theorems"] else "(none attached)"
        lines.append(
            f"| `{ce['ce_id']}` | {ce['paper_id']} | {ce['audit_ref']} | {ce['description']} | "
            f"{ce['excluding_hypothesis']} | {thms} |"
        )
    lines.append("")
    if payload.get("extra_items"):
        lines.append("### Supplementary Formalized Counterexamples / Warnings")
        lines.append("")
        lines.append("| ID | Paper Ref | Audit Ref | Description | Lean Theorem(s) |")
        lines.append("|---|---|---|---|---|")
        for ex in payload["extra_items"]:
            thms = ", ".join(f"`{t}`" for t in ex["lean_theorems"]) if ex["lean_theorems"] else "(none attached)"
            lines.append(
                f"| `{ex['ce_id']}` | {ex['paper_id']} | {ex['audit_ref']} | {ex['description']} | {thms} |"
            )
        lines.append("")

    # 3. Compact overview table
    lines.append("## 3. Paper ↔ Lean 4 Overview Matrix")
    lines.append("")
    lines.append("| Paper ID | Label | Scope | Primary Lean Declaration(s) | File:Line | Axioms | Audit / Status |")
    lines.append("|---|---|---|---|---|---|---|")
    for entry in payload["mappings"]:
        primaries = [t for t in entry["theorems"] if t["role"] == "primary"]
        shown = primaries if primaries else entry["theorems"][:1]
        if not shown:
            lines.append(
                f"| **{entry['paper_id']}** | `{entry['latex_label']}` | `{entry['primary_scope']}` | "
                f"*(pending)* | — | — | {entry['audit_ref']} |"
            )
            continue
        names_md = "<br>".join(f"`{t['lean_name']}`" for t in shown)
        locs_md = "<br>".join(f"`{t['file']}:{t['line']}`" for t in shown)
        axs_union = sorted({a for t in shown for a in t["axioms"]})
        lines.append(
            f"| **{entry['paper_id']}** | `{entry['latex_label']}` | `{entry['primary_scope']}` | "
            f"{names_md} | {locs_md} | {_format_axioms_badge(axs_union)} | {entry['audit_ref']} |"
        )
    lines.append("")

    # 4. Detailed theorem-by-theorem signatures & dependencies
    lines.append("## 4. Detailed Fully-Qualified Names, Kernel Types, Dependencies, and Axioms")
    lines.append("")
    for entry in payload["mappings"]:
        lines.append(f"### {entry['paper_id']} — {entry['paper_title']} (`{entry['latex_label']}`, `{entry['paper_section']}`)")
        lines.append("")
        lines.append(f"- **Primary quantifier scope**: `{entry['primary_scope']}`")
        lines.append(f"- **Summary**: {entry['summary']}")
        lines.append(f"- **Audit disposition**: {entry['audit_ref']}")
        lines.append("")
        for t in entry["theorems"]:
            thm_deps = t["proof_sscc_thm_deps"]
            dep_preview = ", ".join(f"`{d}`" for d in thm_deps[:8])
            if len(thm_deps) > 8:
                dep_preview += f", ... (+{len(thm_deps) - 8} more; see JSON)"
            elif not thm_deps:
                dep_preview = "(none)"
            lines.append(
                f"#### `{t['lean_name']}` ({t['role']}, `{t['scope']}`)"
            )
            lines.append("")
            lines.append(f"- **Location**: `{t['file']}:{t['line']}` (`{t['module']}`, `{t['kernel_kind']}`)")
            lines.append(f"- **Quantifier note**: {t['quantifier_note']}")
            lines.append(f"- **`#print axioms` / `collectAxioms`**: {_format_axioms_badge(t['axioms'])} (exact match: `{t['print_axioms_matches']}`)")
            lines.append(f"- **Direct `SSCC.*` deps**: `{len(t['stmt_sscc_deps'])}` stmt defs/types, `{len(thm_deps)}` proof theorems, `{len(t['proof_sscc_def_deps'])}` proof defs — key proof thms: {dep_preview}")
            lines.append("")
            lines.append("```lean")
            lines.append(f"{t['lean_name']} :")
            lines.append(t["lean_type_exact"])
            lines.append("```")
            lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def run_self_test() -> int:
    seen: set[str] = set()
    for entry in PAPER_MAPPINGS:
        assert entry["paper_id"] and entry["latex_label"]
        for t in entry["theorems"]:
            assert t["lean_name"].startswith("SSCC."), f"Bad name: {t['lean_name']}"
            seen.add(t["lean_name"])
    print(f"EXPORT_MAPPING_SELF_TEST_OK (entries={len(PAPER_MAPPINGS)}, unique_theorems={len(seen)})")
    return 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Export Lean 4 <-> Paper theorem mapping JSON and Markdown.")
    parser.add_argument("--sscc-root", type=pathlib.Path, default=SCRIPT_DIR)
    parser.add_argument(
        "--axiom-json",
        type=pathlib.Path,
        default=REPO_ROOT / "artifact" / "results" / "lean_axioms_audit_latest.json",
    )
    parser.add_argument(
        "--out-dir",
        type=pathlib.Path,
        default=REPO_ROOT / "docs" / "research" / "2026-12-21-phase7a-formal",
    )
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--allow-missing", action="store_true")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()

    sscc_root = args.sscc_root.resolve()
    root_text = (sscc_root / "SSCC.lean").read_bytes().decode("utf-8")
    modules = list(dict.fromkeys(vaa.IMPORT_MOD_RE.findall(root_text)))
    toolchain = (sscc_root / "lean-toolchain").read_text(encoding="utf-8").strip()

    if not args.axiom_json.is_file():
        raise FileNotFoundError(f"Run verify_all_axioms.py first; missing {args.axiom_json}")
    audit_raw = json.loads(args.axiom_json.read_text(encoding="utf-8"))
    if audit_raw.get("status") != "PASS":
        raise RuntimeError(f"Axiom audit status is {audit_raw.get('status')!r}, expected 'PASS'")

    src_index = _collect_source_index(sscc_root, modules)

    target_set: List[str] = []
    seen_targets: set[str] = set()
    for entry in PAPER_MAPPINGS:
        for t in entry["theorems"]:
            nm = str(t["lean_name"])
            if nm not in seen_targets:
                seen_targets.add(nm)
                target_set.append(nm)
    for ce in CORE_COUNTEREXAMPLES + EXTRA_ITEMS:
        for nm in ce["lean_theorems"]:
            if nm not in seen_targets:
                seen_targets.add(nm)
                target_set.append(nm)

    rc_k, kernel_map, diag_k = _extract_lean_kernel_metadata(sscc_root, modules, target_set)
    if rc_k != 0:
        print("KERNEL_EXTRACT_FAIL", diag_k[:25], file=sys.stderr)
        return 1

    rc_pa, pa_map, diag_pa = _verify_print_axioms_subset(sscc_root, modules, target_set)
    if rc_pa != 0:
        print("PRINT_AXIOMS_FAIL", diag_pa[:25], file=sys.stderr)
        return 1

    missing_required: List[str] = []
    bad_axioms: List[str] = []
    pa_mismatches: List[str] = []
    pa_exact_matches = 0
    enriched_mappings: List[Dict[str, Any]] = []

    for nm in target_set:
        if nm not in kernel_map:
            continue
        k_axs = sorted(set(kernel_map[nm]["axioms"]))
        p_axs = sorted(set(pa_map.get(nm, [])))
        if any(a not in ALLOWED_AXIOMS for a in k_axs) or any(a not in ALLOWED_AXIOMS for a in p_axs):
            bad_axioms.append(f"{nm}: collect={k_axs}, print={p_axs}")
        if nm in pa_map and k_axs == p_axs:
            pa_exact_matches += 1
        else:
            pa_mismatches.append(f"{nm}: collect={k_axs}, print={p_axs}")

    audit_pub_axioms = audit_raw.get("public_theorem_axioms")
    if isinstance(audit_pub_axioms, dict):
        for nm in target_set:
            if nm not in kernel_map:
                continue
            k_axs = sorted(set(kernel_map[nm]["axioms"]))
            if nm in audit_pub_axioms:
                a_axs = sorted(set(audit_pub_axioms[nm]))
                if a_axs != k_axs:
                    pa_mismatches.append(f"{nm}: collect={k_axs}, audit_json={a_axs}")

    for entry in PAPER_MAPPINGS:
        out_thms: List[Dict[str, Any]] = []
        for t in entry["theorems"]:
            nm = str(t["lean_name"])
            if nm not in kernel_map:
                if t["required"] and not args.allow_missing:
                    missing_required.append(f"{entry['paper_id']}: {nm}")
                continue
            km = kernel_map[nm]
            si = src_index.get(nm, {"module": "unknown", "path": "unknown", "line": 0, "kind": km["kernel_kind"], "is_private": False})
            k_axs = sorted(set(km["axioms"]))
            p_axs = sorted(set(pa_map.get(nm, [])))
            out_thms.append({
                "lean_name": nm,
                "role": t["role"],
                "scope": t["scope"],
                "quantifier_note": t["quantifier_note"],
                "module": si["module"],
                "file": si["path"],
                "line": si["line"],
                "kernel_kind": km["kernel_kind"],
                "is_private": si["is_private"],
                "lean_type_exact": km["lean_type_exact"],
                "lean_type_oneline": km["lean_type_oneline"],
                "axioms": k_axs,
                "print_axioms": p_axs,
                "print_axioms_matches": (nm in pa_map and k_axs == p_axs),
                "stmt_sscc_deps": km["stmt_sscc_deps"],
                "proof_sscc_thm_deps": km["proof_sscc_thm_deps"],
                "proof_sscc_def_deps": km["proof_sscc_def_deps"],
            })
        enriched_mappings.append({
            "paper_id": entry["paper_id"],
            "latex_label": entry["latex_label"],
            "paper_section": entry["paper_section"],
            "paper_title": entry["paper_title"],
            "primary_scope": entry["primary_scope"],
            "summary": entry["summary"],
            "audit_ref": entry["audit_ref"],
            "theorems": out_thms,
        })

    if missing_required or bad_axioms or pa_mismatches or diag_k or diag_pa:
        print("VALIDATION_ISSUES:", json.dumps({
            "missing_required": missing_required,
            "bad_axioms": bad_axioms,
            "print_axioms_mismatches": pa_mismatches,
            "kernel_diagnostics": diag_k[:20],
            "print_axioms_diagnostics": diag_pa[:20],
        }, indent=2), file=sys.stderr)
        if not args.allow_missing or bad_axioms or pa_mismatches:
            return 1

    totals = audit_raw["totals"]
    payload: Dict[str, Any] = {
        "schema_version": 1,
        "meta": {
            "generated_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "lean_toolchain": toolchain,
            "paper_statements_mapped": len(enriched_mappings),
            "unique_lean_theorems_mapped": len(kernel_map),
            "print_axioms_matches": pa_exact_matches,
            "print_axioms_mismatches": len(pa_mismatches),
            "disallowed_axioms": len(bad_axioms),
        },
        "axiom_audit_summary": {
            "status": audit_raw["status"],
            "generated_utc": audit_raw["generated_utc"],
            "allowed_axioms": audit_raw["allowed_axioms"],
            "modules": totals["modules"],
            "files_checked": totals["files_checked"],
            "total_loc": totals["total_loc"],
            "public_theorems_lemmas": totals["public_theorems_lemmas"],
            "private_theorems_lemmas": totals["private_theorems_lemmas"],
            "total_theorems_lemmas": totals["total_theorems_lemmas"],
            "print_axioms_checked": totals["print_axioms_checked"],
            "env_thm_constants_checked": totals["env_thm_constants_checked"],
            "env_def_constants_checked": totals["env_def_constants_checked"],
            "env_custom_axioms_declared": totals["env_custom_axioms_declared"],
            "modules_detail": audit_raw["modules"],
        },
        "core_counterexamples": CORE_COUNTEREXAMPLES,
        "extra_items": EXTRA_ITEMS,
        "mappings": enriched_mappings,
    }

    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    json_path = out_dir / "lean_paper_theorem_mapping.json"
    md_path = out_dir / "lean_paper_theorem_mapping.md"
    json_path.write_bytes((json.dumps(payload, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    md_path.write_bytes(render_markdown(payload).encode("utf-8"))
    print(
        f"THEOREM_MAPPING_EXPORT=PASS statements={len(enriched_mappings)} "
        f"unique_theorems={len(kernel_map)} print_axioms_match={pa_exact_matches}/{len(kernel_map)} "
        f"disallowed={len(bad_axioms)}"
    )
    print(f"Wrote: {json_path}")
    print(f"Wrote: {md_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
