//! Production `LowVerifier -> CoreIR -> Lean` replay integration tests:
//! - Single-function replay parity (`SSCC/ProductionReplay.lean`, non-destructive)
//! - 5-class (6-case) adversarial negative counterexamples
//! - 23-program / 1,195-static-site batch census & `SSCC/ProductionReplayBatch.lean` parity

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

use talqor::hir::HirLowering;
use talqor::mir::lean_export::{
    build_five_class_negative_counterexamples, emit_production_replay_batch_lean,
    export_batch_low_module, export_production_coreir_lean_for_function,
    extract_generic_builder_preamble, BatchProgramExport, BatchSiteSpec,
};
use talqor::mir::low::low_prepare::{prepare_low_module, LowPrepareOptions, SsccElisionMode};
use talqor::mir::low::{AcyclicWitnessReason, LowProofKind};
use talqor::mir::opt::{optimize_module, OptLevel, OptimizeOptions};
use talqor::mir::{MirBuilder, MirModule};
use talqor::mir::low::ModuleCallAbiMap;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

struct Table15Workload {
    tcb_name: &'static str,
    workload_id: &'static str,
    rel_path: &'static str,
}

const TABLE15_WORKLOADS: &[Table15Workload] = &[
    Table15Workload { tcb_name: "mandelbrot",     workload_id: "mandelbrot",           rel_path: "bench/awfy/talqor/mandelbrot.tq" },
    Table15Workload { tcb_name: "nbody",          workload_id: "nbody",                rel_path: "bench/awfy/talqor/nbody.tq" },
    Table15Workload { tcb_name: "sieve",          workload_id: "sieve",                rel_path: "bench/awfy/talqor/sieve.tq" },
    Table15Workload { tcb_name: "permute",        workload_id: "permute",              rel_path: "bench/awfy/talqor/permute.tq" },
    Table15Workload { tcb_name: "queens",         workload_id: "queens",               rel_path: "bench/awfy/talqor/queens.tq" },
    Table15Workload { tcb_name: "towers",         workload_id: "towers",               rel_path: "bench/awfy/talqor/towers.tq" },
    Table15Workload { tcb_name: "bounce",         workload_id: "bounce",               rel_path: "bench/awfy/talqor/bounce.tq" },
    Table15Workload { tcb_name: "list",           workload_id: "list",                 rel_path: "bench/awfy/talqor/list.tq" },
    Table15Workload { tcb_name: "storage",        workload_id: "storage",              rel_path: "bench/awfy/talqor/storage.tq" },
    Table15Workload { tcb_name: "json",           workload_id: "json",                 rel_path: "bench/awfy/talqor/json.tq" },
    Table15Workload { tcb_name: "havlak",         workload_id: "havlak",               rel_path: "bench/awfy/talqor/havlak.tq" },
    Table15Workload { tcb_name: "cd",             workload_id: "cd",                   rel_path: "bench/awfy/talqor/cd.tq" },
    Table15Workload { tcb_name: "richards",       workload_id: "richards",             rel_path: "bench/awfy/talqor/richards.tq" },
    Table15Workload { tcb_name: "deltablue",      workload_id: "deltablue",            rel_path: "bench/awfy/talqor/deltablue.tq" },
    Table15Workload { tcb_name: "acyclic_btree",  workload_id: "acyclic_btree",        rel_path: "bench/scale/talqor/acyclic_btree.tq" },
    Table15Workload { tcb_name: "acyclic_llist",  workload_id: "acyclic_llist",        rel_path: "bench/scale/talqor/acyclic_llist.tq" },
    Table15Workload { tcb_name: "acyclic_rbtree", workload_id: "acyclic_rbtree",       rel_path: "bench/scale/talqor/acyclic_rbtree.tq" },
    Table15Workload { tcb_name: "mixed_graph",    workload_id: "cyclic_mixed_graph",   rel_path: "bench/scale/talqor/cyclic_mixed_graph.tq" },
    Table15Workload { tcb_name: "fig8_split",     workload_id: "cyclic_figure8_split", rel_path: "bench/scale/talqor/cyclic_figure8_split.tq" },
    Table15Workload { tcb_name: "store_heavy",    workload_id: "adversarial_store_heavy", rel_path: "bench/scale/talqor/adversarial_store_heavy.tq" },
    Table15Workload { tcb_name: "ir_opt_10k",     workload_id: "ir_opt_engine",        rel_path: "bench/real_app/ir_opt_engine.tq" },
    Table15Workload { tcb_name: "jolden_health",  workload_id: "jolden_health",        rel_path: "bench/real_app_external/jolden_health.tq" },
    Table15Workload { tcb_name: "quad_edge",      workload_id: "quad_edge_delaunay",   rel_path: "bench/real_app_external/quad_edge_delaunay.tq" },
];

fn compile_tq_o2(root: &PathBuf, rel_path: &str) -> (MirModule, ModuleCallAbiMap) {
    let tq_path = root.join(rel_path);
    let source = fs::read_to_string(&tq_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", tq_path.display()));
    let (tokens, mut diag) = talqor::lexer::Lexer::new(&source).tokenize();
    assert!(!diag.has_errors(), "lexer errors in {rel_path}");
    let mut parser = talqor::parser::Parser::new(&source, tokens, &mut diag);
    let ast = parser.parse_program();
    assert!(!diag.has_errors(), "parser errors in {rel_path}");
    let hir = HirLowering::new_with_module_context(tq_path.parent())
        .lower(&ast)
        .unwrap_or_else(|d| panic!("HIR errors in {rel_path}: {:?}", d.diagnostics));
    let mut mir = MirBuilder::lower_module(&hir);
    let report = optimize_module(&mut mir, OptimizeOptions::new(OptLevel::O2))
        .unwrap_or_else(|e| panic!("MIR opt failed on {rel_path}: {e}"));
    (mir, report.call_abis)
}

fn compute_site_map_id(low_mod: &talqor::mir::low::LowModule) -> String {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    for site in &low_mod.witness_sites {
        let line = format!(
            "{}|{}|{}|{}|{}|{}|{}\n",
            site.site_id,
            site.function,
            site.block_id,
            site.inst_idx,
            site.owner_type.as_deref().unwrap_or(""),
            site.field_or_op,
            u8::from(site.is_inline_struct),
        );
        hasher.update(line.as_bytes());
    }
    let digest = hasher.finalize();
    let full_hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    full_hex[..16].to_string()
}

#[test]
fn export_production_coreir_lean_replay() {
    let root = repo_root();
    let (mir, call_abis) = compile_tq_o2(&root, "bench/scale/talqor/acyclic_btree.tq");

    let lean_src =
        export_production_coreir_lean_for_function(&mir, Some(&call_abis), Some("build_tree"))
            .expect("export_production_coreir_lean_for_function failed");

    assert!(lean_src.contains("theorem production_accepted_check"));
    assert!(lean_src.contains("theorem production_rejected_check"));
    assert!(lean_src.contains("theorem production_accepted_sound_trace"));
    assert!(lean_src.contains("theorem production_accepted_elide_sites_valid"));
    assert!(lean_src.contains("theorem production_accepted_majorGC_base_sscc"));
    assert!(!lean_src.contains('\r'), "exported Lean must use LF only");

    let lean_path = root.join("formal/sscc/SSCC/ProductionReplay.lean");
    let committed = fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_path.display()));
    assert_eq!(
        lean_src,
        committed.replace("\r\n", "\n"),
        "exported Lean replay drifted from committed ProductionReplay.lean"
    );
}

#[test]
fn five_class_negative_counterexamples() {
    let root = repo_root();
    let (mir, call_abis) = compile_tq_o2(&root, "bench/scale/talqor/acyclic_btree.tq");
    let negatives = build_five_class_negative_counterexamples(&mir, Some(&call_abis))
        .expect("build_five_class_negative_counterexamples failed");

    assert_eq!(negatives.len(), 6, "expected 6 negative cases covering all 5 classes");
    let classes: BTreeSet<u32> = negatives.iter().map(|n| n.class_id).collect();
    assert_eq!(classes, BTreeSet::from([1, 2, 3, 4, 5]));
    for n in &negatives {
        println!(
            "NEG class={} case={:36} blocks={} insts={} regs={} | rust={} | mirror={}",
            n.class_id,
            n.case_id,
            n.core_blocks,
            n.core_insts,
            n.core_regs,
            n.rust_reject_diag,
            n.mirror_reject_diag
        );
    }
}

#[test]
fn batch_census_and_replay_parity() {
    let root = repo_root();
    let update_batch_lean = std::env::var("TALQOR_UPDATE_LEAN_REPLAY")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);

    let mut live_total_sites = 0usize;
    let mut live_elided_sites = 0usize;
    let mut live_own_sites = 0usize;

    let mut exp_fns = 0usize;
    let mut tot_fns = 0usize;
    let mut exp_own_fns = 0usize;
    let mut tot_own_fns = 0usize;

    let mut exp_sites_all = 0usize;
    let mut exp_sites_elided = 0usize;
    let mut exp_sites_own = 0usize;
    let mut export_errors = 0usize;
    let mut verdict_mismatches = 0usize;

    let mut fail_reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut opcode_fn_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut opcode_occurrence_counts: BTreeMap<String, usize> = BTreeMap::new();

    let mut program_exports: Vec<BatchProgramExport> = Vec::new();
    let mut btree_pair: Option<(MirModule, ModuleCallAbiMap)> = None;
    let mut seen_keys: BTreeSet<(String, String, u32, usize, String)> = BTreeSet::new();

    for wl in TABLE15_WORKLOADS {
        let (mir, call_abis) = compile_tq_o2(&root, wl.rel_path);
        let low_mod = prepare_low_module(
            &mir,
            Some(&call_abis),
            None,
            LowPrepareOptions {
                sscc_elision_mode: SsccElisionMode::Full,
                collect_all_witness_sites: true,
                attach_bce_proofs: false,
            },
        )
        .unwrap_or_else(|e| panic!("prepare_low_module failed on {}: {e}", wl.rel_path));

        if wl.tcb_name == "acyclic_btree" {
            btree_pair = Some((mir, call_abis));
        }

        let live_site_map_id = compute_site_map_id(&low_mod);

        let mut sites_by_fn: BTreeMap<String, Vec<BatchSiteSpec>> = BTreeMap::new();
        for site in &low_mod.witness_sites {
            let low_fn = low_mod
                .functions
                .iter()
                .find(|f| f.name == site.function)
                .expect("site function in low_mod");
            let arm_d = match low_fn.witness_by_site.get(&(site.block_id, site.inst_idx)) {
                Some(&pid) => match &low_fn.proofs[pid as usize].kind {
                    LowProofKind::AcyclicStoreWitness { reason, .. } => match reason {
                        AcyclicWitnessReason::LeafVal => "leaf",
                        AcyclicWitnessReason::DiffScc { .. } => "diffscc",
                        AcyclicWitnessReason::FreshDisjoint { .. } => "fresh",
                        AcyclicWitnessReason::UniqueOwnedDisjoint { .. } => "unique",
                    },
                    _ => "emitted",
                },
                None => "emitted",
            };
            let is_own = matches!(arm_d, "fresh" | "unique");
            live_total_sites += 1;
            if arm_d != "emitted" {
                live_elided_sites += 1;
            }
            if is_own {
                live_own_sites += 1;
            }
            let key = (
                wl.tcb_name.to_string(),
                site.function.clone(),
                site.block_id,
                site.inst_idx,
                live_site_map_id.clone(),
            );
            assert!(seen_keys.insert(key), "duplicate manifest key in {}", wl.tcb_name);

            sites_by_fn
                .entry(site.function.clone())
                .or_default()
                .push(BatchSiteSpec {
                    site_id: site.site_id,
                    block_id: site.block_id,
                    inst_idx: site.inst_idx,
                    field_or_op: site.field_or_op.clone(),
                    arm_d_rule: arm_d.to_string(),
                    is_ownership_elided: is_own,
                });
        }

        let prog = export_batch_low_module(
            wl.tcb_name,
            wl.workload_id,
            wl.rel_path,
            &live_site_map_id,
            &low_mod,
            &sites_by_fn,
        )
        .unwrap_or_else(|e| panic!("export_batch_low_module failed on {}: {e}", wl.tcb_name));

        let mut p_exp_fns = 0usize;
        let mut p_exp_own = 0usize;
        let mut p_tot_own = 0usize;
        for f in &prog.functions {
            tot_fns += 1;
            if f.ownership_sites > 0 {
                tot_own_fns += 1;
                p_tot_own += f.ownership_sites;
            }
            if f.exportable {
                assert!(f.rust_verifier_ok, "exportable function must pass Rust LowVerifier");
                if f.mirror_check_ok != Some(true) {
                    verdict_mismatches += 1;
                }
                exp_fns += 1;
                p_exp_fns += 1;
                exp_sites_all += f.total_sites;
                exp_sites_elided += f.elided_sites;
                exp_sites_own += f.ownership_sites;
                if f.ownership_sites > 0 {
                    exp_own_fns += 1;
                    p_exp_own += f.ownership_sites;
                }
            } else {
                let cat = f.failure_category.as_deref().unwrap_or("unknown");
                if cat == "export_error" {
                    export_errors += 1;
                }
                for (op_k, &cnt) in &f.unsupported_op_counts {
                    *opcode_fn_counts.entry(op_k.clone()).or_insert(0) += 1;
                    *opcode_occurrence_counts.entry(op_k.clone()).or_insert(0) += cnt;
                }
                let det = f.failure_detail.as_deref().unwrap_or("");
                let key = format!("{cat}: {}", det.chars().take(100).collect::<String>());
                *fail_reasons.entry(key).or_insert(0) += 1;
                let tag = if f.ownership_sites > 0 { "OWN_FAIL" } else { "FN_FAIL " };
                println!(
                    "  {tag} {:16}::{:36} (sites={:2}/elided={:2}/own={:2}) [{}] {}",
                    wl.tcb_name, f.function, f.total_sites, f.elided_sites, f.ownership_sites, cat, det
                );
            }
        }
        println!(
            "PROGRAM {:16} map={} verts={} edges={} fns={}/{} own_sites={}/{}",
            wl.tcb_name,
            live_site_map_id,
            prog.num_type_vertices,
            prog.num_type_edges,
            p_exp_fns,
            prog.functions.len(),
            p_exp_own,
            p_tot_own
        );
        program_exports.push(prog);
    }

    assert_eq!(live_total_sites, 1195);
    assert_eq!(live_elided_sites, 788);
    assert_eq!(live_own_sites, 98);
    assert_eq!(tot_fns, 171);
    assert_eq!(tot_own_fns, 45);
    assert_eq!(verdict_mismatches, 0, "verdict_mismatch must be 0");

    let (btree_mir, btree_abis) = btree_pair.expect("acyclic_btree compiled");
    let negatives = build_five_class_negative_counterexamples(&btree_mir, Some(&btree_abis))
        .expect("build_five_class_negative_counterexamples failed");
    assert_eq!(negatives.len(), 6);

    let batch_lean_path = root.join("formal/sscc/SSCC/ProductionReplayBatch.lean");
    let existing_lean = fs::read_to_string(&batch_lean_path)
        .unwrap_or_else(|e| panic!("read {}: {e}", batch_lean_path.display()));
    let preamble = extract_generic_builder_preamble(&existing_lean)
        .expect("extract GenericClosedWorldBuilder preamble");
    let generated_lean = emit_production_replay_batch_lean(&preamble, &program_exports, &negatives)
        .expect("emit_production_replay_batch_lean failed");
    assert!(!generated_lean.contains('\r'), "generated Lean must use LF only");

    println!("\n=== CENSUS SUMMARY ===");
    println!("Live denominator: total={live_total_sites} elided={live_elided_sites} own={live_own_sites}");
    println!(
        "Exportable functions: {exp_fns}/{tot_fns} ({:.2}%), own-hosting fns: {exp_own_fns}/{tot_own_fns} ({:.2}%)",
        100.0 * exp_fns as f64 / tot_fns as f64,
        100.0 * exp_own_fns as f64 / tot_own_fns as f64
    );
    println!(
        "Exportable sites: all={exp_sites_all}/{live_total_sites} ({:.2}%), elided={exp_sites_elided}/{live_elided_sites} ({:.2}%), own={exp_sites_own}/{live_own_sites} ({:.2}%)",
        100.0 * exp_sites_all as f64 / live_total_sites as f64,
        100.0 * exp_sites_elided as f64 / live_elided_sites as f64,
        100.0 * exp_sites_own as f64 / live_own_sites as f64
    );
    println!("export_errors={export_errors} verdict_mismatches={verdict_mismatches} lean_bytes={}", generated_lean.len());
    println!("\nUnsupported opcode breakdown (functions / occurrences):");
    for (op, fcnt) in &opcode_fn_counts {
        let ocnt = opcode_occurrence_counts.get(op).copied().unwrap_or(0);
        println!("  {fcnt:3} fns / {ocnt:4} ops : {op}");
    }
    if export_errors > 0 {
        println!("\nRemaining export_error details:");
        for (k, v) in &fail_reasons {
            if k.starts_with("export_error") {
                println!("  [{v:3}] {k}");
            }
        }
    }

    if update_batch_lean {
        fs::write(&batch_lean_path, generated_lean.as_bytes())
            .unwrap_or_else(|e| panic!("write {}: {e}", batch_lean_path.display()));
        println!("WROTE: {}", batch_lean_path.display());
    } else {
        assert_eq!(
            generated_lean,
            existing_lean.replace("\r\n", "\n"),
            "SSCC/ProductionReplayBatch.lean out of sync; re-run with TALQOR_UPDATE_LEAN_REPLAY=1"
        );
    }
}
