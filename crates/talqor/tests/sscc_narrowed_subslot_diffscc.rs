//! Closed-world `DiffScc` narrowed subtype slot-binding and R2 compatibility regressions.
//! Verifies `DiffScc` static value type (`T_val`) slot binding when a `Base`-typed
//! value is narrowed via `Extended.Class` (`TyKind::Object`) into a `Sub`-typed field slot:
//! 1. Positive: `Base` narrowed to disjoint cyclic subclass `DisjointSub : Base`
//!    and written into `Holder.disjoint_slot` is elided via `DiffScc` (NOT `LeafVal`),
//!    passes `verify_low_module`, Cranelift JIT, LLVM 18 AOT, and `verify_full_rescan`.
//! 2. Negative: `Base` narrowed to cyclic subclass `CyclicSub : Base` (whose `back`
//!    points to `Holder`) and written into `Holder.cyc_slot` closes `h <-> s`:
//!    - `acyclic_witness` does NOT elide it via `DiffScc`;
//!    - `LowVerifier` R2 rejects forged `DiffScc` proofs claiming either pre-narrowing
//!      `scc(Base)` (acyclic!) or same cyclic `scc(CyclicSub)`;
//!    - Cranelift JIT + LLVM 18 AOT + `runtime_set_sscc_verify_full_rescan(true)` reclaim
//!      all cycles with 0 leaks and `purple_enqueued == 0`.
//! 3. Surface downcast check: direct `(CyclicSub)(base)` is rejected by HIR.

use std::sync::Mutex;

use talqor::hir::HirLowering;
use talqor::mir::low::low_prepare::{
    prepare_low_module, LowModule, LowPrepareOptions, SsccElisionMode,
};
use talqor::mir::low::{
    verify_low_module, AcyclicWitnessReason, LowCallee, LowOp, LowProof, LowProofDefinition,
    LowProofKind,
};
use talqor::mir::opt::{compute_type_sccs, optimize_module, OptLevel, OptimizeOptions};
use talqor::mir::MirBuilder;
use talqor::runtime::{
    runtime_counters_reset, runtime_counters_set_enabled, runtime_counters_snapshot,
    runtime_set_sscc_verify_full_rescan, talqor_gc_collect,
};
use talqor::{CompilationOptions, CycleCollectorMode};

static RUNTIME_LOCK: Mutex<()> = Mutex::new(());

fn lower_and_verify(source: &str, mode: SsccElisionMode) -> LowModule {
    let (tokens, mut diag) = talqor::lexer::Lexer::new(source).tokenize();
    assert!(!diag.has_errors(), "lexer errors: {:?}", diag.diagnostics);
    let mut parser = talqor::parser::Parser::new(source, tokens, &mut diag);
    let ast = parser.parse_program();
    assert!(!diag.has_errors(), "parser errors: {:?}", diag.diagnostics);
    let hir = HirLowering::new_with_module_context(None)
        .lower(&ast)
        .unwrap_or_else(|e| panic!("HIR errors: {:?}", e.diagnostics));
    let mut mir = MirBuilder::lower_module(&hir);
    let mut opt = OptimizeOptions::new(OptLevel::O2);
    opt.enable_inlining = false;
    opt.enable_sscc_elision = mode.is_enabled();
    opt.sscc_elision_mode = mode;
    let report = optimize_module(&mut mir, opt).expect("MIR optimization must succeed");
    let low_mod = prepare_low_module(
        &mir,
        Some(&report.call_abis),
        None,
        LowPrepareOptions {
            sscc_elision_mode: mode,
            collect_all_witness_sites: false,
            attach_bce_proofs: true,
        },
    )
    .expect("prepare_low_module must succeed");
    verify_low_module(&low_mod).expect("verify_low_module must accept module");
    low_mod
}

#[cfg(feature = "llvm")]
fn compile_llvm_obj(source: &str, tag: &str) {
    let dir = std::env::temp_dir().join("talqor_diffscc_diffscc");
    let _ = std::fs::create_dir_all(&dir);
    let obj_path = dir.join(format!("{tag}.o"));
    let mut opts = CompilationOptions::build_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.optimize.enable_inlining = false;
    opts.optimize.enable_sscc_elision = true;
    opts.optimize.sscc_elision_mode = SsccElisionMode::Full;
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;
    talqor::compile_to_object_llvm_with_options(source, None, opts, &obj_path)
        .unwrap_or_else(|err| panic!("LLVM 18 build ({tag}) failed:\n{err}"));
    let meta = std::fs::metadata(&obj_path).expect("LLVM object file must exist");
    assert!(meta.len() > 0);
    let _ = std::fs::remove_file(&obj_path);
}

#[test]
fn positive_base_narrowed_to_disjoint_cyclic_sub_elides_via_diffscc() {
    // DisjointSub has a self-loop (`loop_next: DisjointSub?`) so it is cyclic and
    // cannot be preempted by LeafVal — proving DiffScc specifically fires on the
    // narrowed `T_val = DisjointSub` value written into `Holder.disjoint_slot`.
    let source = r#"
class Base {}

class CyclicSub : Base {
    back: Holder? = none
}

class DisjointSub : Base {
    loop_next: DisjointSub? = none
    tag: int = 0

    fn _init(t: int) {
        self.tag = t
    }
}

class Holder {
    cyc_slot: CyclicSub? = none
    disjoint_slot: DisjointSub? = none
}

fn store_narrowed_disjoint(h: Holder, b: Base) {
    let d: DisjointSub = (DisjointSub)((Extended.Class)(b))
    h.disjoint_slot = d
}

fn run_once(k: int) -> int {
    let h = Holder()
    let d = DisjointSub(k)
    store_narrowed_disjoint(h, d)
    let stored = h.disjoint_slot
    if stored == none {
        giveup "disjoint_slot unexpectedly none"
    }
    return stored.tag
}

fn main() {
    let acc = 0
    for i in 0..20 {
        acc += run_once(i)
    }
    if acc != 190 {
        giveup "unexpected sum"
    }
    gc_collect()
}

main()
"#;
    let low_mod = lower_and_verify(source, SsccElisionMode::Full);
    let sccs = compute_type_sccs(&low_mod.type_layouts);
    let (base_scc, base_cyc) = sccs.scc_of_class("Base");
    let (holder_scc, holder_cyc) = sccs.scc_of_class("Holder");
    let (cyc_scc, cyc_cyc) = sccs.scc_of_class("CyclicSub");
    let (disj_scc, disj_cyc) = sccs.scc_of_class("DisjointSub");

    assert!(!base_cyc, "fieldless Base must remain acyclic under one-way subtype edges");
    assert!(
        holder_cyc && cyc_cyc && holder_scc == cyc_scc,
        "Holder and CyclicSub share a cyclic SCC"
    );
    assert!(
        disj_cyc && disj_scc != holder_scc,
        "DisjointSub must be a distinct cyclic SCC"
    );
    assert_ne!(base_scc, holder_scc, "Base SCC must be distinct from Holder SCC");

    let f_store = low_mod
        .functions
        .iter()
        .find(|f| f.name == "store_narrowed_disjoint")
        .expect("missing store_narrowed_disjoint");

    let has_diffscc = f_store.proofs.iter().any(|p| {
        matches!(
            p.kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc,
                    value_scc,
                    receiver_cyclic: true,
                    value_cyclic: true,
                },
                ..
            } if receiver_scc == holder_scc && value_scc == disj_scc
        )
    });
    assert!(
        has_diffscc,
        "store_narrowed_disjoint must emit DiffScc(Holder, DisjointSub), got proofs: {:?}",
        f_store.proofs
    );
    assert!(
        f_store.site_id_by_inst.is_empty(),
        "store_narrowed_disjoint must elide its SSCC write barrier"
    );

    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "pos_narrowed_disjoint_diffscc");

    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.optimize.enable_inlining = false;
    opts.optimize.enable_sscc_elision = true;
    opts.optimize.sscc_elision_mode = SsccElisionMode::Full;
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;

    runtime_set_sscc_verify_full_rescan(true);
    runtime_counters_reset();
    runtime_counters_set_enabled(true);
    talqor::run_source_with_options(source, opts)
        .expect("positive narrowed DisjointSub SSCC run must succeed");
    let _ = talqor_gc_collect();
    runtime_counters_set_enabled(false);
    runtime_set_sscc_verify_full_rescan(false);
    let _snap = runtime_counters_snapshot();

    #[cfg(feature = "runtime-counters")]
    {
        assert_eq!(_snap.purple_enqueued, 0, "SSCC purple_enqueued must be 0");
        assert_eq!(
            _snap.arc_deallocations, _snap.allocation_count,
            "positive narrowed DisjointSub leaked: alloc={} dealloc={}",
            _snap.allocation_count, _snap.arc_deallocations
        );
    }
}

#[test]
fn negative_base_narrowed_to_cyclic_sub_blocks_diffscc_and_forged_base_proof() {
    let source = r#"
class Base {}

class CyclicSub : Base {
    back: Holder? = none
    id: int = 0

    fn _init(id: int) {
        self.id = id
    }
}

class Holder {
    cyc_slot: CyclicSub? = none
}

fn close_cycle_via_narrowing(h: Holder, b: Base) {
    let s: CyclicSub = (CyclicSub)((Extended.Class)(b))
    h.cyc_slot = s
}

fn run_once(k: int) {
    let h = Holder()
    let s = CyclicSub(k)
    s.back = h
    close_cycle_via_narrowing(h, s)
}

fn main() {
    for i in 0..25 {
        run_once(i)
    }
    gc_collect()
}

main()
"#;
    let low_mod = lower_and_verify(source, SsccElisionMode::Full);
    let sccs = compute_type_sccs(&low_mod.type_layouts);
    let (base_scc, base_cyc) = sccs.scc_of_class("Base");
    let (holder_scc, holder_cyc) = sccs.scc_of_class("Holder");
    let (cyc_scc, cyc_cyc) = sccs.scc_of_class("CyclicSub");
    assert!(!base_cyc && holder_cyc && cyc_cyc && holder_scc == cyc_scc && base_scc != holder_scc);

    let f_close = low_mod
        .functions
        .iter()
        .find(|f| f.name == "close_cycle_via_narrowing")
        .expect("missing close_cycle_via_narrowing");
    assert!(
        f_close.proofs.is_empty(),
        "close_cycle_via_narrowing must NOT elide the cycle-closing store: {:?}",
        f_close.proofs
    );

    // Locate the `talqor_intrinsic_obj_store_ptr` site and attempt to forge two DiffScc proofs:
    // (a) pre-narrowing `val_scc = scc(Base)` (acyclic!);
    // (b) true cyclic `val_scc = scc(CyclicSub)` (same SCC as Holder).
    let (blk_id, inst_idx, recv_op, val_op, eff_in) = f_close
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .enumerate()
                .map(move |(i, inst)| (b.id, i, inst))
        })
        .find_map(|(b_id, i, inst)| match (&inst.op, inst.effect_flow) {
            (
                LowOp::Call {
                    callee: LowCallee::Runtime(name),
                    args,
                    ..
                },
                Some(flow),
            ) if name == "talqor_intrinsic_obj_store_ptr" && args.len() > 3 => {
                Some((b_id, i, args[0].clone(), args[3].clone(), flow.input))
            }
            _ => None,
        })
        .expect("missing talqor_intrinsic_obj_store_ptr in close_cycle_via_narrowing");

    let mut forged_base = f_close.clone();
    let err_base = forged_base
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: recv_op.clone(),
                value: val_op.clone(),
                effect_token: eff_in,
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc: holder_scc,
                    value_scc: base_scc,
                    receiver_cyclic: true,
                    value_cyclic: false,
                },
            },
            definition: LowProofDefinition {
                block: blk_id,
                instruction: inst_idx,
            },
        }])
        .expect_err("forged DiffScc using pre-narrowing Base SCC MUST be rejected by LowVerifier R2");
    assert!(
        err_base.contains("Tarjan SCC"),
        "unexpected error for forged pre-narrowing Base SCC: {err_base}"
    );

    let mut forged_same = f_close.clone();
    let err_same = forged_same
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: recv_op,
                value: val_op,
                effect_token: eff_in,
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc: holder_scc,
                    value_scc: cyc_scc,
                    receiver_cyclic: true,
                    value_cyclic: true,
                },
            },
            definition: LowProofDefinition {
                block: blk_id,
                instruction: inst_idx,
            },
        }])
        .expect_err("forged DiffScc connecting same cyclic SCC MUST be rejected by LowVerifier R2");
    assert!(
        err_same.contains("same SCC"),
        "unexpected error for forged same-SCC proof: {err_same}"
    );

    #[cfg(feature = "llvm")]
    compile_llvm_obj(source, "neg_narrowed_cyclic_diffscc");

    let _guard = RUNTIME_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let mut opts = CompilationOptions::run_defaults();
    opts.optimize = OptimizeOptions::new(OptLevel::O2);
    opts.optimize.enable_inlining = false;
    opts.optimize.enable_sscc_elision = true;
    opts.optimize.sscc_elision_mode = SsccElisionMode::Full;
    opts.runtime.cycle_collector = CycleCollectorMode::Sscc;

    runtime_set_sscc_verify_full_rescan(true);
    runtime_counters_reset();
    runtime_counters_set_enabled(true);
    talqor::run_source_with_options(source, opts)
        .expect("negative narrowed CyclicSub SSCC run must succeed");
    let _ = talqor_gc_collect();
    runtime_counters_set_enabled(false);
    runtime_set_sscc_verify_full_rescan(false);
    let _snap = runtime_counters_snapshot();

    #[cfg(feature = "runtime-counters")]
    {
        assert_eq!(_snap.purple_enqueued, 0, "SSCC purple_enqueued must be 0");
        assert!(
            _snap.gc_cycles_reclaimed >= 25,
            "expected >= 25 reclaimed Holder<->CyclicSub cycles: {_snap:?}"
        );
        assert_eq!(
            _snap.arc_deallocations, _snap.allocation_count,
            "narrowed CyclicSub cycle leaked: alloc={} dealloc={}",
            _snap.allocation_count, _snap.arc_deallocations
        );
    }
}

#[test]
fn direct_class_downcast_rejected_by_hir() {
    let source = r#"
class Base {}
class Sub : Base {}
fn bad(b: Base) -> Sub {
    return (Sub)(b)
}
"#;
    let (tokens, mut diag) = talqor::lexer::Lexer::new(source).tokenize();
    assert!(!diag.has_errors());
    let mut parser = talqor::parser::Parser::new(source, tokens, &mut diag);
    let ast = parser.parse_program();
    assert!(!diag.has_errors());
    let err = HirLowering::new_with_module_context(None)
        .lower(&ast)
        .expect_err("direct (Sub)(b) downcast must be rejected by HIR");
    let combined = err
        .diagnostics
        .iter()
        .map(|d| d.message.as_str())
        .collect::<Vec<_>>()
        .join(" | ");
    assert!(
        combined.to_lowercase().contains("cannot cast"),
        "unexpected diagnostic: {combined}"
    );
}
