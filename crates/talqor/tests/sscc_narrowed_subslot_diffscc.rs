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

use talqor::hir::{HirLowering, TyKind};
use talqor::mir::low::low_prepare::{
    prepare_low_module, LowModule, LowPrepareOptions, SsccElisionMode,
};
use talqor::mir::low::{
    verify_low_module, AcyclicWitnessReason, ArgumentAccess, LowCallee, LowOp, LowOperand,
    LowOperandKind, LowProof, LowProofDefinition, LowProofKind, LowType, ParamOwnership,
};
use talqor::mir::opt::{compute_type_sccs, optimize_module, OptLevel, OptimizeOptions};
use talqor::mir::MirBuilder;
use talqor::runtime::{
    runtime_counters_reset, runtime_counters_set_enabled, runtime_counters_snapshot,
    runtime_set_sscc_verify_full_rescan, talqor_gc_collect, ARC_STORE_FLAG_RETAIN_NEW, TAG_OBJECT,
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

#[test]
fn r2_slot_compat_tampered_lowmir_obj_store_unnarrowed_base_into_cyclic_sub_slot_rejected_by_r2() {
    // Phase Fix-A-6 (LowVerifier R2): Directly tamper with LowMIR so
    // `talqor_intrinsic_obj_store_ptr` writes an unnarrowed `Base`-typed SSA operand
    // (`source_value_types[val] == Class("Base")`, acyclic SCC!) into `Holder.cyc_slot`
    // (declared `CyclicSub?`) and attaches `DiffScc(Holder, Base)`.
    // Before LowVerifier R2, `operand_scc` AND `receiver_subtypes_safe_for_diff_scc` BOTH passed!
    // Production LowVerifier R2 MUST reject it via `T_val <: T_slot` slot compatibility.
    let source = r#"
class Base {}

class CyclicSub : Base {
    back: Holder? = none
}

class Holder {
    cyc_slot: CyclicSub? = none
}

fn close_cycle(h: Holder, b: Base) {
    let s: CyclicSub = (CyclicSub)((Extended.Class)(b))
    h.cyc_slot = s
}
"#;
    let low_mod = lower_and_verify(source, SsccElisionMode::Full);
    let sccs = compute_type_sccs(&low_mod.type_layouts);
    let (holder_scc, holder_cyc) = sccs.scc_of_class("Holder");
    let (base_scc, base_cyc) = sccs.scc_of_class("Base");
    let (cyc_scc, cyc_cyc) = sccs.scc_of_class("CyclicSub");
    assert!(
        holder_cyc && cyc_cyc && holder_scc == cyc_scc && !base_cyc && base_scc != holder_scc,
        "unexpected SCC topology: Holder=({holder_scc},{holder_cyc}) CyclicSub=({cyc_scc},{cyc_cyc}) Base=({base_scc},{base_cyc})"
    );

    let f_orig = low_mod
        .functions
        .iter()
        .find(|f| f.name == "close_cycle")
        .expect("missing close_cycle");
    let mut tampered = f_orig.clone();
    tampered.proofs.clear();
    tampered.witness_by_site.clear();

    // Locate the `Base`-typed parameter SSA operand (`v1`).
    let base_val_id = tampered
        .values
        .iter()
        .find(|v| {
            matches!(v.definition, talqor::mir::low::LowValueDefinition::Parameter { index: 1 })
        })
        .expect("missing parameter 1 (b: Base)")
        .id;
    assert_eq!(
        tampered.source_value_types[base_val_id as usize],
        TyKind::Class("Base".into()),
        "parameter 1 must carry unnarrowed Class(\"Base\") source type"
    );
    let base_op = LowOperand {
        ty: tampered.values[base_val_id as usize].ty,
        kind: LowOperandKind::Value(base_val_id),
    };

    // Rewrite `talqor_intrinsic_obj_store_ptr` to store the unnarrowed `Base` operand
    // directly into `Holder.cyc_slot` (with retain_new=1 so R8 linearity stays valid).
    let (blk_id, inst_idx, recv_op, eff_in) = tampered
        .blocks
        .iter_mut()
        .find_map(|b| {
            let b_id = b.id;
            b.instructions
                .iter_mut()
                .enumerate()
                .find_map(|(i, inst)| match (&mut inst.op, inst.effect_flow) {
                    (
                        LowOp::Call {
                            callee: LowCallee::Runtime(name),
                            args,
                            ..
                        },
                        Some(flow),
                    ) if name == "talqor_intrinsic_obj_store_ptr" && args.len() > 4 => {
                        args[3] = base_op.clone();
                        args[4] = LowOperand {
                            ty: LowType::I64,
                            kind: LowOperandKind::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
                        };
                        Some((b_id, i, args[0].clone(), flow.input))
                    }
                    _ => None,
                })
        })
        .expect("missing talqor_intrinsic_obj_store_ptr in close_cycle");

    // Baseline without forged proof must pass LowVerifier (proving only R2 rejects it).
    tampered
        .verify()
        .expect("tampered LowFunction without DiffScc proof must pass R1/R8 verification");

    let err = tampered
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: recv_op,
                value: base_op,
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
        .expect_err("R2 MUST reject DiffScc storing unnarrowed Base into Holder.cyc_slot (CyclicSub?)");
    assert!(
        err.contains("DiffScc slot type incompatibility (T_val <: T_slot)")
            && err.contains("Holder.cyc_slot"),
        "unexpected R2 diagnostic: {err}"
    );
}

#[test]
fn r2_slot_compat_tampered_lowmir_typed_list_store_and_push_unnarrowed_base_rejected_by_r2() {
    let source = r#"
class Base {}

class CyclicSub : Base {
    ring: list[CyclicSub?] = []
}

fn push_and_store(xs: list[CyclicSub?], b: Base) {
    let s: CyclicSub = (CyclicSub)((Extended.Class)(b))
    append(xs, s)
    xs[0] = s
}
"#;
    let low_mod = lower_and_verify(source, SsccElisionMode::Full);
    let sccs = compute_type_sccs(&low_mod.type_layouts);
    let list_ty = TyKind::list_of(TyKind::nullable(TyKind::Class("CyclicSub".into())));
    let (list_scc, list_cyc) = sccs.scc_of_type(&list_ty);
    let (base_scc, base_cyc) = sccs.scc_of_class("Base");
    let (cyc_scc, cyc_cyc) = sccs.scc_of_class("CyclicSub");
    assert!(
        list_cyc && cyc_cyc && list_scc == cyc_scc && !base_cyc && base_scc != list_scc,
        "unexpected list SCC topology: list=({list_scc},{list_cyc}) cyc=({cyc_scc},{cyc_cyc}) base=({base_scc},{base_cyc})"
    );

    let f_orig = low_mod
        .functions
        .iter()
        .find(|f| f.name == "push_and_store")
        .expect("missing push_and_store");
    let base_val_id = f_orig
        .values
        .iter()
        .find(|v| {
            matches!(v.definition, talqor::mir::low::LowValueDefinition::Parameter { index: 1 })
        })
        .expect("missing parameter 1 (b: Base)")
        .id;
    assert_eq!(
        f_orig.source_value_types[base_val_id as usize],
        TyKind::Class("Base".into())
    );
    let base_op = LowOperand {
        ty: f_orig.values[base_val_id as usize].ty,
        kind: LowOperandKind::Value(base_val_id),
    };

    // (1) Tamper `talqor_typed_list_push_ptr` to push unnarrowed `Base` into `list[CyclicSub?]`.
    let mut tampered_push = f_orig.clone();
    tampered_push.proofs.clear();
    tampered_push.witness_by_site.clear();
    let (p_blk, p_idx, p_recv, p_eff) = tampered_push
        .blocks
        .iter_mut()
        .find_map(|b| {
            let b_id = b.id;
            b.instructions
                .iter_mut()
                .enumerate()
                .find_map(|(i, inst)| match (&mut inst.op, inst.effect_flow) {
                    (
                        LowOp::Call {
                            callee: LowCallee::Runtime(name),
                            args,
                            ..
                        },
                        Some(flow),
                    ) if name == "talqor_typed_list_push_ptr" && args.len() > 3 => {
                        args[2] = base_op.clone();
                        args[3] = LowOperand {
                            ty: LowType::I64,
                            kind: LowOperandKind::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
                        };
                        Some((b_id, i, args[0].clone(), flow.input))
                    }
                    _ => None,
                })
        })
        .expect("missing talqor_typed_list_push_ptr in push_and_store");
    tampered_push
        .verify()
        .expect("tampered push baseline without proof must pass");
    let err_push = tampered_push
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: p_recv,
                value: base_op.clone(),
                effect_token: p_eff,
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc: list_scc,
                    value_scc: base_scc,
                    receiver_cyclic: true,
                    value_cyclic: false,
                },
            },
            definition: LowProofDefinition {
                block: p_blk,
                instruction: p_idx,
            },
        }])
        .expect_err("R2 MUST reject DiffScc pushing unnarrowed Base into list[CyclicSub?]");
    assert!(
        err_push.contains("DiffScc slot type incompatibility (T_val <: T_slot)")
            && err_push.contains("talqor_typed_list_push_ptr"),
        "unexpected push R2 diagnostic: {err_push}"
    );

    // (2) Tamper `talqor_intrinsic_typed_list_store_ptr` to store unnarrowed `Base` into `list[CyclicSub?]`.
    let mut tampered_store = f_orig.clone();
    tampered_store.proofs.clear();
    tampered_store.witness_by_site.clear();
    let (s_blk, s_idx, s_recv, s_eff) = tampered_store
        .blocks
        .iter_mut()
        .find_map(|b| {
            let b_id = b.id;
            b.instructions
                .iter_mut()
                .enumerate()
                .find_map(|(i, inst)| match (&mut inst.op, inst.effect_flow) {
                    (
                        LowOp::Call {
                            callee: LowCallee::Runtime(name),
                            args,
                            ..
                        },
                        Some(flow),
                    ) if name == "talqor_intrinsic_typed_list_store_ptr" && args.len() > 4 => {
                        args[3] = base_op.clone();
                        args[4] = LowOperand {
                            ty: LowType::I64,
                            kind: LowOperandKind::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
                        };
                        Some((b_id, i, args[0].clone(), flow.input))
                    }
                    _ => None,
                })
        })
        .expect("missing talqor_intrinsic_typed_list_store_ptr in push_and_store");
    tampered_store
        .verify()
        .expect("tampered typed_list_store baseline without proof must pass");
    let err_store = tampered_store
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: s_recv,
                value: base_op,
                effect_token: s_eff,
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc: list_scc,
                    value_scc: base_scc,
                    receiver_cyclic: true,
                    value_cyclic: false,
                },
            },
            definition: LowProofDefinition {
                block: s_blk,
                instruction: s_idx,
            },
        }])
        .expect_err("R2 MUST reject DiffScc storing unnarrowed Base into list[CyclicSub?]");
    assert!(
        err_store.contains("DiffScc slot type incompatibility (T_val <: T_slot)")
            && err_store.contains("talqor_intrinsic_typed_list_store_ptr"),
        "unexpected typed_list_store R2 diagnostic: {err_store}"
    );
}

#[test]
fn r2_slot_compat_tampered_lowmir_bad_offset_inline_struct_and_dynamic_stores_rejected_by_r2() {
    let source = r#"
class Base {}

class CyclicSub : Base {
    back: Holder? = none
}

class DisjointSub : Base {
    loop_next: DisjointSub? = none
}

struct EmbeddedSlot {
    cyc: CyclicSub? = none
    disj: DisjointSub? = none
}

class Holder {
    tag: int = 0
    weak weak_disj: DisjointSub? = none
    disjoint_slot: DisjointSub? = none
    embedded: EmbeddedSlot = EmbeddedSlot()
    cyc_slot: CyclicSub? = none
}

fn store_disjoint(h: Holder, d: DisjointSub, dyn_off: int) -> int {
    h.disjoint_slot = d
    return dyn_off
}

fn store_embedded(h: Holder, d: DisjointSub, b: Base) {
    h.embedded.disj = d
    let s: CyclicSub = (CyclicSub)((Extended.Class)(b))
    h.embedded.cyc = s
}

fn store_list(xs: list[CyclicSub?], d: DisjointSub) {
    let dummy: CyclicSub? = none
    xs[0] = dummy
    let _ = d
}
"#;
    let low_mod = lower_and_verify(source, SsccElisionMode::Full);
    let sccs = compute_type_sccs(&low_mod.type_layouts);
    let (holder_scc, holder_cyc) = sccs.scc_of_class("Holder");
    let (disj_scc, disj_cyc) = sccs.scc_of_class("DisjointSub");
    let (base_scc, base_cyc) = sccs.scc_of_class("Base");
    assert!(holder_cyc && disj_cyc && holder_scc != disj_scc && !base_cyc);

    let holder_layout = &low_mod.type_layouts["Holder"];
    let tag_off = holder_layout
        .fields
        .iter()
        .find(|f| f.name == "tag")
        .expect("Holder.tag")
        .byte_offset;
    let weak_off = holder_layout
        .fields
        .iter()
        .find(|f| f.name == "weak_disj")
        .expect("Holder.weak_disj")
        .byte_offset;

    let f_store = low_mod
        .functions
        .iter()
        .find(|f| f.name == "store_disjoint")
        .expect("missing store_disjoint");
    // Baseline `h.disjoint_slot = d` legitimately elides via DiffScc!
    assert!(
        f_store.proofs.iter().any(|p| matches!(
            p.kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc,
                    value_scc,
                    ..
                },
                ..
            } if receiver_scc == holder_scc && value_scc == disj_scc
        )),
        "store_disjoint baseline must elide via DiffScc"
    );

    let dyn_off_id = f_store
        .values
        .iter()
        .find(|v| {
            matches!(v.definition, talqor::mir::low::LowValueDefinition::Parameter { index: 2 })
        })
        .expect("missing dyn_off param")
        .id;
    let dyn_off_op = LowOperand {
        ty: LowType::I64,
        kind: LowOperandKind::Value(dyn_off_id),
    };

    let locate_obj_store = |f: &talqor::mir::low::LowFunction| {
        f.blocks
            .iter()
            .find_map(|b| {
                b.instructions
                    .iter()
                    .enumerate()
                    .find_map(|(i, inst)| match (&inst.op, inst.effect_flow) {
                        (
                            LowOp::Call {
                                callee: LowCallee::Runtime(name),
                                args,
                                ..
                            },
                            Some(flow),
                        ) if name == "talqor_intrinsic_obj_store_ptr" && args.len() > 4 => {
                            Some((b.id, i, args[0].clone(), args[3].clone(), flow.input))
                        }
                        _ => None,
                    })
            })
            .expect("missing talqor_intrinsic_obj_store_ptr")
    };

    // (1) Non-constant `byte_offset` on `talqor_intrinsic_obj_store_ptr` -> fail-closed rejected.
    {
        let mut t = f_store.clone();
        t.proofs.clear();
        t.witness_by_site.clear();
        let (blk, idx, recv, val, eff) = locate_obj_store(&t);
        if let LowOp::Call { args, .. } = &mut t.blocks[blk as usize].instructions[idx].op {
            args[1] = dyn_off_op.clone();
        }
        t.verify().expect("non-const offset baseline without proof passes");
        let err = t
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: recv,
                    value: val,
                    effect_token: eff,
                    reason: AcyclicWitnessReason::DiffScc {
                        receiver_scc: holder_scc,
                        value_scc: disj_scc,
                        receiver_cyclic: true,
                        value_cyclic: true,
                    },
                },
                definition: LowProofDefinition {
                    block: blk,
                    instruction: idx,
                },
            }])
            .expect_err("non-constant byte_offset MUST be rejected by R2 DiffScc");
        assert!(
            err.contains("compile-time constant byte_offset"),
            "unexpected non-const offset diagnostic: {err}"
        );
    }

    // (2) Invalid offsets (out-of-bounds, negative, scalar field, WeakPtr field) -> fail-closed rejected.
    for (label, bad_off, expected_substr) in [
        ("out_of_bounds", 992i64, "does not resolve to a strong typed ArcPtr field slot"),
        ("negative", -8i64, "negative byte_offset"),
        ("scalar_field", tag_off, "does not resolve to a strong typed ArcPtr field slot"),
        ("weak_field", weak_off, "does not resolve to a strong typed ArcPtr field slot"),
    ] {
        let mut t = f_store.clone();
        t.proofs.clear();
        t.witness_by_site.clear();
        let (blk, idx, recv, val, eff) = locate_obj_store(&t);
        if let LowOp::Call { args, .. } = &mut t.blocks[blk as usize].instructions[idx].op {
            args[1] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(bad_off),
            };
        }
        t.verify().expect("bad offset baseline without proof passes");
        let err = t
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: recv,
                    value: val,
                    effect_token: eff,
                    reason: AcyclicWitnessReason::DiffScc {
                        receiver_scc: holder_scc,
                        value_scc: disj_scc,
                        receiver_cyclic: true,
                        value_cyclic: true,
                    },
                },
                definition: LowProofDefinition {
                    block: blk,
                    instruction: idx,
                },
            }])
            .expect_err(&format!(
                "offset case {label} MUST be rejected by R2 DiffScc"
            ));
        assert!(
            err.contains(expected_substr),
            "offset case {label}: expected '{expected_substr}', got: {err}"
        );
    }

    // (3) InlineStruct flattened field: positive `h.embedded.disj = d` elides via DiffScc,
    //     while tampering `h.embedded.cyc` to store unnarrowed `Base` is rejected by R2!
    let f_emb = low_mod
        .functions
        .iter()
        .find(|f| f.name == "store_embedded")
        .expect("missing store_embedded");
    assert!(
        f_emb.proofs.iter().any(|p| matches!(
            p.kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::DiffScc {
                    receiver_scc,
                    value_scc,
                    ..
                },
                ..
            } if receiver_scc == holder_scc && value_scc == disj_scc
        )),
        "InlineStruct flattened field h.embedded.disj = d must legitimately elide via DiffScc"
    );
    {
        let mut t = f_emb.clone();
        t.proofs.clear();
        t.witness_by_site.clear();
        let emb_off = holder_layout
            .fields
            .iter()
            .find(|f| f.name == "embedded")
            .expect("Holder.embedded")
            .byte_offset;
        let base_id = t
            .values
            .iter()
            .find(|v| {
                matches!(v.definition, talqor::mir::low::LowValueDefinition::Parameter { index: 2 })
            })
            .expect("missing b: Base param")
            .id;
        let base_op = LowOperand {
            ty: t.values[base_id as usize].ty,
            kind: LowOperandKind::Value(base_id),
        };
        let (blk, idx, recv, eff) = t
            .blocks
            .iter_mut()
            .find_map(|b| {
                let b_id = b.id;
                b.instructions
                    .iter_mut()
                    .enumerate()
                    .find_map(|(i, inst)| match (&mut inst.op, inst.effect_flow) {
                        (
                            LowOp::Call {
                                callee: LowCallee::Runtime(name),
                                args,
                                ..
                            },
                            Some(flow),
                        ) if name == "talqor_intrinsic_obj_store_ptr"
                            && args.len() > 4
                            && matches!(args[1].kind, LowOperandKind::ConstInt(off) if off == emb_off) =>
                        {
                            args[3] = base_op.clone();
                            args[4] = LowOperand {
                                ty: LowType::I64,
                                kind: LowOperandKind::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
                            };
                            Some((b_id, i, args[0].clone(), flow.input))
                        }
                        _ => None,
                    })
            })
            .expect("missing folded InlineStruct store to h.embedded.cyc");
        t.verify().expect("tampered InlineStruct baseline passes");
        let err = t
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: recv,
                    value: base_op,
                    effect_token: eff,
                    reason: AcyclicWitnessReason::DiffScc {
                        receiver_scc: holder_scc,
                        value_scc: base_scc,
                        receiver_cyclic: true,
                        value_cyclic: false,
                    },
                },
                definition: LowProofDefinition {
                    block: blk,
                    instruction: idx,
                },
            }])
            .expect_err("R2 MUST reject DiffScc storing unnarrowed Base into InlineStruct field EmbeddedSlot.cyc");
        assert!(
            err.contains("DiffScc slot type incompatibility (T_val <: T_slot)")
                && err.contains("Holder.cyc"),
            "unexpected InlineStruct R2 diagnostic: {err}"
        );
    }

    // (4) Open/dynamic `talqor_intrinsic_obj_store_any` on a Class receiver with forged DiffScc -> rejected!
    {
        let mut t = f_store.clone();
        t.proofs.clear();
        t.witness_by_site.clear();
        let (blk, idx, recv, val, eff) = locate_obj_store(&t);
        if let LowOp::Call { callee, args, .. } = &mut t.blocks[blk as usize].instructions[idx].op {
            *callee = LowCallee::Runtime("talqor_intrinsic_obj_store_any".into());
            // `obj_store_any(base, offset, val, tag, flags, check_null)` swaps args[2] and args[3].
            args[2] = val.clone();
            args[3] = LowOperand {
                ty: LowType::I64,
                kind: LowOperandKind::ConstInt(TAG_OBJECT),
            };
        }
        t.verify().expect("tampered obj_store_any baseline passes");
        let err = t
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: recv,
                    value: val,
                    effect_token: eff,
                    reason: AcyclicWitnessReason::DiffScc {
                        receiver_scc: holder_scc,
                        value_scc: disj_scc,
                        receiver_cyclic: true,
                        value_cyclic: true,
                    },
                },
                definition: LowProofDefinition {
                    block: blk,
                    instruction: idx,
                },
            }])
            .expect_err("forged DiffScc on talqor_intrinsic_obj_store_any (class receiver) MUST be rejected");
        assert!(
            err.contains("DiffScc rejects untyped or open/dynamic store site 'talqor_intrinsic_obj_store_any'"),
            "unexpected obj_store_any R2 diagnostic: {err}"
        );
    }

    // (5) Open/dynamic `talqor_list_set` with closed operands and forged DiffScc -> rejected!
    {
        let f_list = low_mod
            .functions
            .iter()
            .find(|f| f.name == "store_list")
            .expect("missing store_list");
        let list_ty = TyKind::list_of(TyKind::nullable(TyKind::Class("CyclicSub".into())));
        let (list_scc, list_cyc) = sccs.scc_of_type(&list_ty);
        assert!(list_scc != 0 && list_scc != disj_scc);

        let mut t = f_list.clone();
        t.proofs.clear();
        t.witness_by_site.clear();
        let disj_id = t
            .values
            .iter()
            .find(|v| {
                matches!(v.definition, talqor::mir::low::LowValueDefinition::Parameter { index: 1 })
            })
            .expect("missing d: DisjointSub param")
            .id;
        let disj_op = LowOperand {
            ty: t.values[disj_id as usize].ty,
            kind: LowOperandKind::Value(disj_id),
        };
        let (blk, idx, recv, eff) = t
            .blocks
            .iter_mut()
            .find_map(|b| {
                let b_id = b.id;
                b.instructions
                    .iter_mut()
                    .enumerate()
                    .find_map(|(i, inst)| match (&mut inst.op, inst.effect_flow) {
                        (
                            LowOp::Call {
                                callee,
                                args,
                                abi,
                            },
                            Some(flow),
                        ) => {
                            let is_typed_store = matches!(
                                callee,
                                LowCallee::Runtime(n) if n == "talqor_intrinsic_typed_list_store_ptr"
                            );
                            if is_typed_store && args.len() > 3 {
                                *callee = LowCallee::Runtime("talqor_list_set".into());
                                args.truncate(4);
                                args[2] = LowOperand {
                                    ty: LowType::I64,
                                    kind: LowOperandKind::ConstInt(TAG_OBJECT),
                                };
                                args[3] = disj_op.clone();
                                abi.params = vec![LowType::I64; 4];
                                abi.argument_access = vec![
                                    ArgumentAccess::Write,
                                    ArgumentAccess::None,
                                    ArgumentAccess::None,
                                    ArgumentAccess::Capture,
                                ];
                                abi.param_ownership = vec![
                                    ParamOwnership::Borrowed,
                                    ParamOwnership::None,
                                    ParamOwnership::None,
                                    ParamOwnership::Borrowed,
                                ];
                                Some((b_id, i, args[0].clone(), flow.input))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    })
            })
            .expect("missing typed_list_store_ptr in store_list");
        t.verify().expect("tampered talqor_list_set baseline passes");
        let err = t
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: recv,
                    value: disj_op,
                    effect_token: eff,
                    reason: AcyclicWitnessReason::DiffScc {
                        receiver_scc: list_scc,
                        value_scc: disj_scc,
                        receiver_cyclic: list_cyc,
                        value_cyclic: disj_cyc,
                    },
                },
                definition: LowProofDefinition {
                    block: blk,
                    instruction: idx,
                },
            }])
            .expect_err("forged DiffScc on talqor_list_set MUST be rejected");
        assert!(
            err.contains("DiffScc rejects untyped or open/dynamic store site 'talqor_list_set'"),
            "unexpected talqor_list_set R2 diagnostic: {err}"
        );
    }
}
