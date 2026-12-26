//! LowVerifier FFI / `extern` boundary ownership, escape, and slot-borrow guards.
//!
//! Covers all three FFI / `extern` soundness invariants across BOTH compiled surface
//! `extern "C" fn` calls (`LowCallee::Runtime`) and direct `LowCallee::Direct` extern
//! calls:
//! 1. `verify_low_module` rejects `extern` calls claiming `Fresh` return ownership,
//!    `ParamOwnership::Move`, `ParamOwnership::MoveUnique`, non-`C` convention, or
//!    non-`Capture` pointer/`Any` `ArgumentAccess`.
//! 2. A freshly allocated object escaping through an `extern` call retains its SSCC
//!    write barrier (is NOT elided), receives conservative escaping/capturing ABI
//!    (`CallConvention::C`, `ArgumentAccess::Capture`, `FieldWriteSummary::TOP`), and
//!    any forged `FreshDisjoint` (R4) or `UniqueOwnedDisjoint` (R5) proof is
//!    deterministically rejected by `LowVerifier` (while the non-escaping counterpart
//!    elides cleanly).
//! 3. An unretained strong-pointer slot borrow (`talqor_intrinsic_mem_load_i64` or
//!    `talqor_intrinsic_typed_list_load_i64`) across an `extern` call — including
//!    both pointer-taking and 0-arg `extern "C"` calls in both intra-block and
//!    cross-block CFGs — is transitioned to `LinState::Severed` and rejected by
//!    `LowVerifier` R8c (while baselines without post-`extern` unretained use or with
//!    an explicit retain anchor pass `verify_low_module`).

use std::collections::{BTreeMap, HashSet};

use talqor::hir::{HirExternFunction, HirLowering, TyKind};
use talqor::mir::low::low_prepare::{
    prepare_low_module, LowModule, LowPrepareOptions, SsccElisionMode,
};
use talqor::mir::low::{
    verify_low_module, AcyclicWitnessReason, ArgumentAccess, CallAbi, CallConvention, LowCallee,
    LowFunction, LowOp, LowOperandKind, LowProof, LowProofDefinition, LowProofKind,
    LowValueDefinition, MayNotAliasReason, ModuleCallAbiMap, ParamOwnership, ReturnOwnership,
    SsccCompileStats,
};
use talqor::mir::mid::MidFunction;
use talqor::mir::opt::{
    analyze_module_summaries, optimize_module, FieldWriteSummary, OptLevel, OptimizeOptions,
    OptimizationReport,
};
use talqor::mir::{
    BlockId, LocalId, MirBlock, MirBuilder, MirFieldLayout, MirFieldStorageKind, MirFuncSig,
    MirFunction, MirLocal, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator,
    MirTypeLayout,
};
use talqor::runtime::{
    ARC_STORE_FLAG_RETAIN_NEW, META_MAY_CYCLE, META_NO_ARC_SLOTS, TAG_INT, TAG_OBJECT,
    TALQOR_OBJ_HEADER_BYTES,
};

fn lower_source_and_verify(
    source: &str,
    mode: SsccElisionMode,
) -> (LowModule, MirModule, OptimizationReport) {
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
    verify_low_module(&low_mod).expect("verify_low_module must accept baseline module");
    (low_mod, mir, report)
}

fn make_local(id: LocalId, name: &str, ty: TyKind) -> MirLocal {
    MirLocal {
        id,
        name: name.into(),
        ty,
    }
}

fn make_fn(
    name: &str,
    params: Vec<TyKind>,
    return_ty: TyKind,
    locals: Vec<MirLocal>,
    blocks: Vec<MirBlock>,
) -> MirFunction {
    MirFunction {
        name: name.into(),
        sig: MirFuncSig { params, return_ty },
        locals,
        blocks,
        is_closure_body: false,
        is_async_resume: false,
        moved_locals: HashSet::new(),
    }
}

fn make_blk(id: BlockId, stmts: Vec<MirStmt>, terminator: MirTerminator) -> MirBlock {
    MirBlock {
        id,
        stmts,
        terminator: Some(terminator),
    }
}

fn cyclic_node_layouts() -> BTreeMap<String, MirTypeLayout> {
    let hdr = TALQOR_OBJ_HEADER_BYTES;
    let node_ty = TyKind::Class("Node".into());
    let mut layouts = BTreeMap::new();
    layouts.insert(
        "Node".into(),
        MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "Node".into(),
            type_id: 1,
            is_structure: false,
            header_bytes: hdr,
            num_slots: 1,
            byte_size: hdr + 8,
            flags: META_MAY_CYCLE,
            slot_tags: vec![TAG_OBJECT],
            fields: vec![MirFieldLayout {
                name: "next".into(),
                ty: TyKind::nullable(node_ty),
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: hdr as i64,
                storage: MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
            }],
        },
    );
    layouts
}

fn parent_child_layouts() -> BTreeMap<String, MirTypeLayout> {
    let hdr = TALQOR_OBJ_HEADER_BYTES;
    let child_ty = TyKind::Class("Child".into());
    let mut layouts = BTreeMap::new();
    layouts.insert(
        "Child".into(),
        MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "Child".into(),
            type_id: 20,
            is_structure: false,
            header_bytes: hdr,
            num_slots: 1,
            byte_size: hdr + 8,
            flags: META_NO_ARC_SLOTS,
            slot_tags: vec![TAG_INT],
            fields: vec![MirFieldLayout {
                name: "val".into(),
                ty: TyKind::Int64,
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: hdr as i64,
                storage: MirFieldStorageKind::ScalarI64,
            }],
        },
    );
    layouts.insert(
        "Parent".into(),
        MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "Parent".into(),
            type_id: 21,
            is_structure: false,
            header_bytes: hdr,
            num_slots: 1,
            byte_size: hdr + 8,
            flags: 0,
            slot_tags: vec![TAG_OBJECT],
            fields: vec![MirFieldLayout {
                name: "child".into(),
                ty: TyKind::nullable(child_ty),
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: hdr as i64,
                storage: MirFieldStorageKind::ArcPtr { tag: TAG_OBJECT },
            }],
        },
    );
    layouts
}

fn obj_alloc_stmt(dst: LocalId, ty: TyKind) -> MirStmt {
    MirStmt::Assign(
        dst,
        MirRValue::RuntimeCall {
            func: "talqor_obj_new".into(),
            args: vec![],
            arg_types: vec![],
            ret_ty: ty,
        },
    )
}

fn obj_store_stmt(dst: LocalId, receiver: MirOperand, val: MirOperand, flags: i64) -> MirStmt {
    let hdr = TALQOR_OBJ_HEADER_BYTES as i64;
    MirStmt::Assign(
        dst,
        MirRValue::RuntimeCall {
            func: "talqor_intrinsic_obj_store_ptr".into(),
            args: vec![
                receiver,
                MirOperand::ConstInt(hdr),
                MirOperand::ConstInt(TAG_OBJECT),
                val,
                MirOperand::ConstInt(flags),
                MirOperand::ConstInt(0),
            ],
            arg_types: vec![TyKind::Int64; 6],
            ret_ty: TyKind::Void,
        },
    )
}

fn mem_load_ptr_stmt(dst: LocalId, obj: MirOperand, offset: i64) -> MirStmt {
    MirStmt::Assign(
        dst,
        MirRValue::RuntimeCall {
            func: "talqor_intrinsic_mem_load_i64".into(),
            args: vec![obj, MirOperand::ConstInt(offset), MirOperand::ConstInt(1)],
            arg_types: vec![TyKind::Int64; 3],
            ret_ty: TyKind::Int64,
        },
    )
}

fn typed_list_load_ptr_stmt(dst: LocalId, list: MirOperand, index: i64) -> MirStmt {
    MirStmt::Assign(
        dst,
        MirRValue::RuntimeCall {
            func: "talqor_intrinsic_typed_list_load_i64".into(),
            args: vec![
                list,
                MirOperand::ConstInt(index),
                MirOperand::ConstInt(1),
            ],
            arg_types: vec![TyKind::Int64; 3],
            ret_ty: TyKind::Int64,
        },
    )
}

fn make_low_module(
    functions: Vec<LowFunction>,
    externs: Vec<HirExternFunction>,
    type_layouts: BTreeMap<String, MirTypeLayout>,
) -> LowModule {
    LowModule {
        functions,
        externs,
        type_layouts,
        call_abis: ModuleCallAbiMap::new(),
        witness_sites: Vec::new(),
        sscc_compile_stats: SsccCompileStats::ZERO,
        hazard_site_flags: Vec::new(),
    }
}

fn locate_named_call<'a>(func: &'a LowFunction, target: &str) -> &'a CallAbi {
    for block in &func.blocks {
        for inst in &block.instructions {
            if let LowOp::Call {
                callee: LowCallee::Direct(name) | LowCallee::Runtime(name),
                abi,
                ..
            } = &inst.op
            {
                if name == target {
                    return abi;
                }
            }
        }
    }
    panic!("missing Direct/Runtime call '{target}' in '{}'", func.name);
}

fn locate_named_call_mut<'a>(func: &'a mut LowFunction, target: &str) -> &'a mut CallAbi {
    for block in &mut func.blocks {
        for inst in &mut block.instructions {
            if let LowOp::Call {
                callee: LowCallee::Direct(name) | LowCallee::Runtime(name),
                abi,
                ..
            } = &mut inst.op
            {
                if name == target {
                    return abi;
                }
            }
        }
    }
    panic!("missing Direct/Runtime call '{target}' in '{}'", func.name);
}

// ============================================================================
// Test 1: verify_low_module rejects extern Fresh return, Move/MoveUnique,
//         non-C convention, and non-Capture pointer/Any access
//         (both LowCallee::Runtime from surface extern "C" and LowCallee::Direct)
// ============================================================================

#[test]
fn ffi_extern_verify_low_module_rejects_extern_fresh_move_and_move_unique() {
    // Part A: End-to-end surface Talqor `extern "C" fn` lowering (`LowCallee::Runtime`).
    let source = r#"
extern "C" fn ffi_echo(s: str) -> str

fn call_ffi_echo(a: str, b: str) -> str {
    let fresh_s = a + b
    return ffi_echo(fresh_s)
}
"#;
    let (low_mod, mir, _report) = lower_source_and_verify(source, SsccElisionMode::Full);
    assert!(
        low_mod.externs.iter().any(|e| e.name == "ffi_echo"),
        "LowModule.externs must record extern 'ffi_echo'"
    );
    assert!(
        !low_mod.call_abis.contains_key("ffi_echo"),
        "extern 'ffi_echo' must never receive an optimistic internal call_abis entry"
    );

    let summaries = analyze_module_summaries(&mir);
    let caller_summary = summaries
        .get("call_ffi_echo")
        .expect("missing summary for call_ffi_echo");
    assert!(
        caller_summary.effects.writes
            && caller_summary.effects.may_capture
            && caller_summary
                .effects
                .may_write_obj_field("Node", TALQOR_OBJ_HEADER_BYTES as i64)
            && caller_summary.effects.may_write_list_data()
            && caller_summary.effects.may_write_list_len_or_ptr()
            && !caller_summary.returns_fresh
            && caller_summary.escapes_args.is_unknown(),
        "caller invoking extern must inherit CallSummary::conservative_top(), got: {caller_summary:?}"
    );

    let f_echo = low_mod
        .functions
        .iter()
        .find(|f| f.name == "call_ffi_echo")
        .expect("missing call_ffi_echo");
    let echo_abi = locate_named_call(f_echo, "ffi_echo");
    assert_eq!(echo_abi.convention, CallConvention::C);
    assert!(!echo_abi.returns_fresh);
    assert_eq!(echo_abi.return_ownership, ReturnOwnership::Owned);
    assert_eq!(echo_abi.param_ownership, vec![ParamOwnership::Borrowed]);
    assert_eq!(echo_abi.argument_access, vec![ArgumentAccess::Capture]);
    assert_eq!(echo_abi.field_writes, FieldWriteSummary::TOP);

    // Tamper surface `LowCallee::Runtime("ffi_echo")` to claim Fresh return -> rejected.
    let mut tamper_e2e_fresh = low_mod.clone();
    {
        let f = tamper_e2e_fresh
            .functions
            .iter_mut()
            .find(|f| f.name == "call_ffi_echo")
            .unwrap();
        let abi = locate_named_call_mut(f, "ffi_echo");
        abi.returns_fresh = true;
        abi.return_ownership = ReturnOwnership::Fresh;
    }
    let err_e2e_fresh = verify_low_module(&tamper_e2e_fresh)
        .expect_err("extern Runtime call claiming Fresh return MUST be rejected");
    assert!(
        err_e2e_fresh.contains("Fresh return"),
        "unexpected e2e Fresh error: {err_e2e_fresh}"
    );

    // Tamper surface `LowCallee::Runtime("ffi_echo")` to downgrade Capture -> Read -> rejected.
    let mut tamper_e2e_read = low_mod.clone();
    {
        let f = tamper_e2e_read
            .functions
            .iter_mut()
            .find(|f| f.name == "call_ffi_echo")
            .unwrap();
        let abi = locate_named_call_mut(f, "ffi_echo");
        abi.argument_access = vec![ArgumentAccess::Read];
    }
    let err_e2e_read = verify_low_module(&tamper_e2e_read)
        .expect_err("extern call downgrading pointer ArgumentAccess to Read MUST be rejected");
    assert!(
        err_e2e_read.contains("requires ArgumentAccess::Capture"),
        "unexpected e2e Read error: {err_e2e_read}"
    );

    // Tamper surface `LowCallee::Runtime("ffi_echo")` to drop CallConvention::C -> rejected.
    let mut tamper_e2e_conv = low_mod;
    {
        let f = tamper_e2e_conv
            .functions
            .iter_mut()
            .find(|f| f.name == "call_ffi_echo")
            .unwrap();
        let abi = locate_named_call_mut(f, "ffi_echo");
        abi.convention = CallConvention::Runtime;
    }
    let err_e2e_conv = verify_low_module(&tamper_e2e_conv)
        .expect_err("declared extern call with non-C convention MUST be rejected");
    assert!(
        err_e2e_conv.contains("must use CallConvention::C"),
        "unexpected e2e convention error: {err_e2e_conv}"
    );

    // Part B: Direct `LowModule` testing ALL THREE ownership tamperings (`Fresh`, `Move`,
    // `MoveUnique`) on BOTH `LowCallee::Direct` AND `LowCallee::Runtime` extern calls,
    // ensuring `func.verify()` passes R8 and `verify_low_module` specifically rejects
    // with `"cannot claim Fresh return or Move/MoveUnique parameter ownership"`.
    let layouts = cyclic_node_layouts();
    let node_ty = TyKind::Class("Node".into());

    for use_runtime_callee in [false, true] {
        let ext_name = if use_runtime_callee {
            "ffi_sink_runtime"
        } else {
            "ffi_sink_direct"
        };
        let call_rvalue = if use_runtime_callee {
            MirRValue::RuntimeCall {
                func: ext_name.into(),
                args: vec![MirOperand::Local(0)],
                arg_types: vec![node_ty.clone()],
                ret_ty: node_ty.clone(),
            }
        } else {
            MirRValue::Call {
                func: ext_name.into(),
                args: vec![MirOperand::Local(0)],
                ret_ty: node_ty.clone(),
            }
        };
        let mir_caller = make_fn(
            if use_runtime_callee {
                "call_ffi_sink_runtime"
            } else {
                "call_ffi_sink_direct"
            },
            vec![],
            node_ty.clone(),
            vec![
                make_local(0, "n", node_ty.clone()),
                make_local(1, "out", node_ty.clone()),
            ],
            vec![make_blk(
                0,
                vec![
                    obj_alloc_stmt(0, node_ty.clone()),
                    MirStmt::Assign(1, call_rvalue),
                ],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        let mid = MidFunction::from_mir(&mir_caller).expect("valid MidFunction");
        let mut low_caller =
            LowFunction::from_mid_with_layouts(&mid, &layouts).expect("valid baseline LowFunction");
        {
            let abi = locate_named_call_mut(&mut low_caller, ext_name);
            abi.convention = CallConvention::C;
            abi.field_writes = FieldWriteSummary::TOP;
            assert!(!abi.returns_fresh);
            assert_eq!(abi.return_ownership, ReturnOwnership::Owned);
            assert_eq!(abi.param_ownership, vec![ParamOwnership::Borrowed]);
            assert_eq!(abi.argument_access, vec![ArgumentAccess::Capture]);
        }
        let extern_decl = HirExternFunction {
            name: ext_name.into(),
            params: vec![node_ty.clone()],
            return_ty: node_ty.clone(),
        };
        let baseline_mod = make_low_module(vec![low_caller], vec![extern_decl], layouts.clone());
        verify_low_module(&baseline_mod)
            .expect("baseline Borrowed + non-Fresh extern call must pass verify_low_module");

        // (a) Tamper extern call to claim Fresh return ownership.
        let mut tamper_fresh = baseline_mod.clone();
        {
            let abi = locate_named_call_mut(&mut tamper_fresh.functions[0], ext_name);
            abi.returns_fresh = true;
            abi.return_ownership = ReturnOwnership::Fresh;
        }
        if !use_runtime_callee {
            tamper_fresh.functions[0]
                .verify()
                .expect("consistent Fresh ABI passes func.verify() before module extern check");
        }
        let err_fresh = verify_low_module(&tamper_fresh)
            .expect_err("extern call claiming Fresh return MUST be rejected");
        if use_runtime_callee {
            assert!(
                err_fresh.contains("Fresh return"),
                "unexpected Runtime Fresh extern error: {err_fresh}"
            );
        } else {
            assert!(
                err_fresh
                    .contains("cannot claim Fresh return or Move/MoveUnique parameter ownership"),
                "unexpected Direct Fresh extern error: {err_fresh}"
            );
        }

        // (b) Tamper extern call to claim ParamOwnership::Move.
        let mut tamper_move = baseline_mod.clone();
        {
            let abi = locate_named_call_mut(&mut tamper_move.functions[0], ext_name);
            abi.param_ownership = vec![ParamOwnership::Move];
        }
        tamper_move.functions[0]
            .verify()
            .expect("Move of fresh Owned(1) passes func.verify() before module extern check");
        let err_move = verify_low_module(&tamper_move)
            .expect_err("extern call claiming Move param MUST be rejected by verify_low_module");
        assert!(
            err_move.contains("cannot claim Fresh return or Move/MoveUnique parameter ownership"),
            "unexpected Move extern error ({ext_name}): {err_move}"
        );

        // (c) Tamper extern call to claim ParamOwnership::MoveUnique.
        let mut tamper_move_unique = baseline_mod;
        {
            let abi = locate_named_call_mut(&mut tamper_move_unique.functions[0], ext_name);
            abi.param_ownership = vec![ParamOwnership::MoveUnique];
        }
        tamper_move_unique.functions[0]
            .verify()
            .expect("MoveUnique of fresh Owned(1) passes func.verify() before module extern check");
        let err_move_unique = verify_low_module(&tamper_move_unique)
            .expect_err("extern call claiming MoveUnique param MUST be rejected");
        assert!(
            err_move_unique
                .contains("cannot claim Fresh return or Move/MoveUnique parameter ownership"),
            "unexpected MoveUnique extern error ({ext_name}): {err_move_unique}"
        );
    }
}

// ============================================================================
// Test 2: Fresh object escaping via extern call blocks elision and rejects
//         forged R4 (FreshDisjoint) and R5 (UniqueOwnedDisjoint) proofs
// ============================================================================

#[test]
fn ffi_extern_fresh_escape_via_extern_retains_barrier_and_rejects_forged_r4_r5() {
    // Positive counterpart: without an intervening `extern` call, `a.next = b` elides cleanly.
    let positive_source = r#"
class Node {
    next: Node? = none
}

fn fresh_store_clean() -> Node {
    let a = Node()
    let b = Node()
    a.next = b
    return a
}
"#;
    let (pos_mod, _, _) = lower_source_and_verify(positive_source, SsccElisionMode::Full);
    let f_pos = pos_mod
        .functions
        .iter()
        .find(|f| f.name == "fresh_store_clean")
        .expect("missing fresh_store_clean");
    assert!(
        f_pos.proofs.iter().any(|p| matches!(
            p.kind,
            LowProofKind::AcyclicStoreWitness {
                reason: AcyclicWitnessReason::FreshDisjoint { .. }
                    | AcyclicWitnessReason::UniqueOwnedDisjoint { .. },
                ..
            }
        )),
        "non-escaping fresh store a.next = b must elide via FreshDisjoint/UniqueOwnedDisjoint, got: {:?}",
        f_pos.proofs
    );
    assert!(
        f_pos.site_id_by_inst.is_empty(),
        "non-escaping fresh store must elide its SSCC write barrier"
    );

    // Negative end-to-end case: `a` escapes into `extern "C" fn ffi_observe(n: any) -> int`
    // (lowered as `LowCallee::Runtime("ffi_observe")` with `CallConvention::C` + `TOP`)
    // before `a.next = b`.
    let negative_source = r#"
extern "C" fn ffi_observe(n: any) -> int

class Node {
    next: Node? = none
}

fn fresh_store_after_extern() -> int {
    let a = Node()
    let b = Node()
    let r = ffi_observe(a)
    a.next = b
    return r
}
"#;
    let (neg_mod, neg_mir, _) = lower_source_and_verify(negative_source, SsccElisionMode::Full);
    assert!(
        neg_mod.externs.iter().any(|e| e.name == "ffi_observe"),
        "LowModule.externs must contain ffi_observe"
    );

    // Verify CallSummary collapses caller to conservative_top() with writes_unknown_obj_field.
    let neg_summaries = analyze_module_summaries(&neg_mir);
    let fn_summary = neg_summaries
        .get("fresh_store_after_extern")
        .expect("missing summary for fresh_store_after_extern");
    assert!(
        fn_summary.effects.may_capture
            && fn_summary.effects.may_write_obj_field_in_layouts(
                "Node",
                TALQOR_OBJ_HEADER_BYTES as i64,
                &neg_mod.type_layouts
            )
            && fn_summary.effects.may_write_list_data()
            && fn_summary.effects.may_write_list_len_or_ptr()
            && fn_summary.escapes_args.is_unknown(),
        "extern call must collapse CallSummary to conservative_top(), got: {fn_summary:?}"
    );

    let f_neg = neg_mod
        .functions
        .iter()
        .find(|f| f.name == "fresh_store_after_extern")
        .expect("missing fresh_store_after_extern");

    // Verify `ffi_observe` call lowered with C convention + conservative capturing ABI + TOP.
    let ffi_abi = locate_named_call(f_neg, "ffi_observe");
    assert_eq!(ffi_abi.convention, CallConvention::C);
    assert_eq!(ffi_abi.argument_access, vec![ArgumentAccess::Capture]);
    assert!(!ffi_abi.returns_fresh);
    assert!(ffi_abi.field_writes.writes_unknown_obj_field);
    assert!(ffi_abi.field_writes.writes_list_data);
    assert!(ffi_abi.field_writes.may_write_obj_field_in_layouts(
        "Node",
        TALQOR_OBJ_HEADER_BYTES as i64,
        &neg_mod.type_layouts
    ));

    // Locate `a.next = b` (`talqor_intrinsic_obj_store_ptr`) and confirm barrier is retained.
    let (store_blk, store_idx, recv_op, val_op, eff_in) = f_neg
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
            ) if name == "talqor_intrinsic_obj_store_ptr"
                && args.len() > 3
                && matches!(args[3].kind, LowOperandKind::Value(_)) =>
            {
                Some((b_id, i, args[0].clone(), args[3].clone(), flow.input))
            }
            _ => None,
        })
        .expect("missing talqor_intrinsic_obj_store_ptr for a.next = b");

    assert!(
        !f_neg.witness_by_site.contains_key(&(store_blk, store_idx))
            && !f_neg.proofs.iter().any(|p| {
                p.definition
                    == LowProofDefinition {
                        block: store_blk,
                        instruction: store_idx,
                    }
            }),
        "a.next = b MUST NOT be elided after a escapes through ffi_observe: {:?}",
        f_neg.proofs
    );
    assert!(
        f_neg.site_id_by_inst.contains_key(&(store_blk, store_idx)),
        "a.next = b must retain its runtime SSCC barrier site_id"
    );

    // Resolve `a`'s allocation instruction definition site (stripping Copy aliases)
    // for forging FreshDisjoint.
    let LowOperandKind::Value(mut rx_root) = recv_op.kind else {
        panic!("expected SSA value receiver for a.next = b");
    };
    while let LowValueDefinition::Instruction { block, index } =
        f_neg.values[rx_root as usize].definition
    {
        if let LowOp::Copy(src) = &f_neg.blocks[block as usize].instructions[index].op {
            if let LowOperandKind::Value(src_id) = src.kind {
                rx_root = src_id;
                continue;
            }
        }
        break;
    }
    let LowValueDefinition::Instruction {
        block: alloc_blk,
        index: alloc_idx,
    } = f_neg.values[rx_root as usize].definition
    else {
        panic!(
            "expected instruction definition for receiver v{rx_root}, got {:?}",
            f_neg.values[rx_root as usize].definition
        );
    };
    let alloc_site = LowProofDefinition {
        block: alloc_blk,
        instruction: alloc_idx,
    };

    // Forge (a) FreshDisjoint on `a.next = b` -> MUST be rejected by LowVerifier R4.
    let mut forged_fresh_mod = neg_mod.clone();
    let f_fresh = forged_fresh_mod
        .functions
        .iter_mut()
        .find(|f| f.name == "fresh_store_after_extern")
        .unwrap();
    let err_r4 = f_fresh
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: recv_op.clone(),
                value: val_op.clone(),
                effect_token: eff_in,
                reason: AcyclicWitnessReason::FreshDisjoint {
                    alloc_site,
                    non_alias: MayNotAliasReason::ValueFreshAfterReceiver,
                },
            },
            definition: LowProofDefinition {
                block: store_blk,
                instruction: store_idx,
            },
        }])
        .expect_err("forged FreshDisjoint after extern escape MUST be rejected by R4");
    assert!(
        err_r4.contains("may escape, be retained, or be weak-downgraded before store"),
        "unexpected R4 diagnostic: {err_r4}"
    );
    let next_id_r4 = f_fresh.proofs.len() as u32;
    f_fresh.proofs.push(LowProof {
        id: next_id_r4,
        kind: LowProofKind::AcyclicStoreWitness {
            receiver: recv_op.clone(),
            value: val_op.clone(),
            effect_token: eff_in,
            reason: AcyclicWitnessReason::FreshDisjoint {
                alloc_site,
                non_alias: MayNotAliasReason::ValueFreshAfterReceiver,
            },
        },
        definition: LowProofDefinition {
            block: store_blk,
            instruction: store_idx,
        },
    });
    let err_r4_mod = verify_low_module(&forged_fresh_mod)
        .expect_err("verify_low_module MUST reject forged FreshDisjoint after extern escape");
    assert!(
        err_r4_mod.contains("may escape, be retained, or be weak-downgraded before store"),
        "unexpected verify_low_module R4 diagnostic: {err_r4_mod}"
    );

    // Forge (b) UniqueOwnedDisjoint on `a.next = b` -> MUST be rejected by LowVerifier R5.
    let mut forged_unique_mod = neg_mod;
    let f_unique = forged_unique_mod
        .functions
        .iter_mut()
        .find(|f| f.name == "fresh_store_after_extern")
        .unwrap();
    let err_r5 = f_unique
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: recv_op.clone(),
                value: val_op.clone(),
                effect_token: eff_in,
                reason: AcyclicWitnessReason::UniqueOwnedDisjoint {
                    non_alias: MayNotAliasReason::ValueFreshAfterReceiver,
                },
            },
            definition: LowProofDefinition {
                block: store_blk,
                instruction: store_idx,
            },
        }])
        .expect_err("forged UniqueOwnedDisjoint after extern escape MUST be rejected by R5");
    assert!(
        err_r5.contains("may escape, be retained, or be weak-downgraded before store"),
        "unexpected R5 diagnostic: {err_r5}"
    );
    let next_id_r5 = f_unique.proofs.len() as u32;
    f_unique.proofs.push(LowProof {
        id: next_id_r5,
        kind: LowProofKind::AcyclicStoreWitness {
            receiver: recv_op,
            value: val_op,
            effect_token: eff_in,
            reason: AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::ValueFreshAfterReceiver,
            },
        },
        definition: LowProofDefinition {
            block: store_blk,
            instruction: store_idx,
        },
    });
    let err_r5_mod = verify_low_module(&forged_unique_mod)
        .expect_err("verify_low_module MUST reject forged UniqueOwnedDisjoint after extern escape");
    assert!(
        err_r5_mod.contains("may escape, be retained, or be weak-downgraded before store"),
        "unexpected verify_low_module R5 diagnostic: {err_r5_mod}"
    );

    // Companion check with a direct `Node`-typed `HirExternFunction` (`LowCallee::Direct`).
    let layouts = cyclic_node_layouts();
    let node_ty = TyKind::Class("Node".into());
    let mir_direct_node_extern = MirModule {
        functions: vec![make_fn(
            "escape_typed_node_extern",
            vec![],
            TyKind::Int64,
            vec![
                make_local(0, "a", node_ty.clone()),
                make_local(1, "b", node_ty.clone()),
                make_local(2, "r", TyKind::Int64),
                make_local(3, "t", TyKind::Void),
            ],
            vec![make_blk(
                0,
                vec![
                    obj_alloc_stmt(0, node_ty.clone()),
                    obj_alloc_stmt(1, node_ty.clone()),
                    MirStmt::Assign(
                        2,
                        MirRValue::Call {
                            func: "ffi_observe_node".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    obj_store_stmt(
                        3,
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        ARC_STORE_FLAG_RETAIN_NEW,
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        )],
        externs: vec![HirExternFunction {
            name: "ffi_observe_node".into(),
            params: vec![node_ty],
            return_ty: TyKind::Int64,
        }],
        type_layouts: layouts,
    };
    let low_typed_mod = prepare_low_module(
        &mir_direct_node_extern,
        None,
        None,
        LowPrepareOptions {
            sscc_elision_mode: SsccElisionMode::Full,
            collect_all_witness_sites: false,
            attach_bce_proofs: true,
        },
    )
    .expect("prepare_low_module must succeed for direct Node extern");
    verify_low_module(&low_typed_mod).expect("baseline direct Node extern must verify");

    let f_typed = &low_typed_mod.functions[0];
    let direct_abi = locate_named_call(f_typed, "ffi_observe_node");
    assert_eq!(direct_abi.convention, CallConvention::C);
    assert_eq!(direct_abi.argument_access, vec![ArgumentAccess::Capture]);
    assert_eq!(direct_abi.field_writes, FieldWriteSummary::TOP);
    assert!(
        f_typed.proofs.is_empty(),
        "direct Node extern escape must block all elision proofs, got: {:?}",
        f_typed.proofs
    );
    let (t_idx, t_rx, t_val, t_eff) = f_typed.blocks[0]
        .instructions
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
            ) if name == "talqor_intrinsic_obj_store_ptr" => {
                Some((i, args[0].clone(), args[3].clone(), flow.input))
            }
            _ => None,
        })
        .expect("missing store in escape_typed_node_extern");

    for (label, reason) in [
        (
            "FreshDisjoint",
            AcyclicWitnessReason::FreshDisjoint {
                alloc_site: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
                non_alias: MayNotAliasReason::ValueFreshAfterReceiver,
            },
        ),
        (
            "UniqueOwnedDisjoint",
            AcyclicWitnessReason::UniqueOwnedDisjoint {
                non_alias: MayNotAliasReason::ValueFreshAfterReceiver,
            },
        ),
    ] {
        let mut tampered = f_typed.clone();
        let err = tampered
            .attach_verified_proofs(vec![LowProof {
                id: 0,
                kind: LowProofKind::AcyclicStoreWitness {
                    receiver: t_rx.clone(),
                    value: t_val.clone(),
                    effect_token: t_eff,
                    reason,
                },
                definition: LowProofDefinition {
                    block: 0,
                    instruction: t_idx,
                },
            }])
            .expect_err(&format!(
                "forged {label} on direct Node extern must be rejected"
            ));
        assert!(
            err.contains("may escape, be retained, or be weak-downgraded before store"),
            "forged {label} on direct Node extern unexpected error: {err}"
        );
    }
}

// ============================================================================
// Test 3: Unretained slot borrow across extern call is severed and rejected
//         by LowVerifier R8c (intra-block & cross-block, obj & typed list,
//         both pointer-taking and 0-arg externs, both Direct & Runtime)
// ============================================================================

#[test]
fn ffi_extern_unretained_slot_borrow_across_extern_call_severed_by_r8c() {
    let layouts = parent_child_layouts();
    let hdr = TALQOR_OBJ_HEADER_BYTES as i64;
    let parent_ty = TyKind::Class("Parent".into());
    let child_ty = TyKind::Class("Child".into());
    let list_child_ty = TyKind::list_of(TyKind::nullable(child_ty.clone()));

    let ext_touch_parent = HirExternFunction {
        name: "ffi_touch_parent".into(),
        params: vec![parent_ty.clone()],
        return_ty: TyKind::Int64,
    };
    let ext_touch_list = HirExternFunction {
        name: "ffi_touch_list".into(),
        params: vec![list_child_ty.clone()],
        return_ty: TyKind::Int64,
    };
    let ext_clobber_global = HirExternFunction {
        name: "ffi_clobber_global".into(),
        params: vec![],
        return_ty: TyKind::Int64,
    };

    let make_extern_call = |use_runtime: bool,
                            ext_name: &str,
                            args: Vec<MirOperand>,
                            arg_types: Vec<TyKind>|
     -> MirRValue {
        if use_runtime {
            MirRValue::RuntimeCall {
                func: ext_name.into(),
                args,
                arg_types,
                ret_ty: TyKind::Int64,
            }
        } else {
            MirRValue::Call {
                func: ext_name.into(),
                args,
                ret_ty: TyKind::Int64,
            }
        }
    };

    let lower_with_extern_abi = |func: &MirFunction,
                                 ext_name: &str,
                                 field_writes: FieldWriteSummary|
     -> Result<LowFunction, String> {
        let mid = MidFunction::from_mir(func)?;
        let mut low = LowFunction::from_mid_with_layouts(&mid, &layouts)?;
        {
            let abi = locate_named_call_mut(&mut low, ext_name);
            abi.convention = CallConvention::C;
            abi.field_writes = field_writes;
        }
        low.verify()?;
        Ok(low)
    };

    for use_runtime in [false, true] {
        let kind_label = if use_runtime { "Runtime" } else { "Direct" };

        // -------------------------------------------------------------------
        // 3a. Intra-block object slot borrow (`talqor_intrinsic_mem_load_i64`)
        //     across pointer-taking `extern` call:
        //     - Baseline (uses `child` BEFORE extern, no post-extern use) -> PASS
        //     - Negative (uses `child` AFTER extern, TOP & UNANALYZED) -> R8c Severed
        // -------------------------------------------------------------------
        let intra_obj_baseline = make_fn(
            "r8c_extern_intra_obj_ok",
            vec![parent_ty.clone(), parent_ty.clone()],
            TyKind::Int64,
            vec![
                make_local(0, "parent", parent_ty.clone()),
                make_local(1, "alias", parent_ty.clone()),
                make_local(2, "child", child_ty.clone()),
                make_local(3, "val", TyKind::Int64),
                make_local(4, "ext_r", TyKind::Int64),
            ],
            vec![make_blk(
                0,
                vec![
                    mem_load_ptr_stmt(2, MirOperand::Local(0), hdr),
                    mem_load_ptr_stmt(3, MirOperand::Local(2), hdr),
                    MirStmt::Assign(
                        4,
                        make_extern_call(
                            use_runtime,
                            "ffi_touch_parent",
                            vec![MirOperand::Local(1)],
                            vec![parent_ty.clone()],
                        ),
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(3)),
            )],
        );
        let ok_intra_obj = lower_with_extern_abi(
            &intra_obj_baseline,
            "ffi_touch_parent",
            FieldWriteSummary::TOP,
        )
        .expect("baseline without post-extern use of unretained obj borrow must pass");
        verify_low_module(&make_low_module(
            vec![ok_intra_obj],
            vec![ext_touch_parent.clone()],
            layouts.clone(),
        ))
        .expect("verify_low_module must accept intra-block baseline without post-extern use");

        let intra_obj_bad = make_fn(
            "r8c_extern_intra_obj_bad",
            vec![parent_ty.clone(), parent_ty.clone()],
            TyKind::Int64,
            vec![
                make_local(0, "parent", parent_ty.clone()),
                make_local(1, "alias", parent_ty.clone()),
                make_local(2, "child", child_ty.clone()),
                make_local(3, "ext_r", TyKind::Int64),
                make_local(4, "val", TyKind::Int64),
            ],
            vec![make_blk(
                0,
                vec![
                    mem_load_ptr_stmt(2, MirOperand::Local(0), hdr),
                    MirStmt::Assign(
                        3,
                        make_extern_call(
                            use_runtime,
                            "ffi_touch_parent",
                            vec![MirOperand::Local(1)],
                            vec![parent_ty.clone()],
                        ),
                    ),
                    mem_load_ptr_stmt(4, MirOperand::Local(2), hdr),
                ],
                MirTerminator::Return(MirOperand::Local(4)),
            )],
        );
        for (fw_label, fw) in [
            ("TOP", FieldWriteSummary::TOP),
            ("UNANALYZED", FieldWriteSummary::UNANALYZED),
        ] {
            let err = lower_with_extern_abi(&intra_obj_bad, "ffi_touch_parent", fw)
                .expect_err(&format!(
                    "intra-block obj borrow after {kind_label} extern ({fw_label}) must fail R8c"
                ));
            assert!(
                err.contains("R8c") && err.contains("overwritten/severed"),
                "intra-block obj ({kind_label}/{fw_label}) unexpected R8c error: {err}"
            );
        }

        // -------------------------------------------------------------------
        // 3b. Cross-block CFG object slot borrow across conditional `extern` call
        //     (`bb0 -> bb1(extern) -> bb2(use)`):
        //     - Baseline (retains `child` in bb0 before branch) -> PASS
        //     - Negative (unretained `child` used in bb2 after bb1 extern) -> R8c Severed
        // -------------------------------------------------------------------
        let cross_obj_baseline = make_fn(
            "r8c_extern_cross_obj_ok",
            vec![parent_ty.clone(), parent_ty.clone(), TyKind::Bool],
            TyKind::Int64,
            vec![
                make_local(0, "parent", parent_ty.clone()),
                make_local(1, "alias", parent_ty.clone()),
                make_local(2, "cond", TyKind::Bool),
                make_local(3, "child", child_ty.clone()),
                make_local(4, "t_ret", TyKind::Void),
                make_local(5, "ext_r", TyKind::Int64),
                make_local(6, "val", TyKind::Int64),
            ],
            vec![
                make_blk(
                    0,
                    vec![
                        mem_load_ptr_stmt(3, MirOperand::Local(0), hdr),
                        MirStmt::Assign(
                            4,
                            MirRValue::RuntimeCall {
                                func: "talqor_arc_retain".into(),
                                args: vec![
                                    MirOperand::ConstInt(TAG_OBJECT),
                                    MirOperand::Local(3),
                                ],
                                arg_types: vec![TyKind::Int64, child_ty.clone()],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(2),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                make_blk(
                    1,
                    vec![MirStmt::Assign(
                        5,
                        make_extern_call(
                            use_runtime,
                            "ffi_touch_parent",
                            vec![MirOperand::Local(1)],
                            vec![parent_ty.clone()],
                        ),
                    )],
                    MirTerminator::Goto(2),
                ),
                make_blk(
                    2,
                    vec![mem_load_ptr_stmt(6, MirOperand::Local(3), hdr)],
                    MirTerminator::Return(MirOperand::Local(6)),
                ),
            ],
        );
        let ok_cross_obj = lower_with_extern_abi(
            &cross_obj_baseline,
            "ffi_touch_parent",
            FieldWriteSummary::TOP,
        )
        .expect("cross-block retained borrow across extern call must pass R8c");
        verify_low_module(&make_low_module(
            vec![ok_cross_obj],
            vec![ext_touch_parent.clone()],
            layouts.clone(),
        ))
        .expect("verify_low_module must accept cross-block retained baseline");

        let cross_obj_bad = make_fn(
            "r8c_extern_cross_obj_bad",
            vec![parent_ty.clone(), parent_ty.clone(), TyKind::Bool],
            TyKind::Int64,
            vec![
                make_local(0, "parent", parent_ty.clone()),
                make_local(1, "alias", parent_ty.clone()),
                make_local(2, "cond", TyKind::Bool),
                make_local(3, "child", child_ty.clone()),
                make_local(4, "ext_r", TyKind::Int64),
                make_local(5, "val", TyKind::Int64),
            ],
            vec![
                make_blk(
                    0,
                    vec![mem_load_ptr_stmt(3, MirOperand::Local(0), hdr)],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(2),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                make_blk(
                    1,
                    vec![MirStmt::Assign(
                        4,
                        make_extern_call(
                            use_runtime,
                            "ffi_touch_parent",
                            vec![MirOperand::Local(1)],
                            vec![parent_ty.clone()],
                        ),
                    )],
                    MirTerminator::Goto(2),
                ),
                make_blk(
                    2,
                    vec![mem_load_ptr_stmt(5, MirOperand::Local(3), hdr)],
                    MirTerminator::Return(MirOperand::Local(5)),
                ),
            ],
        );
        let err_cross_obj =
            lower_with_extern_abi(&cross_obj_bad, "ffi_touch_parent", FieldWriteSummary::TOP)
                .expect_err(&format!(
                    "cross-block obj borrow after {kind_label} extern must fail R8c"
                ));
        assert!(
            err_cross_obj.contains("R8c") && err_cross_obj.contains("overwritten/severed"),
            "cross-block obj ({kind_label}) unexpected R8c error: {err_cross_obj}"
        );

        // -------------------------------------------------------------------
        // 3c. 0-arg `extern "C" fn ffi_clobber_global() -> int` (may mutate
        //     previously-escaped objects through C globals):
        //     - Baseline (no post-extern unretained use) -> PASS
        //     - Negative (intra-block & cross-block post-extern use) -> R8c Severed
        // -------------------------------------------------------------------
        let zero_arg_ok = make_fn(
            "r8c_extern_zero_arg_ok",
            vec![parent_ty.clone()],
            TyKind::Int64,
            vec![
                make_local(0, "parent", parent_ty.clone()),
                make_local(1, "child", child_ty.clone()),
                make_local(2, "val", TyKind::Int64),
                make_local(3, "ext_r", TyKind::Int64),
            ],
            vec![make_blk(
                0,
                vec![
                    mem_load_ptr_stmt(1, MirOperand::Local(0), hdr),
                    mem_load_ptr_stmt(2, MirOperand::Local(1), hdr),
                    MirStmt::Assign(
                        3,
                        make_extern_call(use_runtime, "ffi_clobber_global", vec![], vec![]),
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let ok_zero_arg =
            lower_with_extern_abi(&zero_arg_ok, "ffi_clobber_global", FieldWriteSummary::TOP)
                .expect("0-arg extern baseline without post-extern borrow use must pass");
        verify_low_module(&make_low_module(
            vec![ok_zero_arg],
            vec![ext_clobber_global.clone()],
            layouts.clone(),
        ))
        .expect("verify_low_module must accept 0-arg extern baseline");

        let zero_arg_intra_bad = make_fn(
            "r8c_extern_zero_arg_intra_bad",
            vec![parent_ty.clone()],
            TyKind::Int64,
            vec![
                make_local(0, "parent", parent_ty.clone()),
                make_local(1, "child", child_ty.clone()),
                make_local(2, "ext_r", TyKind::Int64),
                make_local(3, "val", TyKind::Int64),
            ],
            vec![make_blk(
                0,
                vec![
                    mem_load_ptr_stmt(1, MirOperand::Local(0), hdr),
                    MirStmt::Assign(
                        2,
                        make_extern_call(use_runtime, "ffi_clobber_global", vec![], vec![]),
                    ),
                    mem_load_ptr_stmt(3, MirOperand::Local(1), hdr),
                ],
                MirTerminator::Return(MirOperand::Local(3)),
            )],
        );
        let err_zero_intra = lower_with_extern_abi(
            &zero_arg_intra_bad,
            "ffi_clobber_global",
            FieldWriteSummary::TOP,
        )
        .expect_err(&format!(
            "intra-block obj borrow after 0-arg {kind_label} extern must fail R8c"
        ));
        assert!(
            err_zero_intra.contains("R8c") && err_zero_intra.contains("overwritten/severed"),
            "0-arg intra ({kind_label}) unexpected R8c error: {err_zero_intra}"
        );

        let zero_arg_cross_bad = make_fn(
            "r8c_extern_zero_arg_cross_bad",
            vec![parent_ty.clone(), TyKind::Bool],
            TyKind::Int64,
            vec![
                make_local(0, "parent", parent_ty.clone()),
                make_local(1, "cond", TyKind::Bool),
                make_local(2, "child", child_ty.clone()),
                make_local(3, "ext_r", TyKind::Int64),
                make_local(4, "val", TyKind::Int64),
            ],
            vec![
                make_blk(
                    0,
                    vec![mem_load_ptr_stmt(2, MirOperand::Local(0), hdr)],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(1),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                make_blk(
                    1,
                    vec![MirStmt::Assign(
                        3,
                        make_extern_call(use_runtime, "ffi_clobber_global", vec![], vec![]),
                    )],
                    MirTerminator::Goto(2),
                ),
                make_blk(
                    2,
                    vec![mem_load_ptr_stmt(4, MirOperand::Local(2), hdr)],
                    MirTerminator::Return(MirOperand::Local(4)),
                ),
            ],
        );
        let err_zero_cross = lower_with_extern_abi(
            &zero_arg_cross_bad,
            "ffi_clobber_global",
            FieldWriteSummary::TOP,
        )
        .expect_err(&format!(
            "cross-block obj borrow after 0-arg {kind_label} extern must fail R8c"
        ));
        assert!(
            err_zero_cross.contains("R8c") && err_zero_cross.contains("overwritten/severed"),
            "0-arg cross ({kind_label}) unexpected R8c error: {err_zero_cross}"
        );

        // -------------------------------------------------------------------
        // 3d. Typed list slot borrow (`talqor_intrinsic_typed_list_load_i64`)
        //     across `extern` call (intra-block & cross-block):
        //     - Baseline (no post-extern use of unretained list element) -> PASS
        //     - Negative intra-block & cross-block -> R8c Severed
        // -------------------------------------------------------------------
        let intra_list_baseline = make_fn(
            "r8c_extern_intra_list_ok",
            vec![list_child_ty.clone(), list_child_ty.clone()],
            TyKind::Int64,
            vec![
                make_local(0, "xs", list_child_ty.clone()),
                make_local(1, "xs_alias", list_child_ty.clone()),
                make_local(2, "elem", child_ty.clone()),
                make_local(3, "val", TyKind::Int64),
                make_local(4, "ext_r", TyKind::Int64),
            ],
            vec![make_blk(
                0,
                vec![
                    typed_list_load_ptr_stmt(2, MirOperand::Local(0), 0),
                    mem_load_ptr_stmt(3, MirOperand::Local(2), hdr),
                    MirStmt::Assign(
                        4,
                        make_extern_call(
                            use_runtime,
                            "ffi_touch_list",
                            vec![MirOperand::Local(1)],
                            vec![list_child_ty.clone()],
                        ),
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(3)),
            )],
        );
        let ok_intra_list =
            lower_with_extern_abi(&intra_list_baseline, "ffi_touch_list", FieldWriteSummary::TOP)
                .expect("baseline without post-extern use of typed list borrow must pass");
        verify_low_module(&make_low_module(
            vec![ok_intra_list],
            vec![ext_touch_list.clone()],
            layouts.clone(),
        ))
        .expect("verify_low_module must accept typed list baseline");

        let intra_list_bad = make_fn(
            "r8c_extern_intra_list_bad",
            vec![list_child_ty.clone(), list_child_ty.clone()],
            TyKind::Int64,
            vec![
                make_local(0, "xs", list_child_ty.clone()),
                make_local(1, "xs_alias", list_child_ty.clone()),
                make_local(2, "elem", child_ty.clone()),
                make_local(3, "ext_r", TyKind::Int64),
                make_local(4, "val", TyKind::Int64),
            ],
            vec![make_blk(
                0,
                vec![
                    typed_list_load_ptr_stmt(2, MirOperand::Local(0), 0),
                    MirStmt::Assign(
                        3,
                        make_extern_call(
                            use_runtime,
                            "ffi_touch_list",
                            vec![MirOperand::Local(1)],
                            vec![list_child_ty.clone()],
                        ),
                    ),
                    mem_load_ptr_stmt(4, MirOperand::Local(2), hdr),
                ],
                MirTerminator::Return(MirOperand::Local(4)),
            )],
        );
        let err_intra_list =
            lower_with_extern_abi(&intra_list_bad, "ffi_touch_list", FieldWriteSummary::TOP)
                .expect_err(&format!(
                    "intra-block typed list borrow after {kind_label} extern must fail R8c"
                ));
        assert!(
            err_intra_list.contains("R8c") && err_intra_list.contains("overwritten/severed"),
            "intra-block list ({kind_label}) unexpected R8c error: {err_intra_list}"
        );

        let cross_list_bad = make_fn(
            "r8c_extern_cross_list_bad",
            vec![list_child_ty.clone(), list_child_ty.clone(), TyKind::Bool],
            TyKind::Int64,
            vec![
                make_local(0, "xs", list_child_ty.clone()),
                make_local(1, "xs_alias", list_child_ty.clone()),
                make_local(2, "cond", TyKind::Bool),
                make_local(3, "elem", child_ty.clone()),
                make_local(4, "ext_r", TyKind::Int64),
                make_local(5, "val", TyKind::Int64),
            ],
            vec![
                make_blk(
                    0,
                    vec![typed_list_load_ptr_stmt(3, MirOperand::Local(0), 0)],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(2),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                make_blk(
                    1,
                    vec![MirStmt::Assign(
                        4,
                        make_extern_call(
                            use_runtime,
                            "ffi_touch_list",
                            vec![MirOperand::Local(1)],
                            vec![list_child_ty.clone()],
                        ),
                    )],
                    MirTerminator::Goto(2),
                ),
                make_blk(
                    2,
                    vec![mem_load_ptr_stmt(5, MirOperand::Local(3), hdr)],
                    MirTerminator::Return(MirOperand::Local(5)),
                ),
            ],
        );
        let err_cross_list =
            lower_with_extern_abi(&cross_list_bad, "ffi_touch_list", FieldWriteSummary::TOP)
                .expect_err(&format!(
                    "cross-block typed list borrow after {kind_label} extern must fail R8c"
                ));
        assert!(
            err_cross_list.contains("R8c") && err_cross_list.contains("overwritten/severed"),
            "cross-block list ({kind_label}) unexpected R8c error: {err_cross_list}"
        );
    }

    // -----------------------------------------------------------------------
    // 3e. End-to-end Talqor pipeline: field borrow across `extern "C"` call
    //     preserves retaining `talqor_intrinsic_obj_load_ptr` (never unsafely
    //     downgraded by T5 to unretained `talqor_intrinsic_mem_load_i64`).
    // -----------------------------------------------------------------------
    let e2e_source = r#"
extern "C" fn ffi_touch_any(x: any) -> int

class Child {
    val: int = 0
    fn _init(v: int) {
        self.val = v
    }
}

class Parent {
    child: Child? = none
    fn _init(c: Child?) {
        self.child = c
    }
}

fn borrow_across_extern(p: Parent, do_ffi: bool) -> int {
    let c: Child? = p.child
    if do_ffi {
        let _ = ffi_touch_any(p)
    }
    if c != none {
        return c.val
    }
    return -1
}
"#;
    let (e2e_mod, _, _) = lower_source_and_verify(e2e_source, SsccElisionMode::Full);
    let f_e2e = e2e_mod
        .functions
        .iter()
        .find(|f| f.name == "borrow_across_extern")
        .expect("missing borrow_across_extern");
    let has_retaining_load = f_e2e.blocks.iter().any(|blk| {
        blk.instructions.iter().any(|inst| {
            matches!(
                &inst.op,
                LowOp::Call {
                    callee: LowCallee::Runtime(name),
                    ..
                } if name == "talqor_intrinsic_obj_load_ptr"
            )
        })
    });
    assert!(
        has_retaining_load,
        "O2 pipeline must preserve retaining talqor_intrinsic_obj_load_ptr across extern call"
    );
    let e2e_abi = locate_named_call(f_e2e, "ffi_touch_any");
    assert_eq!(e2e_abi.convention, CallConvention::C);
    assert_eq!(e2e_abi.argument_access, vec![ArgumentAccess::Capture]);
    assert!(!e2e_abi.returns_fresh);
    assert_eq!(e2e_abi.field_writes, FieldWriteSummary::TOP);
}
