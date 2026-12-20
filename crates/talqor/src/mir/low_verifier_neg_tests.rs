//! Phase 5A Deliverable 3: adversarial negative rejection tests for `LowVerifier`
//! and `verify_low_module` across Threat Classes A, B, and C.

use super::*;
use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::mid::MidFunction;
use crate::mir::{
    MirBlock, MirFieldLayout, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt,
    MirTerminator, MirVtableSlot,
};

fn local(id: LocalId, name: &str, ty: TyKind) -> MirLocal {
    MirLocal {
        id,
        name: name.into(),
        ty,
    }
}

fn mir_fn(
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

fn mir_blk(id: BlockId, stmts: Vec<MirStmt>, terminator: MirTerminator) -> MirBlock {
    MirBlock {
        id,
        stmts,
        terminator: Some(terminator),
    }
}

fn lower_mir(func: &MirFunction, layouts: &BTreeMap<String, MirTypeLayout>) -> LowFunction {
    let mid = MidFunction::from_mir(func).expect("valid MidMIR");
    LowFunction::from_mid_with_layouts(&mid, layouts).expect("valid baseline LowMIR")
}

fn node_ty() -> TyKind {
    TyKind::Class("Node".into())
}

fn obj_store_stmt(dst: LocalId, receiver: MirOperand, val: MirOperand, flags: i64) -> MirStmt {
    let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64;
    MirStmt::Assign(
        dst,
        MirRValue::RuntimeCall {
            func: "talqor_intrinsic_obj_store_ptr".into(),
            args: vec![
                receiver,
                MirOperand::ConstInt(hdr),
                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                val,
                MirOperand::ConstInt(flags),
                MirOperand::ConstInt(0),
            ],
            arg_types: vec![TyKind::Int64; 6],
            ret_ty: TyKind::Void,
        },
    )
}

fn obj_load_stmt(dst: LocalId, obj: MirOperand, ret_ty: TyKind) -> MirStmt {
    let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES as i64;
    MirStmt::Assign(
        dst,
        MirRValue::RuntimeCall {
            func: "talqor_intrinsic_obj_load_ptr".into(),
            args: vec![
                obj,
                MirOperand::ConstInt(hdr),
                MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                MirOperand::ConstInt(0),
            ],
            arg_types: vec![TyKind::Int64; 4],
            ret_ty,
        },
    )
}

fn obj_alloc_stmt(dst: LocalId, _type_id: i64, ty: TyKind) -> MirStmt {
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

fn cyclic_node_layouts() -> BTreeMap<String, MirTypeLayout> {
    let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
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
            flags: crate::runtime::META_MAY_CYCLE,
            slot_tags: vec![crate::runtime::TAG_OBJECT],
            fields: vec![MirFieldLayout {
                name: "next".into(),
                ty: TyKind::nullable(node_ty()),
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: hdr as i64,
                storage: MirFieldStorageKind::ArcPtr {
                    tag: crate::runtime::TAG_OBJECT,
                },
            }],
        },
    );
    layouts.insert(
        "Leaf".into(),
        MirTypeLayout {
            super_class: None,
            vtable_slots: Vec::new(),
            name: "Leaf".into(),
            type_id: 2,
            is_structure: false,
            header_bytes: hdr,
            num_slots: 1,
            byte_size: hdr + 8,
            flags: crate::runtime::META_NO_ARC_SLOTS,
            slot_tags: vec![crate::runtime::TAG_INT],
            fields: vec![MirFieldLayout {
                name: "x".into(),
                ty: TyKind::Int64,
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: hdr as i64,
                storage: MirFieldStorageKind::ScalarI64,
            }],
        },
    );
    layouts
}

fn base_sub_poly_cycle_layouts(with_vtable: bool) -> BTreeMap<String, MirTypeLayout> {
    let hdr = crate::runtime::TALQOR_OBJ_HEADER_BYTES;
    let sub_ty = TyKind::Class("Sub".into());
    let base_vtable = if with_vtable {
        vec![MirVtableSlot {
            slot_idx: 0,
            method_name: "make".into(),
            target_func: "Base_make".into(),
            declaring_class: "Base".into(),
        }]
    } else {
        Vec::new()
    };
    let sub_vtable = if with_vtable {
        vec![MirVtableSlot {
            slot_idx: 0,
            method_name: "make".into(),
            target_func: "Sub_make".into(),
            declaring_class: "Base".into(),
        }]
    } else {
        Vec::new()
    };
    let mut layouts = BTreeMap::new();
    layouts.insert(
        "Base".into(),
        MirTypeLayout {
            super_class: None,
            vtable_slots: base_vtable,
            name: "Base".into(),
            type_id: 10,
            is_structure: false,
            header_bytes: hdr,
            num_slots: 1,
            byte_size: hdr + 8,
            // Under one-way `(v_Base, v_Sub)` edges, `Base` reaches `Sub` without `Sub` reaching
            // `Base`, so `Base` itself is acyclic while `Sub` is cyclic.
            flags: 0,
            slot_tags: vec![crate::runtime::TAG_OBJECT],
            fields: vec![MirFieldLayout {
                name: "next".into(),
                ty: TyKind::nullable(sub_ty.clone()),
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: hdr as i64,
                storage: MirFieldStorageKind::ArcPtr {
                    tag: crate::runtime::TAG_OBJECT,
                },
            }],
        },
    );
    layouts.insert(
        "Sub".into(),
        MirTypeLayout {
            super_class: Some("Base".into()),
            vtable_slots: sub_vtable,
            name: "Sub".into(),
            type_id: 11,
            is_structure: false,
            header_bytes: hdr,
            num_slots: 1,
            byte_size: hdr + 8,
            flags: crate::runtime::META_MAY_CYCLE,
            slot_tags: vec![crate::runtime::TAG_OBJECT],
            fields: vec![MirFieldLayout {
                name: "next".into(),
                ty: TyKind::nullable(sub_ty),
                field_idx: 0,
                slot_offset: 0,
                num_slots: 1,
                byte_offset: hdr as i64,
                storage: MirFieldStorageKind::ArcPtr {
                    tag: crate::runtime::TAG_OBJECT,
                },
            }],
        },
    );
    layouts
}

fn attach_witness(
    low: &mut LowFunction,
    block: BlockId,
    instruction: usize,
    reason: AcyclicWitnessReason,
) -> Result<(), String> {
    let inst = &low.blocks[block as usize].instructions[instruction];
    let (receiver, value) = match &inst.op {
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } if name == "talqor_intrinsic_obj_store_ptr"
            || name == "talqor_intrinsic_typed_list_store_ptr"
            || name == "talqor_list_set"
            || name == "talqor_tuple_set"
            || name == "talqor_task_set_local_ptr"
            || name == "talqor_dict_set" =>
        {
            (args[0].clone(), args[3].clone())
        }
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } if name == "talqor_list_fill_dynamic" => (
            LowOperand {
                ty: inst.ty,
                kind: LowOperandKind::Value(inst.result),
            },
            args[1].clone(),
        ),
        LowOp::Call {
            callee: LowCallee::Runtime(name),
            args,
            ..
        } if name == "talqor_obj_set_tag" => (args[0].clone(), args[2].clone()),
        other => panic!("unexpected store instruction for witness helper: {other:?}"),
    };
    let effect_token = inst.effect_flow.expect("effectful store").input;
    low.attach_verified_proofs(vec![LowProof {
        id: 0,
        kind: LowProofKind::AcyclicStoreWitness {
            receiver,
            value,
            effect_token,
            reason,
        },
        definition: LowProofDefinition { block, instruction },
    }])
}

fn find_store_idx(low: &LowFunction, block: BlockId, callee_name: &str) -> usize {
    low.blocks[block as usize]
        .instructions
        .iter()
        .position(|inst| {
            matches!(
                &inst.op,
                LowOp::Call {
                    callee: LowCallee::Runtime(name),
                    ..
                } if name == callee_name
            )
        })
        .expect("store instruction present")
}

fn make_low_module(
    functions: Vec<LowFunction>,
    type_layouts: BTreeMap<String, MirTypeLayout>,
) -> LowModule {
    LowModule {
        functions,
        externs: Vec::new(),
        type_layouts,
        call_abis: ModuleCallAbiMap::new(),
        witness_sites: Vec::new(),
        sscc_compile_stats: SsccCompileStats::ZERO,
    }
}

// ============================================================================
// Class A — Forged `AcyclicStoreWitness`
// ============================================================================

#[test]
fn class_a_rejects_diff_scc_same_cyclic_scc() {
    let layouts = cyclic_node_layouts();
    let sccs = compute_type_sccs(&layouts);
    let (node_scc, node_cyc) = sccs.scc_of_class("Node");
    assert!(node_cyc);

    let mir = mir_fn(
        "same_cyclic_scc",
        vec![node_ty(), node_ty()],
        TyKind::Void,
        vec![
            local(0, "a", node_ty()),
            local(1, "b", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![obj_store_stmt(2, MirOperand::Local(0), MirOperand::Local(1), 1)],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low = lower_mir(&mir, &layouts);
    let idx = find_store_idx(&low, 0, "talqor_intrinsic_obj_store_ptr");
    let err = attach_witness(
        &mut low,
        0,
        idx,
        AcyclicWitnessReason::DiffScc {
            receiver_scc: node_scc,
            value_scc: node_scc,
            receiver_cyclic: true,
            value_cyclic: true,
        },
    )
    .expect_err("DiffScc on same cyclic SCC must be rejected");
    assert!(err.contains("same SCC"), "unexpected err: {err}");
}

#[test]
fn class_a_rejects_diff_scc_universal_scc_types() {
    let layouts = cyclic_node_layouts();
    let sccs = compute_type_sccs(&layouts);
    let (leaf_scc, _) = sccs.scc_of_class("Leaf");
    let open_cases = [
        ("any_val", TyKind::Any, LowType::I64),
        ("object_val", TyKind::Object, LowType::Pointer(LowPointerKind::Object)),
        (
            "list_any_val",
            TyKind::List(Box::new(TyKind::Any)),
            LowType::Pointer(LowPointerKind::List),
        ),
    ];
    for (name, val_ty, _low_ty) in open_cases {
        let mir = mir_fn(
            name,
            vec![TyKind::Class("Leaf".into()), val_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "rx", TyKind::Class("Leaf".into())),
                local(1, "v", val_ty.clone()),
                local(2, "t", TyKind::Void),
            ],
            vec![mir_blk(
                0,
                vec![obj_store_stmt(
                    2,
                    MirOperand::Local(0),
                    MirOperand::Local(1),
                    1,
                )],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut low = lower_mir(&mir, &layouts);
        let idx = find_store_idx(&low, 0, "talqor_intrinsic_obj_store_ptr");

        // Attempt 1: forge non-universal SCC metadata on open value.
        let err_forged = attach_witness(
            &mut low,
            0,
            idx,
            AcyclicWitnessReason::DiffScc {
                receiver_scc: leaf_scc,
                value_scc: leaf_scc + 9,
                receiver_cyclic: false,
                value_cyclic: false,
            },
        )
        .expect_err("forged non-universal SCC on open type must fail");
        assert!(
            err_forged.contains("universal cyclic SCC"),
            "case {name}: {err_forged}"
        );

        // Attempt 2: honest universal SCC metadata must still be rejected for DiffScc.
        let err_univ = attach_witness(
            &mut low,
            0,
            idx,
            AcyclicWitnessReason::DiffScc {
                receiver_scc: leaf_scc,
                value_scc: SCC_ID_UNIVERSAL,
                receiver_cyclic: false,
                value_cyclic: true,
            },
        )
        .expect_err("DiffScc with SCC_ID_UNIVERSAL must fail");
        assert!(
            err_univ.contains("universal SCC operand"),
            "case {name}: {err_univ}"
        );
    }
}

#[test]
fn class_a_rejects_diff_scc_falsified_metadata() {
    let layouts = cyclic_node_layouts();
    let sccs = compute_type_sccs(&layouts);
    let (node_scc, _) = sccs.scc_of_class("Node");
    let (leaf_scc, _) = sccs.scc_of_class("Leaf");
    let mir = mir_fn(
        "falsified_scc",
        vec![node_ty(), node_ty()],
        TyKind::Void,
        vec![
            local(0, "a", node_ty()),
            local(1, "b", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![obj_store_stmt(2, MirOperand::Local(0), MirOperand::Local(1), 1)],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low = lower_mir(&mir, &layouts);
    let idx = find_store_idx(&low, 0, "talqor_intrinsic_obj_store_ptr");

    // Falsify both scc_id and cyclic bit.
    let err = attach_witness(
        &mut low,
        0,
        idx,
        AcyclicWitnessReason::DiffScc {
            receiver_scc: node_scc,
            value_scc: leaf_scc,
            receiver_cyclic: true,
            value_cyclic: false,
        },
    )
    .expect_err("falsified SCC metadata disagreeing with recomputed TypeSccGraph must fail");
    assert!(
        err.contains("recomputed Tarjan SCCs"),
        "unexpected err: {err}"
    );
}

#[test]
fn class_a_rejects_diff_scc_single_inheritance_polymorphic_cycle() {
    let layouts = base_sub_poly_cycle_layouts(false);
    let sccs = compute_type_sccs(&layouts);
    let (base_scc, base_cyc) = sccs.scc_of_class("Base");
    let (sub_scc, sub_cyc) = sccs.scc_of_class("Sub");
    assert!(!base_cyc && sub_cyc && base_scc != sub_scc);

    let base_ty = TyKind::Class("Base".into());
    let sub_ty = TyKind::Class("Sub".into());
    let mir = mir_fn(
        "poly_cycle",
        vec![base_ty.clone(), sub_ty.clone()],
        TyKind::Void,
        vec![
            local(0, "a", base_ty),
            local(1, "b", sub_ty),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![obj_store_stmt(
                2,
                MirOperand::Local(0),
                MirOperand::Local(1),
                1,
            )],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low = lower_mir(&mir, &layouts);
    let idx = find_store_idx(&low, 0, "talqor_intrinsic_obj_store_ptr");
    let err = attach_witness(
        &mut low,
        0,
        idx,
        AcyclicWitnessReason::DiffScc {
            receiver_scc: base_scc,
            value_scc: sub_scc,
            receiver_cyclic: base_cyc,
            value_cyclic: sub_cyc,
        },
    )
    .expect_err("subtype-polymorphic cycle closure a: Base, b: Sub must fail DiffScc");
    assert!(
        err.contains("subtype of receiver shares"),
        "unexpected err: {err}"
    );
}

#[test]
fn class_a_rejects_leaf_val_on_cycle_capable_class_and_erased_i64() {
    let layouts = cyclic_node_layouts();

    // Case 1: cycle-capable class pointer.
    let mir_cls = mir_fn(
        "leaf_on_node",
        vec![node_ty(), node_ty()],
        TyKind::Void,
        vec![
            local(0, "a", node_ty()),
            local(1, "b", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![obj_store_stmt(2, MirOperand::Local(0), MirOperand::Local(1), 1)],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_cls = lower_mir(&mir_cls, &layouts);
    let idx = find_store_idx(&low_cls, 0, "talqor_intrinsic_obj_store_ptr");
    let err_cls = attach_witness(&mut low_cls, 0, idx, AcyclicWitnessReason::LeafVal)
        .expect_err("LeafVal on cyclic Node pointer must fail");
    assert!(err_cls.contains("not a verified leaf"), "err: {err_cls}");

    // Case 2: erased LowType::I64 payload in dict_set.
    let mir_dict = mir_fn(
        "leaf_on_dict_i64",
        vec![TyKind::Dict, TyKind::String, TyKind::Int64],
        TyKind::Void,
        vec![
            local(0, "d", TyKind::Dict),
            local(1, "k", TyKind::String),
            local(2, "v", TyKind::Int64),
            local(3, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                3,
                MirRValue::RuntimeCall {
                    func: "talqor_dict_set".into(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(2),
                    ],
                    arg_types: vec![TyKind::Dict, TyKind::String, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_dict = lower_mir(&mir_dict, &layouts);
    let didx = find_store_idx(&low_dict, 0, "talqor_dict_set");
    let err_dict = attach_witness(&mut low_dict, 0, didx, AcyclicWitnessReason::LeafVal)
        .expect_err("LeafVal on erased i64 dict payload must fail");
    assert!(
        err_dict.contains("erased i64 payload"),
        "err: {err_dict}"
    );

    // Case 3: erased LowType::I64 payload in talqor_list_fill_dynamic.
    let mir_fill = mir_fn(
        "leaf_on_fill_dyn",
        vec![TyKind::Int64],
        TyKind::List(Box::new(TyKind::Any)),
        vec![
            local(0, "v", TyKind::Int64),
            local(1, "lst", TyKind::List(Box::new(TyKind::Any))),
        ],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_list_fill_dynamic".into(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(0),
                        MirOperand::ConstInt(4),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::List(Box::new(TyKind::Any)),
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        )],
    );
    let mut low_fill = lower_mir(&mir_fill, &layouts);
    let fidx = find_store_idx(&low_fill, 0, "talqor_list_fill_dynamic");
    let err_fill = attach_witness(&mut low_fill, 0, fidx, AcyclicWitnessReason::LeafVal)
        .expect_err("LeafVal on erased i64 list_fill_dynamic payload must fail");
    assert!(
        err_fill.contains("erased i64 payload"),
        "err: {err_fill}"
    );

    // Case 4: split tag-commit setter with cycle-capable TAG_OBJECT.
    let mir_tag = mir_fn(
        "leaf_on_obj_set_tag",
        vec![node_ty()],
        TyKind::Void,
        vec![local(0, "o", node_ty()), local(1, "t", TyKind::Void)],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_obj_set_tag".into(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                    ],
                    arg_types: vec![node_ty(), TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_tag = lower_mir(&mir_tag, &layouts);
    let tidx = find_store_idx(&low_tag, 0, "talqor_obj_set_tag");
    let err_tag = attach_witness(&mut low_tag, 0, tidx, AcyclicWitnessReason::LeafVal)
        .expect_err("LeafVal on talqor_obj_set_tag with TAG_OBJECT must fail");
    assert!(
        err_tag.contains("non-cycle leaf tag constant"),
        "err: {err_tag}"
    );
}

#[test]
fn class_a_rejects_fresh_and_unique_on_borrowed_param_receiver() {
    let layouts = cyclic_node_layouts();
    let mir = mir_fn(
        "borrowed_rx",
        vec![node_ty(), node_ty()],
        TyKind::Void,
        vec![
            local(0, "rx", node_ty()),
            local(1, "val", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![obj_store_stmt(2, MirOperand::Local(0), MirOperand::Local(1), 1)],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low = lower_mir(&mir, &layouts);
    let idx = find_store_idx(&low, 0, "talqor_intrinsic_obj_store_ptr");

    let err_fresh = attach_witness(
        &mut low,
        0,
        idx,
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
            non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
        },
    )
    .expect_err("FreshDisjoint on Borrowed param receiver must fail Guardrail A");
    assert!(
        err_fresh.contains("does not define receiver"),
        "err: {err_fresh}"
    );

    let err_uniq = attach_witness(
        &mut low,
        0,
        idx,
        AcyclicWitnessReason::UniqueOwnedDisjoint {
            non_alias: MayNotAliasReason::NullOrDisjointTypes,
        },
    )
    .expect_err("UniqueOwnedDisjoint on Borrowed param receiver must fail Guardrail A");
    assert!(
        err_uniq.contains("rejects Some(Borrowed)"),
        "err: {err_uniq}"
    );
}

#[test]
fn class_a_rejects_fresh_receiver_after_escape_retain_weak_and_capture() {
    let layouts = cyclic_node_layouts();
    let cases: Vec<(&str, MirStmt, Option<ArgumentAccess>)> = vec![
        (
            "heap_escape",
            obj_store_stmt(3, MirOperand::Local(0), MirOperand::Local(1), 1),
            None,
        ),
        (
            "arc_retain",
            MirStmt::Assign(
                3,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_retain".into(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(1),
                    ],
                    arg_types: vec![TyKind::Int64, node_ty()],
                    ret_ty: TyKind::Void,
                },
            ),
            None,
        ),
        (
            "weak_downgrade",
            MirStmt::Assign(
                3,
                MirRValue::RuntimeCall {
                    func: "talqor_weak_downgrade".into(),
                    args: vec![MirOperand::Local(1)],
                    arg_types: vec![node_ty()],
                    ret_ty: node_ty(),
                },
            ),
            None,
        ),
        (
            "capture_call",
            MirStmt::Assign(
                3,
                MirRValue::Call {
                    func: "stash".into(),
                    args: vec![MirOperand::Local(1)],
                    ret_ty: TyKind::Void,
                },
            ),
            Some(ArgumentAccess::Capture),
        ),
    ];

    for (name, inter_stmt, override_access) in cases {
        let mir = mir_fn(
            name,
            vec![node_ty()],
            TyKind::Void,
            vec![
                local(0, "other", node_ty()),
                local(1, "rx", node_ty()),
                local(2, "t_store", TyKind::Void),
                local(3, "t_inter", if name == "weak_downgrade" { node_ty() } else { TyKind::Void }),
            ],
            vec![mir_blk(
                0,
                vec![
                    obj_alloc_stmt(1, 1, node_ty()),
                    inter_stmt,
                    obj_store_stmt(2, MirOperand::Local(1), MirOperand::Local(0), 1),
                ],
                MirTerminator::ReturnVoid,
            )],
        );
        let mut low = lower_mir(&mir, &layouts);
        if let Some(access) = override_access {
            if let LowOp::Call { abi, .. } = &mut low.blocks[0].instructions[1].op {
                abi.argument_access = vec![access];
            }
        }
        let err = attach_witness(
            &mut low,
            0,
            2,
            AcyclicWitnessReason::FreshDisjoint {
                alloc_site: LowProofDefinition {
                    block: 0,
                    instruction: 0,
                },
                non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
            },
        )
        .expect_err("FreshDisjoint after escape/retain/weak/capture must fail");
        assert!(
            err.contains("may escape, be retained, or be weak-downgraded"),
            "case {name}: {err}"
        );
    }
}

#[test]
fn class_a_rejects_forged_may_not_alias_reasons() {
    let layouts = cyclic_node_layouts();

    // 1. Self-store `x.f = x`.
    let mir_self = mir_fn(
        "self_store",
        vec![],
        TyKind::Void,
        vec![local(0, "x", node_ty()), local(1, "t", TyKind::Void)],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(0, 1, node_ty()),
                obj_store_stmt(1, MirOperand::Local(0), MirOperand::Local(0), 1),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_self = lower_mir(&mir_self, &layouts);
    let err_self = attach_witness(
        &mut low_self,
        0,
        1,
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
            non_alias: MayNotAliasReason::UniqueReceiverDistinctOwner,
        },
    )
    .expect_err("self-store x.f = x must fail MayNotAlias");
    assert!(
        err_self.contains("self-store or Copy-aliased"),
        "err: {err_self}"
    );

    // 2. Copy alias `b = x; x.f = b`.
    let mir_copy = mir_fn(
        "copy_alias",
        vec![],
        TyKind::Void,
        vec![
            local(0, "x", node_ty()),
            local(1, "b", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(0, 1, node_ty()),
                MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                obj_store_stmt(2, MirOperand::Local(0), MirOperand::Local(1), 1),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_copy = lower_mir(&mir_copy, &layouts);
    let cidx = find_store_idx(&low_copy, 0, "talqor_intrinsic_obj_store_ptr");
    let err_copy = attach_witness(
        &mut low_copy,
        0,
        cidx,
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
            non_alias: MayNotAliasReason::UniqueReceiverDistinctOwner,
        },
    )
    .expect_err("Copy alias b = x; x.f = b must fail MayNotAlias");
    assert!(
        err_copy.contains("self-store or Copy-aliased"),
        "err: {err_copy}"
    );

    // 3. Base vs Sub false NullOrDisjointTypes.
    let poly_layouts = base_sub_poly_cycle_layouts(false);
    let base_ty = TyKind::Class("Base".into());
    let sub_ty = TyKind::Class("Sub".into());
    let mir_bs = mir_fn(
        "base_vs_sub_disjoint",
        vec![sub_ty],
        TyKind::Void,
        vec![
            local(0, "s", TyKind::Class("Sub".into())),
            local(1, "b", base_ty.clone()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(1, 10, base_ty),
                obj_store_stmt(2, MirOperand::Local(1), MirOperand::Local(0), 1),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_bs = lower_mir(&mir_bs, &poly_layouts);
    let err_bs = attach_witness(
        &mut low_bs,
        0,
        1,
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
            non_alias: MayNotAliasReason::NullOrDisjointTypes,
        },
    )
    .expect_err("Base vs Sub must reject NullOrDisjointTypes");
    assert!(
        err_bs.contains("disjoint concrete nominal types"),
        "err: {err_bs}"
    );

    // 4. Borrowed value in UniqueReceiverDistinctOwner.
    let mir_bv = mir_fn(
        "borrowed_val_distinct",
        vec![node_ty()],
        TyKind::Void,
        vec![
            local(0, "borrowed_val", node_ty()),
            local(1, "rx", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(1, 1, node_ty()),
                obj_store_stmt(2, MirOperand::Local(1), MirOperand::Local(0), 1),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_bv = lower_mir(&mir_bv, &layouts);
    let err_bv = attach_witness(
        &mut low_bv,
        0,
        1,
        AcyclicWitnessReason::UniqueOwnedDisjoint {
            non_alias: MayNotAliasReason::UniqueReceiverDistinctOwner,
        },
    )
    .expect_err("Borrowed value in UniqueReceiverDistinctOwner must fail");
    assert!(
        err_bv.contains("rejects non-owning or consumed"),
        "err: {err_bv}"
    );

    // 5. Wrong ReceiverFreshAfterValue dominance order (value allocated AFTER receiver).
    let mir_ord = mir_fn(
        "wrong_order",
        vec![],
        TyKind::Void,
        vec![
            local(0, "rx", node_ty()),
            local(1, "val", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(0, 1, node_ty()),
                obj_alloc_stmt(1, 1, node_ty()),
                obj_store_stmt(2, MirOperand::Local(0), MirOperand::Local(1), 1),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_ord = lower_mir(&mir_ord, &layouts);
    let err_ord = attach_witness(
        &mut low_ord,
        0,
        2,
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
            non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
        },
    )
    .expect_err("value allocated after receiver must fail ReceiverFreshAfterValue");
    assert!(
        err_ord.contains("ordering or freshness check"),
        "err: {err_ord}"
    );
}

// ============================================================================
// Class B — Stale / Mismatched `effect_token` & Non-Dominating Proofs
// ============================================================================

#[test]
fn class_b_rejects_stale_effect_token_from_before_intervening_store() {
    let layouts = cyclic_node_layouts();
    let mir = mir_fn(
        "stale_token",
        vec![node_ty(), node_ty()],
        TyKind::Void,
        vec![
            local(0, "other", node_ty()),
            local(1, "val", node_ty()),
            local(2, "rx", node_ty()),
            local(3, "t1", TyKind::Void),
            local(4, "t2", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(2, 1, node_ty()),
                obj_store_stmt(3, MirOperand::Local(0), MirOperand::Local(1), 1),
                obj_store_stmt(4, MirOperand::Local(2), MirOperand::Local(1), 1),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low = lower_mir(&mir, &layouts);
    let stale_tok = low.blocks[0].instructions[1]
        .effect_flow
        .expect("effectful store 1")
        .input;
    let store2 = &low.blocks[0].instructions[2];
    let cur_tok = store2.effect_flow.expect("effectful store 2").input;
    assert_ne!(stale_tok, cur_tok);
    let (rx_op, val_op) = match &store2.op {
        LowOp::Call { args, .. } => (args[0].clone(), args[3].clone()),
        _ => unreachable!(),
    };
    let err = low
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: rx_op,
                value: val_op,
                effect_token: stale_tok,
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
        }])
        .expect_err("stale effect_token before intervening store must fail");
    assert!(
        err.contains("effect_token") && err.contains("does not match store input effect"),
        "err: {err}"
    );
}

#[test]
fn class_b_rejects_reused_init_witness_across_loop_backedge() {
    let layouts = cyclic_node_layouts();
    let mir = mir_fn(
        "loop_backedge_reuse",
        vec![TyKind::Bool, node_ty()],
        TyKind::Void,
        vec![
            local(0, "cond", TyKind::Bool),
            local(1, "other", node_ty()),
            local(2, "rx", node_ty()),
            local(3, "t_init", TyKind::Void),
            local(4, "t_loop", TyKind::Void),
        ],
        vec![
            mir_blk(
                0,
                vec![
                    obj_alloc_stmt(2, 1, node_ty()),
                    obj_store_stmt(3, MirOperand::Local(2), MirOperand::Local(1), 1),
                ],
                MirTerminator::Goto(1),
            ),
            mir_blk(
                1,
                vec![obj_store_stmt(
                    4,
                    MirOperand::Local(2),
                    MirOperand::Local(1),
                    1,
                )],
                MirTerminator::Branch {
                    cond: MirOperand::Local(0),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            mir_blk(2, vec![], MirTerminator::ReturnVoid),
        ],
    );
    let mut low = lower_mir(&mir, &layouts);
    let pre_loop_tok = low.blocks[0].instructions[1]
        .effect_flow
        .expect("init store")
        .input;
    let loop_store = &low.blocks[1].instructions[0];
    let (rx_op, val_op) = match &loop_store.op {
        LowOp::Call { args, .. } => (args[0].clone(), args[3].clone()),
        _ => unreachable!(),
    };
    let err_tok = low
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: rx_op.clone(),
                value: val_op.clone(),
                effect_token: pre_loop_tok,
                reason: AcyclicWitnessReason::FreshDisjoint {
                    alloc_site: LowProofDefinition {
                        block: 0,
                        instruction: 0,
                    },
                    non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
                },
            },
            definition: LowProofDefinition {
                block: 1,
                instruction: 0,
            },
        }])
        .expect_err("reusing pre-loop init effect_token inside loop must fail");
    assert!(err_tok.contains("effect_token"), "err: {err_tok}");

    // Even with the loop block's fresh effect_token, reusing FreshDisjoint across a loop back-edge
    // must fail because the store executes repeatedly on the same receiver across iterations.
    let err_loop = attach_witness(
        &mut low,
        1,
        0,
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
            non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
        },
    )
    .expect_err("FreshDisjoint reused across loop back-edge must fail");
    assert!(
        err_loop.contains("may escape, be retained, or be weak-downgraded"),
        "err: {err_loop}"
    );
}

#[test]
fn class_b_rejects_sibling_branch_witness_and_mismatched_operands() {
    let layouts = cyclic_node_layouts();
    let mir = mir_fn(
        "sibling_branch",
        vec![TyKind::Bool, node_ty()],
        TyKind::Void,
        vec![
            local(0, "cond", TyKind::Bool),
            local(1, "other", node_ty()),
            local(2, "rx", node_ty()),
            local(3, "t1", TyKind::Void),
            local(4, "t2", TyKind::Void),
        ],
        vec![
            mir_blk(
                0,
                vec![obj_alloc_stmt(2, 1, node_ty())],
                MirTerminator::Branch {
                    cond: MirOperand::Local(0),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            mir_blk(
                1,
                vec![obj_store_stmt(3, MirOperand::Local(2), MirOperand::Local(1), 1)],
                MirTerminator::ReturnVoid,
            ),
            mir_blk(
                2,
                vec![obj_store_stmt(4, MirOperand::Local(2), MirOperand::Local(1), 1)],
                MirTerminator::ReturnVoid,
            ),
        ],
    );
    let mut low = lower_mir(&mir, &layouts);
    // Attach a valid witness on sibling branch b1:0.
    attach_witness(
        &mut low,
        1,
        0,
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
            non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
        },
    )
    .expect("valid witness on b1:0");

    // Re-index b1:0's witness onto sibling branch b2:0 via witness_by_site.
    low.witness_by_site.insert((2, 0), 0);
    let err_sib = low
        .verify()
        .expect_err("witness defined in sibling branch b1 must not justify b2:0");
    assert!(
        err_sib.contains("disagrees with proof p0 definition"),
        "err: {err_sib}"
    );
    low.witness_by_site.clear();

    // Mismatched receiver operand on b2:0.
    let s2 = &low.blocks[2].instructions[0];
    let tok2 = s2.effect_flow.expect("tok").input;
    let (rx2, val2) = match &s2.op {
        LowOp::Call { args, .. } => (args[0].clone(), args[3].clone()),
        _ => unreachable!(),
    };
    let err_rx = low
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: val2.clone(),
                value: val2.clone(),
                effect_token: tok2,
                reason: AcyclicWitnessReason::FreshDisjoint {
                    alloc_site: LowProofDefinition {
                        block: 0,
                        instruction: 0,
                    },
                    non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
                },
            },
            definition: LowProofDefinition {
                block: 2,
                instruction: 0,
            },
        }])
        .expect_err("mismatched receiver operand must fail");
    assert!(
        err_rx.contains("receiver does not match store site"),
        "err: {err_rx}"
    );

    // Mismatched value operand on b2:0.
    let err_val = low
        .attach_verified_proofs(vec![LowProof {
            id: 0,
            kind: LowProofKind::AcyclicStoreWitness {
                receiver: rx2.clone(),
                value: rx2,
                effect_token: tok2,
                reason: AcyclicWitnessReason::FreshDisjoint {
                    alloc_site: LowProofDefinition {
                        block: 0,
                        instruction: 0,
                    },
                    non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
                },
            },
            definition: LowProofDefinition {
                block: 2,
                instruction: 0,
            },
        }])
        .expect_err("mismatched value operand must fail");
    assert!(
        err_val.contains("value does not match store site"),
        "err: {err_val}"
    );
}

#[test]
fn class_b_rejects_proof_kind_confusion_between_witness_and_bounds_load() {
    let layouts = cyclic_node_layouts();
    let list_int = TyKind::List(Box::new(TyKind::Int64));
    let mir = mir_fn(
        "proof_confusion",
        vec![list_int.clone(), TyKind::Int64, node_ty()],
        TyKind::Int64,
        vec![
            local(0, "xs", list_int),
            local(1, "i", TyKind::Int64),
            local(2, "other", node_ty()),
            local(3, "rx", node_ty()),
            local(4, "t_store", TyKind::Void),
            local(5, "len", TyKind::Int64),
            local(6, "cond", TyKind::Bool),
            local(7, "elem", TyKind::Int64),
        ],
        vec![
            mir_blk(
                0,
                vec![
                    obj_alloc_stmt(3, 1, node_ty()),
                    obj_store_stmt(4, MirOperand::Local(3), MirOperand::Local(2), 1),
                    MirStmt::Assign(
                        5,
                        MirRValue::RuntimeCall {
                            func: "talqor_list_len".into(),
                            args: vec![MirOperand::Local(0)],
                            arg_types: vec![TyKind::List(Box::new(TyKind::Int64))],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        6,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::Local(5),
                            TyKind::Bool,
                        ),
                    ),
                ],
                MirTerminator::Branch {
                    cond: MirOperand::Local(6),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            mir_blk(
                1,
                vec![MirStmt::Assign(
                    7,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_get".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::List(Box::new(TyKind::Int64)), TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(7)),
            ),
            mir_blk(2, vec![], MirTerminator::Return(MirOperand::ConstInt(0))),
        ],
    );
    let mut low = lower_mir(&mir, &layouts);
    let branch_proof_id = low
        .proofs
        .iter()
        .find(|p| matches!(p.kind, LowProofKind::BranchBounds { .. }))
        .expect("BranchBounds proof emitted")
        .id;

    // 1. Attach BranchBounds proof into witness_by_site.
    low.witness_by_site.insert((0, 1), branch_proof_id);
    let err_w = low
        .verify()
        .expect_err("BranchBounds proof in witness_by_site must fail");
    assert!(
        err_w.contains("non-witness proof"),
        "err: {err_w}"
    );
    low.witness_by_site.clear();

    // 2. Attach valid AcyclicStoreWitness proof into ListLoadUnchecked and bounds_proof_by_site.
    attach_witness(
        &mut low,
        0,
        1,
        AcyclicWitnessReason::FreshDisjoint {
            alloc_site: LowProofDefinition {
                block: 0,
                instruction: 0,
            },
            non_alias: MayNotAliasReason::ReceiverFreshAfterValue,
        },
    )
    .expect("valid witness on b0:1");
    let witness_id = low
        .proofs
        .iter()
        .find(|p| matches!(p.kind, LowProofKind::AcyclicStoreWitness { .. }))
        .expect("witness proof present")
        .id;

    let (list_op, idx_op) = match &low.blocks[1].instructions[0].op {
        LowOp::ListGetChecked { list, index, .. } => (list.clone(), index.clone()),
        other => panic!("expected ListGetChecked, got {other:?}"),
    };
    let orig_op = std::mem::replace(
        &mut low.blocks[1].instructions[0].op,
        LowOp::ListLoadUnchecked {
            list: list_op,
            index: idx_op,
            element_ty: LowType::I64,
            proof: witness_id,
            alias: LowAliasClass::Unknown,
        },
    );
    low.blocks[1].instructions[0].effect = LowEffectKind::Read;
    let err_load = low
        .verify()
        .expect_err("AcyclicStoreWitness on ListLoadUnchecked must fail");
    assert!(
        err_load.contains("cannot justify a non-store unchecked operation"),
        "err: {err_load}"
    );

    low.blocks[1].instructions[0].op = orig_op;
    low.bounds_proof_by_site.insert((1, 0), witness_id);
    let err_bp = low
        .verify()
        .expect_err("AcyclicStoreWitness in bounds_proof_by_site must fail");
    assert!(
        err_bp.contains("non-IndVarBounds proof"),
        "err: {err_bp}"
    );
}

// ============================================================================
// Class C — Dishonest `returns_fresh` / `MoveUnique` / `CallAbi` Summaries
// ============================================================================

#[test]
fn class_c_rejects_returns_fresh_callee_returning_non_fresh_or_escaped_values() {
    let layouts = cyclic_node_layouts();

    // 1. Returning Borrowed / Move / MoveUnique parameter as ReturnOwnership::Fresh.
    for param_own in [
        ParamOwnership::Borrowed,
        ParamOwnership::Move,
        ParamOwnership::MoveUnique,
    ] {
        let mir = mir_fn(
            "lie_param",
            vec![node_ty()],
            node_ty(),
            vec![local(0, "p", node_ty())],
            vec![mir_blk(0, vec![], MirTerminator::Return(MirOperand::Local(0)))],
        );
        let mut low = lower_mir(&mir, &layouts);
        low.signature.param_ownership = vec![param_own];
        low.signature.return_ownership = ReturnOwnership::Fresh;
        let err = low
            .verify()
            .expect_err("Fresh return of parameter must fail");
        assert!(
            err.contains("ReturnOwnership::Fresh cannot return parameter"),
            "param_own {param_own:?}: {err}"
        );
    }

    // 2. Returning heap load (`talqor_intrinsic_obj_load_ptr`).
    let mir_load = mir_fn(
        "lie_heap_load",
        vec![node_ty()],
        node_ty(),
        vec![local(0, "o", node_ty()), local(1, "child", node_ty())],
        vec![mir_blk(
            0,
            vec![obj_load_stmt(1, MirOperand::Local(0), node_ty())],
            MirTerminator::Return(MirOperand::Local(1)),
        )],
    );
    let mut low_load = lower_mir(&mir_load, &layouts);
    low_load.signature.return_ownership = ReturnOwnership::Fresh;
    let err_load = low_load
        .verify()
        .expect_err("Fresh return of ObjLoadPtr must fail");
    assert!(
        err_load.contains("non-fresh return value"),
        "err: {err_load}"
    );

    // 3. Forged `abi.returns_fresh = true` on `talqor_intrinsic_obj_load_ptr`.
    let mut low_forged_rt = lower_mir(&mir_load, &layouts);
    if let LowOp::Call { abi, .. } = &mut low_forged_rt.blocks[0].instructions[0].op {
        abi.returns_fresh = true;
        abi.return_ownership = ReturnOwnership::Fresh;
    }
    let err_forged_rt = low_forged_rt
        .verify()
        .expect_err("forged Fresh return on non-allocator runtime load must fail");
    assert!(
        err_forged_rt.contains("non-fresh runtime or closure call"),
        "err: {err_forged_rt}"
    );

    // 4. Returning Owned (non-Fresh) direct call result.
    let mir_call = mir_fn(
        "lie_owned_call",
        vec![],
        node_ty(),
        vec![local(0, "r", node_ty())],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                0,
                MirRValue::Call {
                    func: "get_shared".into(),
                    args: vec![],
                    ret_ty: node_ty(),
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        )],
    );
    let mut low_call = lower_mir(&mir_call, &layouts);
    low_call.signature.return_ownership = ReturnOwnership::Fresh;
    let err_call = low_call
        .verify()
        .expect_err("Fresh return of Owned call must fail");
    assert!(
        err_call.contains("non-fresh return value"),
        "err: {err_call}"
    );

    // 5. Returning escaped / retained / weak-downgraded / self-stored / captured / released Fresh alloc.
    let escape_cases: Vec<(&str, MirStmt, Option<ArgumentAccess>)> = vec![
        (
            "esc_store",
            obj_store_stmt(2, MirOperand::Local(0), MirOperand::Local(1), 1),
            None,
        ),
        (
            "esc_self_store",
            obj_store_stmt(2, MirOperand::Local(1), MirOperand::Local(1), 1),
            None,
        ),
        (
            "esc_retain",
            MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_retain".into(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(1),
                    ],
                    arg_types: vec![TyKind::Int64, node_ty()],
                    ret_ty: TyKind::Void,
                },
            ),
            None,
        ),
        (
            "esc_weak",
            MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_weak_downgrade".into(),
                    args: vec![MirOperand::Local(1)],
                    arg_types: vec![node_ty()],
                    ret_ty: node_ty(),
                },
            ),
            None,
        ),
        (
            "esc_capture",
            MirStmt::Assign(
                2,
                MirRValue::Call {
                    func: "stash".into(),
                    args: vec![MirOperand::Local(1)],
                    ret_ty: TyKind::Void,
                },
            ),
            Some(ArgumentAccess::Capture),
        ),
        (
            "esc_release",
            MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".into(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(1),
                    ],
                    arg_types: vec![TyKind::Int64, node_ty()],
                    ret_ty: TyKind::Void,
                },
            ),
            None,
        ),
    ];
    for (name, esc_stmt, override_access) in escape_cases {
        let mir_esc = mir_fn(
            name,
            vec![node_ty()],
            node_ty(),
            vec![
                local(0, "other", node_ty()),
                local(1, "x", node_ty()),
                local(2, "t", if name == "esc_weak" { node_ty() } else { TyKind::Void }),
            ],
            vec![mir_blk(
                0,
                vec![obj_alloc_stmt(1, 1, node_ty()), esc_stmt],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        let mut low_esc = lower_mir(&mir_esc, &layouts);
        low_esc.signature.return_ownership = ReturnOwnership::Fresh;
        if let Some(access) = override_access {
            if let LowOp::Call { abi, .. } = &mut low_esc.blocks[0].instructions[1].op {
                abi.argument_access = vec![access];
            }
        }
        let err = low_esc
            .verify()
            .expect_err("Fresh return of escaped allocation must fail");
        assert!(
            err.contains("may escape, be retained, weak-downgraded, or released before return"),
            "case {name}: {err}"
        );
    }

    // 6. Returning ImmortalStringLiteral as ReturnOwnership::Fresh.
    let mir_imm = mir_fn(
        "lie_immortal_str",
        vec![],
        TyKind::String,
        vec![local(0, "s", TyKind::String)],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                0,
                MirRValue::ImmortalStringLit("static".into()),
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        )],
    );
    let mut low_imm = lower_mir(&mir_imm, &layouts);
    low_imm.signature.return_ownership = ReturnOwnership::Fresh;
    let err_imm = low_imm
        .verify()
        .expect_err("Fresh return of ImmortalStringLiteral must fail");
    assert!(
        err_imm.contains("non-fresh return value"),
        "err: {err_imm}"
    );

    // 7. BlockParam phi merging Fresh allocation with Borrowed parameter.
    let mir_phi = mir_fn(
        "lie_phi_fresh",
        vec![TyKind::Bool, node_ty()],
        node_ty(),
        vec![
            local(0, "c", TyKind::Bool),
            local(1, "p", node_ty()),
            local(2, "res", node_ty()),
        ],
        vec![
            mir_blk(
                0,
                vec![],
                MirTerminator::Branch {
                    cond: MirOperand::Local(0),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            mir_blk(1, vec![obj_alloc_stmt(2, 1, node_ty())], MirTerminator::Goto(3)),
            mir_blk(
                2,
                vec![MirStmt::Assign(2, MirRValue::Use(MirOperand::Local(1)))],
                MirTerminator::Goto(3),
            ),
            mir_blk(3, vec![], MirTerminator::Return(MirOperand::Local(2))),
        ],
    );
    let mut low_phi = lower_mir(&mir_phi, &layouts);
    low_phi.signature.return_ownership = ReturnOwnership::Fresh;
    let err_phi = low_phi
        .verify()
        .expect_err("Fresh return phi merging alloc with Borrowed param must fail");
    assert!(
        err_phi.contains("cannot return parameter"),
        "err: {err_phi}"
    );

    // 8. Scalar return type claiming ReturnOwnership::Fresh.
    let mir_scalar = mir_fn(
        "lie_scalar_fresh",
        vec![],
        TyKind::Int64,
        vec![],
        vec![mir_blk(0, vec![], MirTerminator::Return(MirOperand::ConstInt(7)))],
    );
    let mut low_scalar = lower_mir(&mir_scalar, &layouts);
    low_scalar.signature.return_ownership = ReturnOwnership::Fresh;
    let err_scalar = low_scalar
        .verify()
        .expect_err("scalar return type claiming Fresh must fail");
    assert!(
        err_scalar.contains("requires a heap pointer return type"),
        "err: {err_scalar}"
    );

    // 9. Unrelated BlockParam phi escape: `b0: x = new(); branch b1/b2; b1: p = x; b2: p = other;
    // b3(p): other.next = p; return x`. Even though `x` is returned directly and `p` is not in
    // `copy_alias_set(x)`, the phi incoming-edge check must reject the escape of `x` via `p`.
    let mir_phi_esc = mir_fn(
        "lie_unrelated_phi_escape",
        vec![TyKind::Bool, node_ty()],
        node_ty(),
        vec![
            local(0, "cond", TyKind::Bool),
            local(1, "other", node_ty()),
            local(2, "x", node_ty()),
            local(3, "p", node_ty()),
            local(4, "t", TyKind::Void),
        ],
        vec![
            mir_blk(
                0,
                vec![obj_alloc_stmt(2, 1, node_ty())],
                MirTerminator::Branch {
                    cond: MirOperand::Local(0),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            mir_blk(
                1,
                vec![MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(2)))],
                MirTerminator::Goto(3),
            ),
            mir_blk(
                2,
                vec![MirStmt::Assign(3, MirRValue::Use(MirOperand::Local(1)))],
                MirTerminator::Goto(3),
            ),
            mir_blk(
                3,
                vec![obj_store_stmt(4, MirOperand::Local(1), MirOperand::Local(3), 1)],
                MirTerminator::Return(MirOperand::Local(2)),
            ),
        ],
    );
    let mut low_phi_esc = lower_mir(&mir_phi_esc, &layouts);
    low_phi_esc.signature.return_ownership = ReturnOwnership::Fresh;
    let err_phi_esc = low_phi_esc
        .verify()
        .expect_err("Fresh return escaping through unrelated BlockParam phi must fail");
    assert!(
        err_phi_esc.contains("may escape, be retained, weak-downgraded, or released before return"),
        "err: {err_phi_esc}"
    );
}

#[test]
fn class_c_accepts_legitimate_returns_fresh_callees() {
    let layouts = cyclic_node_layouts();

    // Valid: allocate fresh node, initialize its own field in place, return it.
    let mir_ok = mir_fn(
        "make_node_ok",
        vec![node_ty()],
        node_ty(),
        vec![
            local(0, "child", node_ty()),
            local(1, "n", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(1, 1, node_ty()),
                obj_store_stmt(2, MirOperand::Local(1), MirOperand::Local(0), 1),
            ],
            MirTerminator::Return(MirOperand::Local(1)),
        )],
    );
    let mut low_ok = lower_mir(&mir_ok, &layouts);
    low_ok.signature.return_ownership = ReturnOwnership::Fresh;
    low_ok
        .verify()
        .expect("fresh alloc with in-place field init must pass verify_fresh_return");

    // Valid: nullable phi merging fresh allocation with null.
    let opt_node = TyKind::nullable(node_ty());
    let mir_phi_ok = mir_fn(
        "maybe_make_node_ok",
        vec![TyKind::Bool],
        opt_node.clone(),
        vec![local(0, "c", TyKind::Bool), local(1, "res", opt_node.clone())],
        vec![
            mir_blk(
                0,
                vec![],
                MirTerminator::Branch {
                    cond: MirOperand::Local(0),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            mir_blk(1, vec![obj_alloc_stmt(1, 1, opt_node.clone())], MirTerminator::Goto(3)),
            mir_blk(
                2,
                vec![MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(0)))],
                MirTerminator::Goto(3),
            ),
            mir_blk(3, vec![], MirTerminator::Return(MirOperand::Local(1))),
        ],
    );
    let mut low_phi_ok = lower_mir(&mir_phi_ok, &layouts);
    low_phi_ok.signature.return_ownership = ReturnOwnership::Fresh;
    low_phi_ok
        .verify()
        .expect("fresh alloc merged with null must pass verify_fresh_return");
}

#[test]
fn class_c_rejects_dishonest_caller_call_abi_against_callee_signature() {
    let layouts = cyclic_node_layouts();

    let callee_mir = mir_fn(
        "callee",
        vec![node_ty()],
        node_ty(),
        vec![local(0, "p", node_ty())],
        vec![mir_blk(0, vec![], MirTerminator::Return(MirOperand::Local(0)))],
    );
    let callee_low = lower_mir(&callee_mir, &layouts);
    assert_eq!(callee_low.signature.param_ownership, vec![ParamOwnership::Borrowed]);
    assert_eq!(callee_low.signature.return_ownership, ReturnOwnership::Owned);

    let caller_mir = mir_fn(
        "caller",
        vec![node_ty()],
        node_ty(),
        vec![local(0, "x", node_ty()), local(1, "r", node_ty())],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                1,
                MirRValue::Call {
                    func: "callee".into(),
                    args: vec![MirOperand::Local(0)],
                    ret_ty: node_ty(),
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        )],
    );

    // 1. Caller lies `returns_fresh: true` / `ReturnOwnership::Fresh`.
    let mut caller_lie_fresh = lower_mir(&caller_mir, &layouts);
    if let LowOp::Call { abi, .. } = &mut caller_lie_fresh.blocks[0].instructions[0].op {
        abi.returns_fresh = true;
        abi.return_ownership = ReturnOwnership::Fresh;
    }
    let mod_fresh = make_low_module(vec![callee_low.clone(), caller_lie_fresh], layouts.clone());
    let err_fresh = verify_low_module(&mod_fresh)
        .expect_err("caller lying returns_fresh against Owned callee must fail");
    assert!(
        err_fresh.contains("disagrees with callee signature"),
        "err: {err_fresh}"
    );

    // 2. Caller lies `param_ownership: [Move]` when callee expects `[Borrowed]`.
    // Allocate a fresh owning local `x` so `caller` itself passes R8 linearity and
    // specifically exercises cross-function `verify_low_module` ABI mismatch detection.
    let caller_move_mir = mir_fn(
        "caller_move",
        vec![],
        node_ty(),
        vec![local(0, "x", node_ty()), local(1, "r", node_ty())],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(0, 1, node_ty()),
                MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "callee".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: node_ty(),
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::Local(1)),
        )],
    );
    let mut caller_lie_param = lower_mir(&caller_move_mir, &layouts);
    if let LowOp::Call { abi, .. } = &mut caller_lie_param.blocks[0].instructions[1].op {
        abi.param_ownership = vec![ParamOwnership::Move];
    }
    let mod_param = make_low_module(vec![callee_low, caller_lie_param], layouts.clone());
    let err_param = verify_low_module(&mod_param)
        .expect_err("caller lying param_ownership against Borrowed callee must fail");
    assert!(
        err_param.contains("disagrees with callee signature"),
        "err: {err_param}"
    );

    // 3. Reverse: callee expects MoveUnique, caller claims Borrowed.
    let callee_mu_mir = mir_fn(
        "callee_mu",
        vec![node_ty()],
        TyKind::Void,
        vec![local(0, "p", node_ty())],
        vec![mir_blk(0, vec![], MirTerminator::ReturnVoid)],
    );
    let mut callee_mu = lower_mir(&callee_mu_mir, &layouts);
    callee_mu.signature.param_ownership = vec![ParamOwnership::MoveUnique];
    let caller_mu_mir = mir_fn(
        "caller_mu",
        vec![node_ty()],
        TyKind::Void,
        vec![local(0, "x", node_ty()), local(1, "t", TyKind::Void)],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                1,
                MirRValue::Call {
                    func: "callee_mu".into(),
                    args: vec![MirOperand::Local(0)],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        )],
    );
    let caller_mu = lower_mir(&caller_mu_mir, &layouts);
    let mod_mu = make_low_module(vec![callee_mu, caller_mu], layouts);
    let err_mu = verify_low_module(&mod_mu)
        .expect_err("caller claiming Borrowed for MoveUnique callee must fail");
    assert!(
        err_mu.contains("disagrees with callee signature"),
        "err: {err_mu}"
    );
}

#[test]
fn class_c_rejects_borrowed_shared_and_aliased_duplicate_into_move_unique() {
    let layouts = cyclic_node_layouts();

    // 1. Passing Borrowed parameter into MoveUnique.
    let mir_b = mir_fn(
        "mu_from_borrowed",
        vec![node_ty()],
        TyKind::Void,
        vec![local(0, "p", node_ty()), local(1, "t", TyKind::Void)],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                1,
                MirRValue::Call {
                    func: "take_unique".into(),
                    args: vec![MirOperand::Local(0)],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_b = lower_mir(&mir_b, &layouts);
    if let LowOp::Call { abi, .. } = &mut low_b.blocks[0].instructions[0].op {
        abi.param_ownership = vec![ParamOwnership::MoveUnique];
    }
    let err_b = low_b
        .verify()
        .expect_err("Borrowed parameter passed to MoveUnique must fail R8");
    assert!(
        err_b.contains("cannot pass unretained Borrowed value"),
        "err: {err_b}"
    );

    // 2. Passing Shared value from ObjLoadPtr into MoveUnique.
    let mir_load = mir_fn(
        "mu_from_heap_load",
        vec![node_ty()],
        TyKind::Void,
        vec![
            local(0, "o", node_ty()),
            local(1, "loaded", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_load_stmt(1, MirOperand::Local(0), node_ty()),
                MirStmt::Assign(
                    2,
                    MirRValue::Call {
                        func: "take_unique".into(),
                        args: vec![MirOperand::Local(1)],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_load = lower_mir(&mir_load, &layouts);
    if let LowOp::Call { abi, .. } = &mut low_load.blocks[0].instructions[1].op {
        abi.param_ownership = vec![ParamOwnership::MoveUnique];
    }
    let err_load = low_load
        .verify()
        .expect_err("Shared heap load passed to MoveUnique must fail R8");
    assert!(
        err_load.contains("MoveUnique rejects non-unique, Shared, or escaped"),
        "err: {err_load}"
    );

    // 3. Passing Shared Move parameter into MoveUnique.
    let mir_move = mir_fn(
        "mu_from_move_param",
        vec![node_ty()],
        TyKind::Void,
        vec![local(0, "p", node_ty()), local(1, "t", TyKind::Void)],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                1,
                MirRValue::Call {
                    func: "take_unique".into(),
                    args: vec![MirOperand::Local(0)],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_move = lower_mir(&mir_move, &layouts);
    low_move.signature.param_ownership = vec![ParamOwnership::Move];
    if let LowOp::Call { abi, .. } = &mut low_move.blocks[0].instructions[0].op {
        abi.param_ownership = vec![ParamOwnership::MoveUnique];
    }
    let err_move = low_move
        .verify()
        .expect_err("Move (potentially shared) param passed to MoveUnique must fail R8");
    assert!(
        err_move.contains("MoveUnique rejects non-unique, Shared, or escaped"),
        "err: {err_move}"
    );

    // 4. Passing Shared Owned-call return into MoveUnique.
    let mir_owned = mir_fn(
        "mu_from_owned_call",
        vec![],
        TyKind::Void,
        vec![local(0, "x", node_ty()), local(1, "t", TyKind::Void)],
        vec![mir_blk(
            0,
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::Call {
                        func: "get_shared".into(),
                        args: vec![],
                        ret_ty: node_ty(),
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "take_unique".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_owned = lower_mir(&mir_owned, &layouts);
    if let LowOp::Call { abi, .. } = &mut low_owned.blocks[0].instructions[1].op {
        abi.param_ownership = vec![ParamOwnership::MoveUnique];
    }
    let err_owned = low_owned
        .verify()
        .expect_err("Owned (non-Fresh) call result passed to MoveUnique must fail R8");
    assert!(
        err_owned.contains("MoveUnique rejects non-unique, Shared, or escaped"),
        "err: {err_owned}"
    );

    // 5. Passing retained Fresh value (Owned(2)) into MoveUnique.
    let mir_ret = mir_fn(
        "mu_from_retained",
        vec![],
        TyKind::Void,
        vec![
            local(0, "x", node_ty()),
            local(1, "tr", TyKind::Void),
            local(2, "tc", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(0, 1, node_ty()),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".into(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                            MirOperand::Local(0),
                        ],
                        arg_types: vec![TyKind::Int64, node_ty()],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::Call {
                        func: "take_unique".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_ret = lower_mir(&mir_ret, &layouts);
    if let LowOp::Call { abi, .. } = &mut low_ret.blocks[0].instructions[2].op {
        abi.param_ownership = vec![ParamOwnership::MoveUnique];
    }
    let err_ret = low_ret
        .verify()
        .expect_err("retained Fresh value passed to MoveUnique must fail R8");
    assert!(
        err_ret.contains("must be uniquely owned (Owned(1))"),
        "err: {err_ret}"
    );

    // 6. Aliased duplicate argument `f(x, x)` and `f(x, copy_of_x)` into MoveUnique.
    let mir_dup = mir_fn(
        "mu_duplicate_arg",
        vec![],
        TyKind::Void,
        vec![
            local(0, "x", node_ty()),
            local(1, "y", node_ty()),
            local(2, "t", TyKind::Void),
        ],
        vec![mir_blk(
            0,
            vec![
                obj_alloc_stmt(0, 1, node_ty()),
                MirStmt::Assign(1, MirRValue::Use(MirOperand::Local(0))),
                MirStmt::Assign(
                    2,
                    MirRValue::Call {
                        func: "take_unique_and_borrow".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            MirTerminator::ReturnVoid,
        )],
    );
    let mut low_dup = lower_mir(&mir_dup, &layouts);
    if let LowOp::Call { abi, .. } = &mut low_dup.blocks[0].instructions[2].op {
        abi.param_ownership = vec![ParamOwnership::MoveUnique, ParamOwnership::Borrowed];
    }
    let err_dup = low_dup
        .verify()
        .expect_err("aliased duplicate f(x, copy_of_x) into MoveUnique must fail R8");
    assert!(
        err_dup.contains("aliases argument"),
        "err: {err_dup}"
    );
}

#[test]
fn class_c_rejects_vtable_override_violating_canonical_slot_abi() {
    let layouts = base_sub_poly_cycle_layouts(true);
    let base_ty = TyKind::Class("Base".into());

    let base_make_mir = mir_fn(
        "Base_make",
        vec![base_ty.clone()],
        base_ty.clone(),
        vec![local(0, "self", base_ty.clone()), local(1, "out", base_ty.clone())],
        vec![mir_blk(
            0,
            vec![obj_alloc_stmt(1, 10, base_ty.clone())],
            MirTerminator::Return(MirOperand::Local(1)),
        )],
    );
    let sub_make_mir = mir_fn(
        "Sub_make",
        vec![base_ty.clone()],
        base_ty.clone(),
        vec![local(0, "self", base_ty.clone())],
        vec![mir_blk(0, vec![], MirTerminator::Return(MirOperand::Local(0)))],
    );

    let mut base_fresh = lower_mir(&base_make_mir, &layouts);
    base_fresh.signature.return_ownership = ReturnOwnership::Fresh;
    let sub_owned = lower_mir(&sub_make_mir, &layouts);

    // 1. Override disagrees: Base_make returns Fresh while Sub_make returns Owned.
    let mod_ret = make_low_module(vec![base_fresh, sub_owned.clone()], layouts.clone());
    let err_ret = verify_low_module(&mod_ret)
        .expect_err("vtable override ABI disagreement (Fresh vs Owned) must fail");
    assert!(
        err_ret.contains("vtable slot Base[0]") && err_ret.contains("disagrees with canonical override"),
        "err: {err_ret}"
    );

    // 2. Override illegally uses MoveUnique parameter ownership while vtable-resident.
    let mut base_move = lower_mir(&base_make_mir, &layouts);
    base_move.signature.param_ownership = vec![ParamOwnership::MoveUnique];
    let mod_move = make_low_module(vec![base_move, sub_owned.clone()], layouts.clone());
    let err_move = verify_low_module(&mod_move)
        .expect_err("vtable-resident override using MoveUnique must fail");
    assert!(
        err_move.contains("cannot use Move/MoveUnique parameter ownership"),
        "err: {err_move}"
    );

    // 3. Virtual call claims ReturnOwnership::Fresh when overrides return Owned.
    let base_owned = lower_mir(&base_make_mir, &layouts);
    let caller_mir = mir_fn(
        "vcall_caller",
        vec![base_ty.clone()],
        base_ty.clone(),
        vec![local(0, "b", base_ty.clone()), local(1, "r", base_ty.clone())],
        vec![mir_blk(
            0,
            vec![MirStmt::Assign(
                1,
                MirRValue::VirtualCall {
                    receiver: MirOperand::Local(0),
                    base_class: "Base".into(),
                    vtable_slot: 0,
                    args: vec![MirOperand::Local(0)],
                    ret_ty: base_ty,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        )],
    );
    let mut caller = lower_mir(&caller_mir, &layouts);
    if let LowOp::Call { abi, .. } = &mut caller.blocks[0].instructions[0].op {
        abi.returns_fresh = true;
        abi.return_ownership = ReturnOwnership::Fresh;
    }
    let mod_vcall = make_low_module(vec![base_owned, sub_owned, caller], layouts);
    let err_vcall = verify_low_module(&mod_vcall)
        .expect_err("virtual call claiming Fresh against Owned overrides must fail");
    assert!(
        err_vcall.contains("virtual call Base[0]") && err_vcall.contains("disagrees with override"),
        "err: {err_vcall}"
    );
}
