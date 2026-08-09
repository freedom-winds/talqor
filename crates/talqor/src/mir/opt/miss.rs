use crate::mir::{BlockId, LocalId, MirFunction, MirRValue, MirStmt};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OptimizationOutcome {
    Hit,
    Miss,
}

impl OptimizationOutcome {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Hit => "hit",
            Self::Miss => "miss",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OptimizationCandidateKind {
    StringBuilderV2,
    LoopCarriedTextSink,
    StaticStringView,
    BrookResponseTemplate,
    VectorBoundsFastPath,
    BorrowedSliceLoop,
    ListDirectIteration,
    FusedListElementLoad,
    ReservedListPush,
    TypedLocalContainer,
    ListPipelineFusion,
    JsonLiteralSpecialization,
    AsyncReadyRewrite,
}

impl OptimizationCandidateKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StringBuilderV2 => "string_builder_v2",
            Self::LoopCarriedTextSink => "loop_carried_text_sink",
            Self::StaticStringView => "static_string_view",
            Self::BrookResponseTemplate => "brook_response_template",
            Self::VectorBoundsFastPath => "vector_bounds_fast_path",
            Self::BorrowedSliceLoop => "borrowed_slice_loop",
            Self::ListDirectIteration => "list_direct_iteration",
            Self::FusedListElementLoad => "fused_list_element_load",
            Self::ReservedListPush => "reserved_list_push",
            Self::TypedLocalContainer => "typed_local_container",
            Self::ListPipelineFusion => "list_pipeline_fusion",
            Self::JsonLiteralSpecialization => "json_literal_specialization",
            Self::AsyncReadyRewrite => "async_ready_rewrite",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OptimizationMissReason {
    Applied,
    LoopShapeUnsupported,
    MutationEpochUnsafe,
    AliasEscapeUnsafe,
    BackendSignatureMismatch,
    MaterializationRequired,
    UnknownCallBarrier,
    EffectOrderingBarrier,
    RuntimeTypeMetadataUnstable,
}

impl OptimizationMissReason {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Applied => "applied",
            Self::LoopShapeUnsupported => "loop_shape_unsupported",
            Self::MutationEpochUnsafe => "mutation_epoch_unsafe",
            Self::AliasEscapeUnsafe => "alias_escape_unsafe",
            Self::BackendSignatureMismatch => "backend_signature_mismatch",
            Self::MaterializationRequired => "materialization_required",
            Self::UnknownCallBarrier => "unknown_call_barrier",
            Self::EffectOrderingBarrier => "effect_ordering_barrier",
            Self::RuntimeTypeMetadataUnstable => "runtime_type_metadata_unstable",
        }
    }
}

#[derive(Debug, Clone)]
pub struct OptimizationRecord {
    pub outcome: OptimizationOutcome,
    pub candidate: OptimizationCandidateKind,
    pub reason: OptimizationMissReason,
    pub block: BlockId,
    pub local: Option<LocalId>,
    pub detail: String,
}

impl OptimizationRecord {
    pub fn diagnostic(&self) -> String {
        let local = self
            .local
            .map(|local| format!("%{}", local))
            .unwrap_or_else(|| "-".to_string());
        format!(
            "{} {} b{}:{}: {} ({})",
            self.outcome.label(),
            self.candidate.label(),
            self.block,
            local,
            self.reason.label(),
            self.detail
        )
    }
}

pub fn analyze_optimization_records(func: &MirFunction) -> Vec<OptimizationRecord> {
    let mut records = Vec::new();
    for block in &func.blocks {
        for stmt in &block.stmts {
            let MirStmt::Assign(dst, rvalue) = stmt;
            match rvalue {
                MirRValue::StringBuilderAppendLiteral { .. } => records.push(hit(
                    OptimizationCandidateKind::StaticStringView,
                    block.id,
                    Some(*dst),
                    "literal appended as raw bytes",
                )),
                MirRValue::RuntimeCall { func, .. }
                    if matches!(
                        func.as_str(),
                        "talqor_intrinsic_string_builder_append_int"
                            | "talqor_intrinsic_string_builder_append_float"
                            | "talqor_intrinsic_string_builder_append_bool"
                    ) =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::StringBuilderV2,
                        block.id,
                        Some(*dst),
                        "numeric value appended without heap string materialization",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if func == "talqor_intrinsic_string_builder_finish" =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::LoopCarriedTextSink,
                        block.id,
                        Some(*dst),
                        "builder materialized at string boundary",
                    ));
                }
                MirRValue::StrFromInt(_) | MirRValue::StrFromFloat(_) => records.push(miss(
                    OptimizationCandidateKind::StringBuilderV2,
                    OptimizationMissReason::MaterializationRequired,
                    block.id,
                    Some(*dst),
                    "numeric str() survived outside an append context",
                )),
                MirRValue::RuntimeCall { func, .. } if func == "talqor_str_from_bool" => {
                    records.push(miss(
                        OptimizationCandidateKind::StringBuilderV2,
                        OptimizationMissReason::MaterializationRequired,
                        block.id,
                        Some(*dst),
                        "bool str() survived outside an append context",
                    ));
                }
                MirRValue::StringLit(_) => records.push(miss(
                    OptimizationCandidateKind::StaticStringView,
                    OptimizationMissReason::MaterializationRequired,
                    block.id,
                    Some(*dst),
                    "literal still requires an owned heap string",
                )),
                MirRValue::StrConcat(_, _) => records.push(miss(
                    OptimizationCandidateKind::LoopCarriedTextSink,
                    OptimizationMissReason::LoopShapeUnsupported,
                    block.id,
                    Some(*dst),
                    "string concat survived builder/text-sink lowering",
                )),
                MirRValue::RuntimeCall { func, .. } if func == "talqor_vec_get" => {
                    records.push(miss(
                        OptimizationCandidateKind::VectorBoundsFastPath,
                        OptimizationMissReason::LoopShapeUnsupported,
                        block.id,
                        Some(*dst),
                        "vector get did not become a guarded fast-path load",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if matches!(
                        func.as_str(),
                        "talqor_intrinsic_vector_get_unchecked_guarded"
                            | "talqor_intrinsic_vector_load_unchecked"
                    ) =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::VectorBoundsFastPath,
                        block.id,
                        Some(*dst),
                        "vector get lowered to backend fast-path intrinsic",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if matches!(
                        func.as_str(),
                        "talqor_intrinsic_vector_borrowed_slice_hit"
                            | "talqor_intrinsic_list_borrowed_slice_hit"
                    ) =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::BorrowedSliceLoop,
                        block.id,
                        Some(*dst),
                        "read-only loop recorded a borrowed slice region",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if func == "talqor_intrinsic_list_get_data_fused_i64" =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::FusedListElementLoad,
                        block.id,
                        Some(*dst),
                        "list element data loaded through fused typed path",
                    ));
                    records.push(hit(
                        OptimizationCandidateKind::TypedLocalContainer,
                        block.id,
                        Some(*dst),
                        "homogeneous i64 list consumed without tag load",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if func == "talqor_intrinsic_list_pipeline_fusion_hit" =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::ListPipelineFusion,
                        block.id,
                        Some(*dst),
                        "local list pipeline fused into producer loop",
                    ));
                    records.push(hit(
                        OptimizationCandidateKind::TypedLocalContainer,
                        block.id,
                        Some(*dst),
                        "homogeneous i64 pipeline consumed before materialization",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if func == "talqor_intrinsic_task_elision_hit" =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::AsyncReadyRewrite,
                        block.id,
                        Some(*dst),
                        "ready async task executed through sync shadow clone",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if func == "talqor_intrinsic_json_literal_specialization_hit" =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::JsonLiteralSpecialization,
                        block.id,
                        Some(*dst),
                        "constant JSON object literal specialized without runtime parse/dump",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if func == "talqor_intrinsic_list_push_reserved" =>
                {
                    records.push(hit(
                        OptimizationCandidateKind::ReservedListPush,
                        block.id,
                        Some(*dst),
                        "list push uses verified-capacity reserved helper",
                    ));
                }
                MirRValue::RuntimeCall { func, .. } if func == "talqor_list_get_data" => {
                    records.push(miss(
                        OptimizationCandidateKind::FusedListElementLoad,
                        OptimizationMissReason::LoopShapeUnsupported,
                        block.id,
                        Some(*dst),
                        "list data load did not become a fused typed element load",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if matches!(func.as_str(), "talqor_append" | "talqor_list_push") =>
                {
                    records.push(miss(
                        OptimizationCandidateKind::ReservedListPush,
                        OptimizationMissReason::RuntimeTypeMetadataUnstable,
                        block.id,
                        Some(*dst),
                        "list push could not prove reserved capacity",
                    ));
                }
                MirRValue::RuntimeCall { func, .. } if func.starts_with("talqor_iter_") => {
                    records.push(miss(
                        OptimizationCandidateKind::ListDirectIteration,
                        OptimizationMissReason::LoopShapeUnsupported,
                        block.id,
                        Some(*dst),
                        "iterator runtime call survived direct-iteration lowering",
                    ));
                }
                MirRValue::RuntimeCall { func, .. } if func.starts_with("talqor_brook_") => {
                    records.push(miss(
                        OptimizationCandidateKind::BrookResponseTemplate,
                        OptimizationMissReason::UnknownCallBarrier,
                        block.id,
                        Some(*dst),
                        "Brook helper kept the generic ownership-taking ABI",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if matches!(
                        func.as_str(),
                        "talqor_json_loads_object"
                            | "talqor_json_loads_array"
                            | "talqor_json_dumps_dict"
                            | "talqor_json_dumps_list"
                    ) =>
                {
                    records.push(miss(
                        OptimizationCandidateKind::JsonLiteralSpecialization,
                        OptimizationMissReason::MaterializationRequired,
                        block.id,
                        Some(*dst),
                        "JSON/text stdlib call still uses the runtime conversion path",
                    ));
                }
                MirRValue::RuntimeCall { func, .. }
                    if func.starts_with("talqor_task_") || func.starts_with("talqor_timer_") =>
                {
                    records.push(miss(
                        OptimizationCandidateKind::AsyncReadyRewrite,
                        OptimizationMissReason::EffectOrderingBarrier,
                        block.id,
                        Some(*dst),
                        "task runtime call survived ready-path rewriting",
                    ));
                }
                _ => {}
            }
        }
    }
    records
}

pub fn records_for_diagnostic_marker(
    marker: &str,
    block: BlockId,
    local: Option<LocalId>,
) -> Vec<OptimizationRecord> {
    match marker {
        "talqor_intrinsic_vector_borrowed_slice_hit"
        | "talqor_intrinsic_list_borrowed_slice_hit" => vec![hit(
            OptimizationCandidateKind::BorrowedSliceLoop,
            block,
            local,
            "read-only loop recorded a borrowed slice region",
        )],
        "talqor_intrinsic_list_pipeline_fusion_hit" => vec![
            hit(
                OptimizationCandidateKind::ListPipelineFusion,
                block,
                local,
                "local list pipeline fused into producer loop",
            ),
            hit(
                OptimizationCandidateKind::TypedLocalContainer,
                block,
                local,
                "homogeneous i64 pipeline consumed before materialization",
            ),
        ],
        "talqor_intrinsic_task_elision_hit" => vec![hit(
            OptimizationCandidateKind::AsyncReadyRewrite,
            block,
            local,
            "ready async task executed through sync shadow clone",
        )],
        "talqor_intrinsic_json_literal_specialization_hit" => vec![hit(
            OptimizationCandidateKind::JsonLiteralSpecialization,
            block,
            local,
            "constant JSON object literal specialized without runtime parse/dump",
        )],
        _ => Vec::new(),
    }
}

fn hit(
    candidate: OptimizationCandidateKind,
    block: BlockId,
    local: Option<LocalId>,
    detail: &str,
) -> OptimizationRecord {
    OptimizationRecord {
        outcome: OptimizationOutcome::Hit,
        candidate,
        reason: OptimizationMissReason::Applied,
        block,
        local,
        detail: detail.to_string(),
    }
}

fn miss(
    candidate: OptimizationCandidateKind,
    reason: OptimizationMissReason,
    block: BlockId,
    local: Option<LocalId>,
    detail: &str,
) -> OptimizationRecord {
    OptimizationRecord {
        outcome: OptimizationOutcome::Miss,
        candidate,
        reason,
        block,
        local,
        detail: detail.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal, MirOperand, MirTerminator};

    use super::*;

    #[test]
    fn reports_string_materialization_miss() {
        let func = MirFunction {
            name: "main".to_string(),
            sig: MirFuncSig {
                params: vec![],
                return_ty: TyKind::Void,
            },
            locals: vec![MirLocal {
                id: 0,
                name: "s".to_string(),
                ty: TyKind::String,
            }],
            blocks: vec![MirBlock {
                id: 0,
                stmts: vec![MirStmt::Assign(
                    0,
                    MirRValue::StrFromInt(MirOperand::ConstInt(7)),
                )],
                terminator: Some(MirTerminator::ReturnVoid),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let records = analyze_optimization_records(&func);

        assert_eq!(records.len(), 1);
        assert_eq!(records[0].outcome, OptimizationOutcome::Miss);
        assert_eq!(
            records[0].reason,
            OptimizationMissReason::MaterializationRequired
        );
    }
}
