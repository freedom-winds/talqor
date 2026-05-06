use crate::hir::TyKind;

use super::intrinsic::MirRuntimeIntrinsic;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuntimeArgKind {
    RawI64,
    RawF64,
    BoolI64,
    StringPtr,
    ListPtr,
    VectorPtr,
    DictPtr,
    TaskPtr,
    ObjectPtr,
    OpaquePtr,
    Void,
}

impl RuntimeArgKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::RawI64 => "RawI64",
            Self::RawF64 => "RawF64",
            Self::BoolI64 => "BoolI64",
            Self::StringPtr => "StringPtr",
            Self::ListPtr => "ListPtr",
            Self::VectorPtr => "VectorPtr",
            Self::DictPtr => "DictPtr",
            Self::TaskPtr => "TaskPtr",
            Self::ObjectPtr => "ObjectPtr",
            Self::OpaquePtr => "OpaquePtr",
            Self::Void => "Void",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeAbiSignature {
    pub args: Vec<RuntimeArgKind>,
    pub ret: RuntimeArgKind,
}

pub fn kind_for_ty(ty: TyKind) -> RuntimeArgKind {
    match ty {
        TyKind::Void | TyKind::None => RuntimeArgKind::Void,
        TyKind::Float64 => RuntimeArgKind::RawF64,
        TyKind::Bool => RuntimeArgKind::BoolI64,
        TyKind::String => RuntimeArgKind::StringPtr,
        TyKind::List | TyKind::Iterator => RuntimeArgKind::ListPtr,
        TyKind::Vector => RuntimeArgKind::VectorPtr,
        TyKind::Dict => RuntimeArgKind::DictPtr,
        TyKind::Task => RuntimeArgKind::TaskPtr,
        TyKind::Object => RuntimeArgKind::ObjectPtr,
        TyKind::Tuple | TyKind::Tensor | TyKind::Closure | TyKind::PyObject => {
            RuntimeArgKind::OpaquePtr
        }
        _ => RuntimeArgKind::RawI64,
    }
}

pub fn signature_for_types(args: &[TyKind], ret: TyKind) -> RuntimeAbiSignature {
    RuntimeAbiSignature {
        args: args.iter().copied().map(kind_for_ty).collect(),
        ret: kind_for_ty(ret),
    }
}

pub fn intrinsic_signature(intrinsic: MirRuntimeIntrinsic) -> RuntimeAbiSignature {
    signature_for_types(intrinsic.arg_types(), intrinsic.ret_ty())
}

pub fn signature_matches_intrinsic(
    intrinsic: MirRuntimeIntrinsic,
    arg_types: &[TyKind],
    ret_ty: TyKind,
) -> bool {
    signature_for_types(arg_types, ret_ty) == intrinsic_signature(intrinsic)
}

pub fn display_signature(sig: &RuntimeAbiSignature) -> String {
    let args = sig
        .args
        .iter()
        .map(|kind| kind.label())
        .collect::<Vec<_>>()
        .join(", ");
    format!("({args}) -> {}", sig.ret.label())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_pointer_kinds_without_changing_c_abi_width() {
        let sig = intrinsic_signature(MirRuntimeIntrinsic::VectorGetUncheckedGuarded);
        assert_eq!(
            sig.args,
            vec![RuntimeArgKind::VectorPtr, RuntimeArgKind::RawI64]
        );
        assert_eq!(sig.ret, RuntimeArgKind::RawF64);
        assert_eq!(display_signature(&sig), "(VectorPtr, RawI64) -> RawF64");
    }

    #[test]
    fn detects_backend_signature_mismatch_at_metadata_level() {
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::ListGetDataFusedI64,
            &[TyKind::List, TyKind::Int64],
            TyKind::Int64
        ));
        assert!(!signature_matches_intrinsic(
            MirRuntimeIntrinsic::ListGetDataFusedI64,
            &[TyKind::Int64, TyKind::Int64],
            TyKind::Int64
        ));
    }
}
