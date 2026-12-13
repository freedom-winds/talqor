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

pub fn kind_for_ty(ty: &TyKind) -> RuntimeArgKind {
    match ty {
        TyKind::Void | TyKind::None => RuntimeArgKind::Void,
        TyKind::Float64 => RuntimeArgKind::RawF64,
        TyKind::Bool => RuntimeArgKind::BoolI64,
        TyKind::String => RuntimeArgKind::StringPtr,
        TyKind::List(_) | TyKind::Iterator => RuntimeArgKind::ListPtr,
        TyKind::Vector => RuntimeArgKind::VectorPtr,
        TyKind::Dict => RuntimeArgKind::DictPtr,
        TyKind::Task => RuntimeArgKind::TaskPtr,
        TyKind::Object | TyKind::Class(_) => RuntimeArgKind::ObjectPtr,
        TyKind::Nullable(inner) => {
            if inner.is_pointer() {
                kind_for_ty(inner)
            } else {
                RuntimeArgKind::RawI64
            }
        }
        TyKind::Tuple | TyKind::Tensor | TyKind::Closure | TyKind::PyObject => {
            RuntimeArgKind::OpaquePtr
        }
        TyKind::Int64 | TyKind::Any | TyKind::Exception => RuntimeArgKind::RawI64,
    }
}

pub fn signature_for_types(args: &[TyKind], ret: &TyKind) -> RuntimeAbiSignature {
    RuntimeAbiSignature {
        args: args.iter().map(kind_for_ty).collect(),
        ret: kind_for_ty(ret),
    }
}

pub fn intrinsic_signature(intrinsic: MirRuntimeIntrinsic) -> RuntimeAbiSignature {
    let args = intrinsic.arg_types();
    let ret = intrinsic.ret_ty();
    signature_for_types(&args, &ret)
}

pub fn signature_matches_intrinsic(
    intrinsic: MirRuntimeIntrinsic,
    arg_types: &[TyKind],
    ret_ty: &TyKind,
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
        let sig = intrinsic_signature(MirRuntimeIntrinsic::VectorLoadUnchecked);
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
            &[TyKind::untyped_list(), TyKind::Int64],
            &TyKind::Int64
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::ListGetDataFusedI64,
            &[TyKind::list_of(TyKind::Int64), TyKind::Int64],
            &TyKind::Int64
        ));
        assert!(!signature_matches_intrinsic(
            MirRuntimeIntrinsic::ListGetDataFusedI64,
            &[TyKind::Int64, TyKind::Int64],
            &TyKind::Int64
        ));
        assert_eq!(
            kind_for_ty(&TyKind::Class("Point".to_string())),
            RuntimeArgKind::ObjectPtr
        );
        assert_eq!(kind_for_ty(&TyKind::Any), RuntimeArgKind::RawI64);
        assert_eq!(
            kind_for_ty(&TyKind::nullable(TyKind::Int64)),
            RuntimeArgKind::RawI64
        );
    }
}
