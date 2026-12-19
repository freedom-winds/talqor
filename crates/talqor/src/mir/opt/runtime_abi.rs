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
        TyKind::Object | TyKind::Class(_) | TyKind::Enum(_) => RuntimeArgKind::ObjectPtr,
        TyKind::Nullable(inner) => {
            if inner.is_pointer() {
                kind_for_ty(inner)
            } else {
                RuntimeArgKind::RawI64
            }
        }
        TyKind::Tuple | TyKind::Tensor | TyKind::Closure | TyKind::Func { .. } | TyKind::PyObject => {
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

const fn is_heap_ptr_kind(kind: RuntimeArgKind) -> bool {
    matches!(
        kind,
        RuntimeArgKind::StringPtr
            | RuntimeArgKind::ListPtr
            | RuntimeArgKind::VectorPtr
            | RuntimeArgKind::DictPtr
            | RuntimeArgKind::TaskPtr
            | RuntimeArgKind::ObjectPtr
            | RuntimeArgKind::OpaquePtr
    )
}

/// Checks whether a single `arg_types[index]` entry satisfies `intrinsic`'s canonical parameter
/// type `expected`, allowing typed narrowing into `RawI64`-erased runtime-word slots (`#183`).
pub fn intrinsic_arg_matches(
    intrinsic: MirRuntimeIntrinsic,
    index: usize,
    actual: &TyKind,
    expected: &TyKind,
) -> bool {
    if actual.same_runtime_rep(expected) {
        return true;
    }
    let kind = kind_for_ty(actual);
    match (intrinsic, index) {
        (
            MirRuntimeIntrinsic::TypedListLoadI64
            | MirRuntimeIntrinsic::TypedListLoadF64
            | MirRuntimeIntrinsic::TypedListLoadPtr
            | MirRuntimeIntrinsic::TypedListStoreI64
            | MirRuntimeIntrinsic::TypedListStoreF64
            | MirRuntimeIntrinsic::TypedListStorePtr,
            0,
        ) => kind == RuntimeArgKind::ListPtr,
        (
            MirRuntimeIntrinsic::MemLoadI64
            | MirRuntimeIntrinsic::MemLoadF64
            | MirRuntimeIntrinsic::MemStoreI64
            | MirRuntimeIntrinsic::MemStoreF64
            | MirRuntimeIntrinsic::ObjLoadPtr
            | MirRuntimeIntrinsic::ObjStorePtr
            | MirRuntimeIntrinsic::PtrOffset,
            0,
        ) => is_heap_ptr_kind(kind),
        (MirRuntimeIntrinsic::StructBox, 0) | (MirRuntimeIntrinsic::StructUnbox, 0 | 1) => {
            kind == RuntimeArgKind::ObjectPtr
        }
        (MirRuntimeIntrinsic::TypedListStoreI64, 2) => kind == RuntimeArgKind::BoolI64,
        (MirRuntimeIntrinsic::ObjStorePtr | MirRuntimeIntrinsic::TypedListStorePtr, 3) => {
            is_heap_ptr_kind(kind)
        }
        _ => false,
    }
}

/// Checks whether a `ret_ty` entry satisfies `intrinsic`'s canonical return type `expected`,
/// allowing typed narrowing into `RawI64`-erased runtime-word results (`#183`).
pub fn intrinsic_ret_matches(
    intrinsic: MirRuntimeIntrinsic,
    actual: &TyKind,
    expected: &TyKind,
) -> bool {
    if actual.same_runtime_rep(expected) {
        return true;
    }
    let kind = kind_for_ty(actual);
    match intrinsic {
        MirRuntimeIntrinsic::TypedListLoadI64 => kind == RuntimeArgKind::BoolI64,
        MirRuntimeIntrinsic::ObjAllocFixed
        | MirRuntimeIntrinsic::StructBox
        | MirRuntimeIntrinsic::StructStackAlloc => kind == RuntimeArgKind::ObjectPtr,
        MirRuntimeIntrinsic::ObjLoadPtr | MirRuntimeIntrinsic::TypedListLoadPtr => {
            is_heap_ptr_kind(kind)
        }
        _ => false,
    }
}

pub fn signature_matches_intrinsic(
    intrinsic: MirRuntimeIntrinsic,
    arg_types: &[TyKind],
    ret_ty: &TyKind,
) -> bool {
    let expected_args = intrinsic.arg_types();
    let expected_ret = intrinsic.ret_ty();
    let actual_sig = signature_for_types(arg_types, ret_ty);
    let expected_sig = signature_for_types(&expected_args, &expected_ret);
    if actual_sig == expected_sig {
        return true;
    }
    arg_types.len() == expected_args.len()
        && arg_types
            .iter()
            .zip(expected_args.iter())
            .enumerate()
            .all(|(i, (a, e))| {
                actual_sig.args[i] == expected_sig.args[i]
                    || intrinsic_arg_matches(intrinsic, i, a, e)
            })
        && (actual_sig.ret == expected_sig.ret
            || intrinsic_ret_matches(intrinsic, ret_ty, &expected_ret))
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

    #[test]
    fn allows_typed_narrowing_for_erased_word_typed_list_and_obj_ptr_intrinsics() {
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::TypedListStoreI64,
            &[TyKind::list_of(TyKind::Int64), TyKind::Int64, TyKind::Int64, TyKind::Int64],
            &TyKind::Void,
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::TypedListStoreI64,
            &[TyKind::list_of(TyKind::Bool), TyKind::Int64, TyKind::Bool, TyKind::Int64],
            &TyKind::Void,
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::TypedListLoadI64,
            &[TyKind::list_of(TyKind::Bool), TyKind::Int64, TyKind::Int64],
            &TyKind::Bool,
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::TypedListStorePtr,
            &[
                TyKind::list_of(TyKind::Class("Node".into())),
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Class("Node".into()),
                TyKind::Int64,
                TyKind::Int64,
            ],
            &TyKind::Void,
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::TypedListLoadPtr,
            &[
                TyKind::list_of(TyKind::Class("Node".into())),
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
            ],
            &TyKind::Class("Node".into()),
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::ObjStorePtr,
            &[
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::list_of(TyKind::Int64),
                TyKind::Int64,
                TyKind::Int64,
            ],
            &TyKind::Void,
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::ObjLoadPtr,
            &[TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
            &TyKind::list_of(TyKind::Int64),
        ));
        assert!(!signature_matches_intrinsic(
            MirRuntimeIntrinsic::ObjStorePtr,
            &[
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Int64,
                TyKind::Float64,
                TyKind::Int64,
                TyKind::Int64,
            ],
            &TyKind::Void,
        ));
        assert!(!signature_matches_intrinsic(
            MirRuntimeIntrinsic::TypedListStoreI64,
            &[TyKind::Class("Node".into()), TyKind::Int64, TyKind::Int64, TyKind::Int64],
            &TyKind::Void,
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::ObjAllocFixed,
            &[TyKind::Int64, TyKind::Int64],
            &TyKind::Class("CycleNode".into()),
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::MemStoreI64,
            &[TyKind::Class("CycleNode".into()), TyKind::Int64, TyKind::Int64, TyKind::Int64],
            &TyKind::Void,
        ));
        assert!(signature_matches_intrinsic(
            MirRuntimeIntrinsic::MemLoadI64,
            &[TyKind::Class("CycleNode".into()), TyKind::Int64, TyKind::Int64],
            &TyKind::Int64,
        ));
        assert!(!signature_matches_intrinsic(
            MirRuntimeIntrinsic::ObjAllocFixed,
            &[TyKind::Int64, TyKind::Int64],
            &TyKind::list_of(TyKind::Int64),
        ));
        assert!(!signature_matches_intrinsic(
            MirRuntimeIntrinsic::MemStoreI64,
            &[TyKind::Float64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
            &TyKind::Void,
        ));
    }
}
