use crate::runtime;

use crate::mir::{MirOperand, MirRValue};

use super::intrinsic::MirRuntimeIntrinsic;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeEffect {
    Pure,
    ReadOnly,
    AllocOnly,
    RetainRelease,
    MayRaise,
    Impure,
}

pub fn classify_runtime_call(func: &str) -> RuntimeEffect {
    if let Some(intrinsic) = MirRuntimeIntrinsic::from_runtime_name(func) {
        return intrinsic.effect();
    }

    match func {
        "talqor_math_sqrt"
        | "talqor_math_sin"
        | "talqor_math_cos"
        | "talqor_math_tan"
        | "talqor_math_asin"
        | "talqor_math_acos"
        | "talqor_math_atan"
        | "talqor_math_atan2"
        | "talqor_math_log"
        | "talqor_math_log10"
        | "talqor_math_log2"
        | "talqor_math_exp"
        | "talqor_math_floor"
        | "talqor_math_ceil"
        | "talqor_math_round"
        | "talqor_math_abs_f64"
        | "talqor_math_abs_i64"
        | "talqor_math_min_i64"
        | "talqor_math_max_i64"
        | "talqor_math_min_f64"
        | "talqor_math_max_f64"
        | "talqor_int_cast"
        | "talqor_float_cast"
        | "talqor_int_decimal_len" => RuntimeEffect::Pure,

        "talqor_list_len"
        | "talqor_infer_erased_any_tag"
        | "talqor_list_get_tag"
        | "talqor_list_get_data"
        | "talqor_list_get_data_f64"
        | "talqor_tuple_len"
        | "talqor_tuple_get_tag"
        | "talqor_tuple_get_data"
        | "talqor_tuple_get_data_f64"
        | "talqor_dict_len"
        | "talqor_dict_get_tag"
        | "talqor_dict_get_data"
        | "talqor_dict_get_data_f64"
        | "talqor_str_len"
        | "talqor_str_byte_len"
        | "talqor_str_eq"
        | "talqor_str_contains"
        | "talqor_str_starts_with"
        | "talqor_str_ends_with"
        | "talqor_module_const_get_tag"
        | "talqor_vec_get"
        | "talqor_vec_len"
        | "talqor_vec_sum"
        | "talqor_vec_mean"
        | "talqor_vec_dot"
        | "talqor_vec_std" => RuntimeEffect::ReadOnly,

        "talqor_type_of"
        | "talqor_str_from_int"
        | "talqor_str_from_float"
        | "talqor_str_from_bool"
        | "talqor_str_concat"
        | "talqor_str_upper"
        | "talqor_str_lower"
        | "talqor_str_trim"
        | "talqor_str_replace"
        | "talqor_str_split"
        | "talqor_str_lit"
        | "talqor_obj_new"
        | "talqor_struct_new"
        | "talqor_list_new"
        | "talqor_list_with_capacity"
        | "talqor_typed_list_with_capacity"
        | "talqor_typed_list_fill_i64"
        | "talqor_typed_list_fill_f64"
        | "talqor_list_fill_dynamic"
        | "talqor_list_clone_to_dynamic"
        | "talqor_list_slice"
        | "talqor_tuple_new"
        | "talqor_dict_new"
        | "talqor_vec_new"
        | "talqor_vec_with_capacity"
        | "talqor_closure_new"
        | "talqor_range"
        | "talqor_vec_from_list"
        | "talqor_vec_add"
        | "talqor_vec_sub"
        | "talqor_vec_scale"
        | "talqor_tensor_zeros"
        | "talqor_tensor_ones"
        | "talqor_tensor_randn"
        | "talqor_tensor_from_list"
        | "talqor_tensor_from_list_grad" => RuntimeEffect::AllocOnly,

        "talqor_arc_retain" | "talqor_arc_release" => RuntimeEffect::RetainRelease,

        "talqor_raise"
        | "talqor_null_obj_error"
        | "talqor_negative_repeat_error"
        | "talqor_giveup"
        | "talqor_json_loads_object"
        | "talqor_json_loads_array"
        | "talqor_tensor_rank"
        | "talqor_tensor_numel"
        | "talqor_tensor_item"
        | "talqor_tensor_shape"
        | "talqor_py_to_int"
        | "talqor_py_to_float"
        | "talqor_py_to_str"
        | "talqor_py_to_bool"
        | "talqor_py_to_list"
        | "talqor_py_to_dict"
        | "talqor_list_clone_to_typed"
        | "talqor_list_cast_from_tagged"
        | "talqor_str_byte_at"
        | "talqor_str_byte_slice"
        | "talqor_str_byte_slice_checked"
        | "talqor_str_char_at" => RuntimeEffect::MayRaise,

        "talqor_list_set"
        | "talqor_list_set_f64"
        | "talqor_list_push"
        | "talqor_list_push_f64"
        | "talqor_typed_list_push_i64"
        | "talqor_typed_list_push_f64"
        | "talqor_typed_list_push_ptr"
        | "talqor_module_const_set"
        | "talqor_module_const_get"
        | "talqor_set_any_arg_tag"
        | "talqor_take_any_arg_tag"
        | "talqor_set_any_ret_tag"
        | "talqor_take_any_ret_tag"
        | "talqor_weak_downgrade"
        | "talqor_weak_load"
        | "talqor_obj_load_weak"
        | "talqor_obj_store_weak"
        | "talqor_intrinsic_obj_store_any"
        | "talqor_gc_collect"
        | "talqor_gc_collect_if_pending"
        | "talqor_sscc_oracle_bind"
        | "talqor_sscc_oracle_snapshot" => RuntimeEffect::Impure,

        _ if func.starts_with("talqor_io_")
            || func.starts_with("talqor_json_")
            || func.starts_with("talqor_py_")
            || func.starts_with("talqor_task_")
            || func.starts_with("talqor_timer_")
            || func.starts_with("talqor_brook_")
            || func.starts_with("talqor_write_")
            || func.starts_with("talqor_print_") =>
        {
            RuntimeEffect::Impure
        }

        _ => RuntimeEffect::Impure,
    }
}

pub fn try_fold_pure_runtime_call(func: &str, args: &[MirOperand]) -> Option<MirRValue> {
    if classify_runtime_call(func) != RuntimeEffect::Pure {
        return None;
    }

    let folded = match func {
        "talqor_math_sqrt" => unary_f64(args, f64::sqrt)?,
        "talqor_math_sin" => unary_f64(args, f64::sin)?,
        "talqor_math_cos" => unary_f64(args, f64::cos)?,
        "talqor_math_tan" => unary_f64(args, f64::tan)?,
        "talqor_math_asin" => unary_f64(args, f64::asin)?,
        "talqor_math_acos" => unary_f64(args, f64::acos)?,
        "talqor_math_atan" => unary_f64(args, f64::atan)?,
        "talqor_math_log" => unary_f64(args, f64::ln)?,
        "talqor_math_log10" => unary_f64(args, f64::log10)?,
        "talqor_math_log2" => unary_f64(args, f64::log2)?,
        "talqor_math_exp" => unary_f64(args, f64::exp)?,
        "talqor_math_floor" => unary_f64(args, f64::floor)?,
        "talqor_math_ceil" => unary_f64(args, f64::ceil)?,
        "talqor_math_round" => unary_f64(args, f64::round)?,
        "talqor_math_abs_f64" => unary_f64(args, f64::abs)?,
        "talqor_math_abs_i64" => unary_i64(args, i64::wrapping_abs)?,
        "talqor_math_min_i64" => binary_i64(args, i64::min)?,
        "talqor_math_max_i64" => binary_i64(args, i64::max)?,
        "talqor_math_min_f64" => binary_f64(args, f64::min)?,
        "talqor_math_max_f64" => binary_f64(args, f64::max)?,
        "talqor_math_atan2" => binary_f64(args, f64::atan2)?,
        "talqor_int_cast" => fold_int_cast(args)?,
        "talqor_float_cast" => fold_float_cast(args)?,
        _ => return None,
    };

    Some(MirRValue::Use(folded))
}

fn unary_i64(args: &[MirOperand], op: fn(i64) -> i64) -> Option<MirOperand> {
    match args {
        [MirOperand::ConstInt(value)] => Some(MirOperand::ConstInt(op(*value))),
        _ => None,
    }
}

fn unary_f64(args: &[MirOperand], op: fn(f64) -> f64) -> Option<MirOperand> {
    match args {
        [MirOperand::ConstFloat(value)] => Some(MirOperand::ConstFloat(op(*value))),
        _ => None,
    }
}

fn binary_i64(args: &[MirOperand], op: fn(i64, i64) -> i64) -> Option<MirOperand> {
    match args {
        [MirOperand::ConstInt(left), MirOperand::ConstInt(right)] => {
            Some(MirOperand::ConstInt(op(*left, *right)))
        }
        _ => None,
    }
}

fn binary_f64(args: &[MirOperand], op: fn(f64, f64) -> f64) -> Option<MirOperand> {
    match args {
        [MirOperand::ConstFloat(left), MirOperand::ConstFloat(right)] => {
            Some(MirOperand::ConstFloat(op(*left, *right)))
        }
        _ => None,
    }
}

fn fold_int_cast(args: &[MirOperand]) -> Option<MirOperand> {
    match args {
        [MirOperand::ConstInt(tag), MirOperand::ConstInt(data)] => match *tag {
            runtime::TAG_INT | runtime::TAG_BOOL => Some(MirOperand::ConstInt(*data)),
            _ => None,
        },
        [MirOperand::ConstInt(tag), MirOperand::ConstFloat(data)] if *tag == runtime::TAG_FLOAT => {
            Some(MirOperand::ConstInt(*data as i64))
        }
        [MirOperand::ConstInt(tag), MirOperand::ConstBool(data)] if *tag == runtime::TAG_BOOL => {
            Some(MirOperand::ConstInt(if *data { 1 } else { 0 }))
        }
        _ => None,
    }
}

fn fold_float_cast(args: &[MirOperand]) -> Option<MirOperand> {
    match args {
        [MirOperand::ConstInt(tag), MirOperand::ConstInt(data)] => match *tag {
            runtime::TAG_INT | runtime::TAG_BOOL => Some(MirOperand::ConstFloat(*data as f64)),
            _ => None,
        },
        [MirOperand::ConstInt(tag), MirOperand::ConstFloat(data)] if *tag == runtime::TAG_FLOAT => {
            Some(MirOperand::ConstFloat(*data))
        }
        [MirOperand::ConstInt(tag), MirOperand::ConstBool(data)] if *tag == runtime::TAG_BOOL => {
            Some(MirOperand::ConstFloat(if *data { 1.0 } else { 0.0 }))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classifies_typed_list_runtime_helpers_and_intrinsics() {
        for callee in [
            "talqor_typed_list_with_capacity",
            "talqor_typed_list_fill_i64",
            "talqor_typed_list_fill_f64",
            "talqor_list_fill_dynamic",
            "talqor_list_clone_to_dynamic",
        ] {
            assert_eq!(classify_runtime_call(callee), RuntimeEffect::AllocOnly);
        }
        for callee in ["talqor_list_clone_to_typed", "talqor_list_cast_from_tagged"] {
            assert_eq!(classify_runtime_call(callee), RuntimeEffect::MayRaise);
        }
        for callee in [
            "talqor_typed_list_push_i64",
            "talqor_typed_list_push_f64",
            "talqor_typed_list_push_ptr",
            "talqor_intrinsic_typed_list_store_i64",
            "talqor_intrinsic_typed_list_store_f64",
            "talqor_intrinsic_typed_list_store_ptr",
        ] {
            assert_eq!(classify_runtime_call(callee), RuntimeEffect::Impure);
        }
        for callee in [
            "talqor_intrinsic_typed_list_load_i64",
            "talqor_intrinsic_typed_list_load_f64",
            "talqor_intrinsic_typed_list_load_ptr",
        ] {
            assert_eq!(classify_runtime_call(callee), RuntimeEffect::ReadOnly);
        }
    }

    #[test]
    fn classifies_module_const_and_string_byte_runtime_helpers() {
        for callee in ["talqor_str_byte_len", "talqor_module_const_get_tag"] {
            assert_eq!(classify_runtime_call(callee), RuntimeEffect::ReadOnly);
        }
        for callee in [
            "talqor_str_byte_at",
            "talqor_str_byte_slice",
            "talqor_str_byte_slice_checked",
            "talqor_str_char_at",
        ] {
            assert_eq!(classify_runtime_call(callee), RuntimeEffect::MayRaise);
        }
        for callee in [
            "talqor_module_const_set",
            "talqor_module_const_get",
            "talqor_set_any_arg_tag",
            "talqor_take_any_arg_tag",
            "talqor_set_any_ret_tag",
            "talqor_take_any_ret_tag",
        ] {
            assert_eq!(classify_runtime_call(callee), RuntimeEffect::Impure);
        }
    }

    #[test]
    fn classifies_weak_reference_and_gc_collect_runtime_helpers_as_impure() {
        for callee in [
            "talqor_weak_downgrade",
            "talqor_weak_load",
            "talqor_obj_load_weak",
            "talqor_obj_store_weak",
            "talqor_intrinsic_obj_store_any",
            "talqor_gc_collect",
        ] {
            assert_eq!(classify_runtime_call(callee), RuntimeEffect::Impure);
            assert!(try_fold_pure_runtime_call(callee, &[]).is_none());
        }
    }
}
