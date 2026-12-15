//! Tensor runtime, backend adapters, and autograd core for Talqor 2.0.
//!
//! This module is included from `runtime.rs` and re-exported there.

use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

use super::*;

pub const TENSOR_DTYPE_F32: i64 = 1;
pub const TENSOR_DTYPE_F64: i64 = 2;
pub const TENSOR_DTYPE_I32: i64 = 3;
pub const TENSOR_DTYPE_I64: i64 = 4;
pub const TENSOR_DTYPE_BOOL: i64 = 5;

pub const TENSOR_DEVICE_CPU: i64 = 0;

pub const TENSOR_BACKEND_CPU_REF: i64 = 0;
pub const TENSOR_BACKEND_ATEN: i64 = 1;
pub const TENSOR_BACKEND_ONNXRUNTIME: i64 = 2;

#[derive(Clone, Debug)]
pub struct TalqorTensorStorage {
    pub ref_count: i64,
    pub backend: i64,
    pub device: i64,
    pub data: Vec<f64>,
}

#[derive(Clone, Debug)]
enum TensorGradFn {
    None,
    Add {
        a: i64,
        b: i64,
    },
    Sub {
        a: i64,
        b: i64,
    },
    Mul {
        a: i64,
        b: i64,
    },
    Div {
        a: i64,
        b: i64,
    },
    Scale {
        input: i64,
        scale: f64,
    },
    MatMul {
        a: i64,
        b: i64,
        m: usize,
        k: usize,
        n: usize,
    },
    Mean {
        input: i64,
        n: usize,
    },
    Relu {
        input: i64,
        mask: Vec<u8>,
    },
    Sigmoid {
        input: i64,
        output: Vec<f64>,
    },
    Softmax {
        input: i64,
        output: Vec<f64>,
        rows: usize,
        cols: usize,
    },
    Gelu {
        input: i64,
        input_cache: Vec<f64>,
    },
    Dropout {
        input: i64,
        mask: Vec<f64>,
        scale: f64,
    },
    Embedding {
        weights: i64,
        indices: Vec<usize>,
        vocab: usize,
        dim: usize,
    },
    LayerNorm {
        input: i64,
        gamma: i64,
        beta: i64,
        y_norm: Vec<f64>,
        inv_std: Vec<f64>,
        batch: usize,
        features: usize,
    },
    RmsNorm {
        input: i64,
        weight: i64,
        normalized: Vec<f64>,
        rms: Vec<f64>,
        batch: usize,
        features: usize,
    },
    Conv2dValid {
        input: i64,
        kernel: i64,
        in_h: usize,
        in_w: usize,
        k_h: usize,
        k_w: usize,
        out_h: usize,
        out_w: usize,
    },
    Mse {
        pred: i64,
        target: i64,
        diff: Vec<f64>,
        n: usize,
    },
    Bce {
        pred: i64,
        target: i64,
        pred_cache: Vec<f64>,
        target_cache: Vec<f64>,
        n: usize,
    },
    CrossEntropy {
        logits: i64,
        target: i64,
        probs: Vec<f64>,
        target_data: Vec<f64>,
        batch: usize,
        classes: usize,
    },
    Reshape {
        input: i64,
        input_shape: Vec<i64>,
    },
    Transpose2D {
        input: i64,
        rows: usize,
        cols: usize,
    },
}

pub struct TalqorTensor {
    pub ref_count: i64,
    pub dtype: i64,
    pub rank: i64,
    pub shape: Vec<i64>,
    pub stride: Vec<i64>,
    pub device: i64,
    pub backend: i64,
    pub storage_ptr: i64,
    pub offset: i64,
    pub requires_grad: i64,
    pub grad_data: Option<Vec<f64>>,
    grad_fn: TensorGradFn,
    pub version_counter: u64,
}

#[derive(Clone)]
struct TensorCore {
    shape: Vec<i64>,
    data: Vec<f64>,
    dtype: i64,
    device: i64,
}

#[derive(Clone, Copy)]
enum TensorBinaryOp {
    Add,
    Sub,
    Mul,
    Div,
}

trait TensorBackendAdapter: Sync {
    fn kind(&self) -> i64;
    fn create_from_data(
        &self,
        shape: &[i64],
        data: Vec<f64>,
        dtype: i64,
        device: i64,
    ) -> Result<TensorCore, String>;
    fn binary(
        &self,
        op: TensorBinaryOp,
        lhs: &TensorCore,
        rhs: &TensorCore,
    ) -> Result<TensorCore, String>;
    fn scale(&self, value: &TensorCore, scale: f64) -> Result<TensorCore, String>;
    fn matmul(&self, lhs: &TensorCore, rhs: &TensorCore) -> Result<TensorCore, String>;
    fn mean(&self, value: &TensorCore) -> Result<TensorCore, String>;
    fn relu(&self, value: &TensorCore) -> Result<(TensorCore, Vec<u8>), String>;
    fn sigmoid(&self, value: &TensorCore) -> Result<(TensorCore, Vec<f64>), String>;
    fn conv2d_valid(&self, input: &TensorCore, kernel: &TensorCore) -> Result<TensorCore, String>;
}

struct CpuReferenceBackend;
struct AtenBackend;
struct OnnxRuntimeBackend;

static CPU_BACKEND: CpuReferenceBackend = CpuReferenceBackend;
static ATEN_BACKEND: AtenBackend = AtenBackend;
static ONNX_BACKEND: OnnxRuntimeBackend = OnnxRuntimeBackend;

impl TensorBackendAdapter for CpuReferenceBackend {
    fn kind(&self) -> i64 {
        TENSOR_BACKEND_CPU_REF
    }

    fn create_from_data(
        &self,
        shape: &[i64],
        data: Vec<f64>,
        dtype: i64,
        device: i64,
    ) -> Result<TensorCore, String> {
        let expected = checked_numel(shape)?;
        if expected != data.len() {
            return Err(format!(
                "tensor data length mismatch: expected {}, got {}",
                expected,
                data.len()
            ));
        }
        Ok(TensorCore {
            shape: shape.to_vec(),
            data,
            dtype,
            device,
        })
    }

    fn binary(
        &self,
        op: TensorBinaryOp,
        lhs: &TensorCore,
        rhs: &TensorCore,
    ) -> Result<TensorCore, String> {
        if lhs.shape != rhs.shape {
            return Err("tensor binary op requires identical shapes".to_string());
        }
        let mut out = Vec::with_capacity(lhs.data.len());
        for (a, b) in lhs.data.iter().zip(rhs.data.iter()) {
            let value = match op {
                TensorBinaryOp::Add => *a + *b,
                TensorBinaryOp::Sub => *a - *b,
                TensorBinaryOp::Mul => *a * *b,
                TensorBinaryOp::Div => {
                    if *b == 0.0 {
                        0.0
                    } else {
                        *a / *b
                    }
                }
            };
            out.push(value);
        }
        Ok(TensorCore {
            shape: lhs.shape.clone(),
            data: out,
            dtype: lhs.dtype,
            device: lhs.device,
        })
    }

    fn scale(&self, value: &TensorCore, scale: f64) -> Result<TensorCore, String> {
        let out = value.data.iter().map(|v| *v * scale).collect::<Vec<_>>();
        Ok(TensorCore {
            shape: value.shape.clone(),
            data: out,
            dtype: value.dtype,
            device: value.device,
        })
    }

    fn matmul(&self, lhs: &TensorCore, rhs: &TensorCore) -> Result<TensorCore, String> {
        if lhs.shape.len() != 2 || rhs.shape.len() != 2 {
            return Err("tensor_matmul expects rank-2 tensors".to_string());
        }
        if lhs.shape[0] <= 0 || lhs.shape[1] <= 0 || rhs.shape[0] <= 0 || rhs.shape[1] <= 0 {
            return Err(format!(
                "tensor_matmul dimensions must be > 0: lhs {:?}, rhs {:?}",
                lhs.shape, rhs.shape
            ));
        }
        let m = lhs.shape[0] as usize;
        let k = lhs.shape[1] as usize;
        let rk = rhs.shape[0] as usize;
        let n = rhs.shape[1] as usize;
        if k != rk {
            return Err(format!(
                "tensor_matmul shape mismatch: lhs {:?}, rhs {:?}",
                lhs.shape, rhs.shape
            ));
        }
        let lhs_expected = m
            .checked_mul(k)
            .ok_or_else(|| "tensor_matmul lhs numel overflow".to_string())?;
        let rhs_expected = k
            .checked_mul(n)
            .ok_or_else(|| "tensor_matmul rhs numel overflow".to_string())?;
        let out_len = m
            .checked_mul(n)
            .filter(|&len| len <= MAX_TENSOR_NUMEL)
            .ok_or_else(|| "tensor_matmul output numel overflow".to_string())?;
        if lhs.data.len() != lhs_expected || rhs.data.len() != rhs_expected {
            return Err(format!(
                "tensor_matmul data length mismatch: lhs {}/{}, rhs {}/{}",
                lhs.data.len(),
                lhs_expected,
                rhs.data.len(),
                rhs_expected
            ));
        }
        let mut out = vec![0.0; out_len];
        for i in 0..m {
            for j in 0..n {
                let mut acc = 0.0;
                for kk in 0..k {
                    acc += lhs.data[i * k + kk] * rhs.data[kk * n + j];
                }
                out[i * n + j] = acc;
            }
        }
        Ok(TensorCore {
            shape: vec![m as i64, n as i64],
            data: out,
            dtype: lhs.dtype,
            device: lhs.device,
        })
    }

    fn mean(&self, value: &TensorCore) -> Result<TensorCore, String> {
        if value.data.is_empty() {
            return Ok(TensorCore {
                shape: vec![1],
                data: vec![0.0],
                dtype: value.dtype,
                device: value.device,
            });
        }
        let sum = value.data.iter().copied().sum::<f64>();
        Ok(TensorCore {
            shape: vec![1],
            data: vec![sum / value.data.len() as f64],
            dtype: value.dtype,
            device: value.device,
        })
    }

    fn relu(&self, value: &TensorCore) -> Result<(TensorCore, Vec<u8>), String> {
        let mut out = Vec::with_capacity(value.data.len());
        let mut mask = Vec::with_capacity(value.data.len());
        for v in &value.data {
            if *v > 0.0 {
                out.push(*v);
                mask.push(1);
            } else {
                out.push(0.0);
                mask.push(0);
            }
        }
        Ok((
            TensorCore {
                shape: value.shape.clone(),
                data: out,
                dtype: value.dtype,
                device: value.device,
            },
            mask,
        ))
    }

    fn sigmoid(&self, value: &TensorCore) -> Result<(TensorCore, Vec<f64>), String> {
        let mut out = Vec::with_capacity(value.data.len());
        for v in &value.data {
            out.push(1.0 / (1.0 + (-*v).exp()));
        }
        Ok((
            TensorCore {
                shape: value.shape.clone(),
                data: out.clone(),
                dtype: value.dtype,
                device: value.device,
            },
            out,
        ))
    }

    fn conv2d_valid(&self, input: &TensorCore, kernel: &TensorCore) -> Result<TensorCore, String> {
        if input.shape.len() != 2 || kernel.shape.len() != 2 {
            return Err("tensor_conv2d_valid expects rank-2 input and kernel".to_string());
        }
        if input.shape[0] <= 0
            || input.shape[1] <= 0
            || kernel.shape[0] <= 0
            || kernel.shape[1] <= 0
        {
            return Err(format!(
                "tensor_conv2d_valid dimensions must be > 0: input {:?}, kernel {:?}",
                input.shape, kernel.shape
            ));
        }
        let in_h = input.shape[0] as usize;
        let in_w = input.shape[1] as usize;
        let k_h = kernel.shape[0] as usize;
        let k_w = kernel.shape[1] as usize;
        if in_h < k_h || in_w < k_w {
            return Err("tensor_conv2d_valid kernel larger than input".to_string());
        }
        let in_expected = in_h
            .checked_mul(in_w)
            .ok_or_else(|| "tensor_conv2d_valid input numel overflow".to_string())?;
        let k_expected = k_h
            .checked_mul(k_w)
            .ok_or_else(|| "tensor_conv2d_valid kernel numel overflow".to_string())?;
        if input.data.len() != in_expected || kernel.data.len() != k_expected {
            return Err(format!(
                "tensor_conv2d_valid data length mismatch: input {}/{}, kernel {}/{}",
                input.data.len(),
                in_expected,
                kernel.data.len(),
                k_expected
            ));
        }
        let out_h = (in_h - k_h)
            .checked_add(1)
            .ok_or_else(|| "tensor_conv2d_valid output height overflow".to_string())?;
        let out_w = (in_w - k_w)
            .checked_add(1)
            .ok_or_else(|| "tensor_conv2d_valid output width overflow".to_string())?;
        let out_len = out_h
            .checked_mul(out_w)
            .filter(|&len| len <= MAX_TENSOR_NUMEL)
            .ok_or_else(|| "tensor_conv2d_valid output numel overflow".to_string())?;
        let mut out = vec![0.0; out_len];
        for oy in 0..out_h {
            for ox in 0..out_w {
                let mut acc = 0.0;
                for ky in 0..k_h {
                    for kx in 0..k_w {
                        let iv = input.data[(oy + ky) * in_w + (ox + kx)];
                        let kv = kernel.data[ky * k_w + kx];
                        acc += iv * kv;
                    }
                }
                out[oy * out_w + ox] = acc;
            }
        }
        Ok(TensorCore {
            shape: vec![out_h as i64, out_w as i64],
            data: out,
            dtype: input.dtype,
            device: input.device,
        })
    }
}

impl TensorBackendAdapter for AtenBackend {
    fn kind(&self) -> i64 {
        TENSOR_BACKEND_ATEN
    }

    fn create_from_data(
        &self,
        shape: &[i64],
        data: Vec<f64>,
        dtype: i64,
        device: i64,
    ) -> Result<TensorCore, String> {
        CPU_BACKEND.create_from_data(shape, data, dtype, device)
    }

    fn binary(
        &self,
        op: TensorBinaryOp,
        lhs: &TensorCore,
        rhs: &TensorCore,
    ) -> Result<TensorCore, String> {
        CPU_BACKEND.binary(op, lhs, rhs)
    }

    fn scale(&self, value: &TensorCore, scale: f64) -> Result<TensorCore, String> {
        CPU_BACKEND.scale(value, scale)
    }

    fn matmul(&self, lhs: &TensorCore, rhs: &TensorCore) -> Result<TensorCore, String> {
        CPU_BACKEND.matmul(lhs, rhs)
    }

    fn mean(&self, value: &TensorCore) -> Result<TensorCore, String> {
        CPU_BACKEND.mean(value)
    }

    fn relu(&self, value: &TensorCore) -> Result<(TensorCore, Vec<u8>), String> {
        CPU_BACKEND.relu(value)
    }

    fn sigmoid(&self, value: &TensorCore) -> Result<(TensorCore, Vec<f64>), String> {
        CPU_BACKEND.sigmoid(value)
    }

    fn conv2d_valid(&self, input: &TensorCore, kernel: &TensorCore) -> Result<TensorCore, String> {
        CPU_BACKEND.conv2d_valid(input, kernel)
    }
}

impl TensorBackendAdapter for OnnxRuntimeBackend {
    fn kind(&self) -> i64 {
        TENSOR_BACKEND_ONNXRUNTIME
    }

    fn create_from_data(
        &self,
        shape: &[i64],
        data: Vec<f64>,
        dtype: i64,
        device: i64,
    ) -> Result<TensorCore, String> {
        CPU_BACKEND.create_from_data(shape, data, dtype, device)
    }

    fn binary(
        &self,
        op: TensorBinaryOp,
        lhs: &TensorCore,
        rhs: &TensorCore,
    ) -> Result<TensorCore, String> {
        CPU_BACKEND.binary(op, lhs, rhs)
    }

    fn scale(&self, value: &TensorCore, scale: f64) -> Result<TensorCore, String> {
        CPU_BACKEND.scale(value, scale)
    }

    fn matmul(&self, lhs: &TensorCore, rhs: &TensorCore) -> Result<TensorCore, String> {
        CPU_BACKEND.matmul(lhs, rhs)
    }

    fn mean(&self, value: &TensorCore) -> Result<TensorCore, String> {
        CPU_BACKEND.mean(value)
    }

    fn relu(&self, value: &TensorCore) -> Result<(TensorCore, Vec<u8>), String> {
        CPU_BACKEND.relu(value)
    }

    fn sigmoid(&self, value: &TensorCore) -> Result<(TensorCore, Vec<f64>), String> {
        CPU_BACKEND.sigmoid(value)
    }

    fn conv2d_valid(&self, input: &TensorCore, kernel: &TensorCore) -> Result<TensorCore, String> {
        CPU_BACKEND.conv2d_valid(input, kernel)
    }
}

fn get_backend_adapter(kind: i64) -> Result<&'static dyn TensorBackendAdapter, String> {
    match kind {
        TENSOR_BACKEND_CPU_REF => Ok(&CPU_BACKEND),
        TENSOR_BACKEND_ATEN => Ok(&ATEN_BACKEND),
        TENSOR_BACKEND_ONNXRUNTIME => Ok(&ONNX_BACKEND),
        _ => Err(format!("unknown tensor backend kind {}", kind)),
    }
}

fn parse_backend_name(name: &str) -> Option<i64> {
    match name.to_ascii_lowercase().as_str() {
        "cpu" | "cpu-ref" | "backend-cpu" => Some(TENSOR_BACKEND_CPU_REF),
        "aten" | "backend-aten" | "libtorch" => Some(TENSOR_BACKEND_ATEN),
        "onnx" | "onnxruntime" | "backend-onnxruntime" => Some(TENSOR_BACKEND_ONNXRUNTIME),
        _ => None,
    }
}

fn backend_name(kind: i64) -> &'static str {
    match kind {
        TENSOR_BACKEND_CPU_REF => "cpu-ref",
        TENSOR_BACKEND_ATEN => "backend-aten",
        TENSOR_BACKEND_ONNXRUNTIME => "backend-onnxruntime",
        _ => "unknown",
    }
}

fn parse_device_name(name: &str) -> Option<i64> {
    let lower = name.to_ascii_lowercase();
    if lower == "cpu" {
        return Some(TENSOR_DEVICE_CPU);
    }
    if let Some(rest) = lower.strip_prefix("cuda:") {
        if let Ok(index) = rest.parse::<i64>() {
            if index >= 0 {
                // Reserve a compact non-cpu id range for cuda slots.
                return Some(1000 + index);
            }
        }
    }
    None
}

fn device_name(device: i64) -> &'static str {
    match device {
        TENSOR_DEVICE_CPU => "cpu",
        _ => "unknown",
    }
}

fn default_backend_cell() -> &'static Mutex<i64> {
    static CELL: OnceLock<Mutex<i64>> = OnceLock::new();
    CELL.get_or_init(|| Mutex::new(TENSOR_BACKEND_ATEN))
}

fn get_default_backend() -> i64 {
    match default_backend_cell().lock() {
        Ok(guard) => *guard,
        Err(poisoned) => *poisoned.into_inner(),
    }
}

fn set_default_backend(kind: i64) {
    if let Ok(mut guard) = default_backend_cell().lock() {
        *guard = kind;
    }
}

const MAX_TENSOR_NUMEL: usize = (isize::MAX as usize) / std::mem::size_of::<f64>();

fn checked_numel(shape: &[i64]) -> Result<usize, String> {
    if shape.is_empty() {
        return Ok(1);
    }
    let mut total: usize = 1;
    for &dim in shape {
        if dim <= 0 {
            return Err(format!("tensor shape dimension must be > 0, got {}", dim));
        }
        let d = usize::try_from(dim).map_err(|_| "tensor numel overflow".to_string())?;
        total = total
            .checked_mul(d)
            .filter(|&n| n <= MAX_TENSOR_NUMEL)
            .ok_or_else(|| "tensor numel overflow".to_string())?;
    }
    Ok(total)
}

fn try_contiguous_stride(shape: &[i64]) -> Option<Vec<i64>> {
    if shape.is_empty() {
        return Some(vec![]);
    }
    let mut stride = vec![0_i64; shape.len()];
    let mut running = 1_i64;
    for i in (0..shape.len()).rev() {
        if shape[i] <= 0 {
            return None;
        }
        stride[i] = running;
        running = running.checked_mul(shape[i])?;
    }
    Some(stride)
}

fn contiguous_stride(shape: &[i64]) -> Vec<i64> {
    if shape.is_empty() {
        return vec![];
    }
    let mut stride = vec![0_i64; shape.len()];
    let mut running = 1_i64;
    for i in (0..shape.len()).rev() {
        stride[i] = running;
        running = running.saturating_mul(shape[i]);
    }
    stride
}

fn lcg_next_unit(state: &mut u64) -> f64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    ((*state >> 11) as f64) / ((1_u64 << 53) as f64)
}

fn tensor_storage_retain(ptr: i64) {
    if ptr == 0 {
        return;
    }
    let storage = unsafe { &mut *(ptr as *mut TalqorTensorStorage) };
    storage.ref_count += 1;
}

fn tensor_storage_release(ptr: i64) {
    if ptr == 0 {
        return;
    }
    let storage = unsafe { &mut *(ptr as *mut TalqorTensorStorage) };
    storage.ref_count -= 1;
    if storage.ref_count <= 0 {
        unsafe {
            drop(Box::from_raw(ptr as *mut TalqorTensorStorage));
        }
    }
}

fn grad_parents(grad_fn: &TensorGradFn) -> Vec<i64> {
    match grad_fn {
        TensorGradFn::None => Vec::new(),
        TensorGradFn::Add { a, b }
        | TensorGradFn::Sub { a, b }
        | TensorGradFn::Mul { a, b }
        | TensorGradFn::Div { a, b }
        | TensorGradFn::MatMul { a, b, .. } => vec![*a, *b],
        TensorGradFn::Scale { input, .. }
        | TensorGradFn::Mean { input, .. }
        | TensorGradFn::Relu { input, .. }
        | TensorGradFn::Sigmoid { input, .. }
        | TensorGradFn::Softmax { input, .. }
        | TensorGradFn::Gelu { input, .. }
        | TensorGradFn::Dropout { input, .. }
        | TensorGradFn::Reshape { input, .. }
        | TensorGradFn::Transpose2D { input, .. } => vec![*input],
        TensorGradFn::Embedding { weights, .. } => vec![*weights],
        TensorGradFn::LayerNorm {
            input, gamma, beta, ..
        } => vec![*input, *gamma, *beta],
        TensorGradFn::RmsNorm { input, weight, .. } => vec![*input, *weight],
        TensorGradFn::Conv2dValid { input, kernel, .. } => vec![*input, *kernel],
        TensorGradFn::Mse { pred, target, .. }
        | TensorGradFn::Bce { pred, target, .. }
        | TensorGradFn::CrossEntropy {
            logits: pred,
            target,
            ..
        } => vec![*pred, *target],
    }
}

fn retain_grad_parents(grad_fn: &TensorGradFn) {
    for parent in grad_parents(grad_fn) {
        talqor_arc_retain(TAG_TENSOR, parent);
    }
}

fn release_grad_parents(grad_fn: &TensorGradFn) {
    for parent in grad_parents(grad_fn) {
        talqor_arc_release(TAG_TENSOR, parent);
    }
}

pub(super) fn talqor_tensor_retain_internal(ptr: i64) {
    if ptr == 0 {
        return;
    }
    let tensor = unsafe { &mut *(ptr as *mut TalqorTensor) };
    tensor.ref_count += 1;
}

pub(super) fn talqor_tensor_retain_n_internal(ptr: i64, n: i64) {
    if ptr == 0 || n <= 0 {
        return;
    }
    let tensor = unsafe { &mut *(ptr as *mut TalqorTensor) };
    tensor.ref_count += n;
}

pub(super) fn talqor_tensor_release_internal(ptr: i64) {
    if ptr == 0 {
        return;
    }
    let tensor = unsafe { &mut *(ptr as *mut TalqorTensor) };
    tensor.ref_count -= 1;
    if tensor.ref_count <= 0 {
        release_grad_parents(&tensor.grad_fn);
        if tensor.storage_ptr != 0 {
            tensor_storage_release(tensor.storage_ptr);
            tensor.storage_ptr = 0;
        }
        unsafe {
            drop(Box::from_raw(ptr as *mut TalqorTensor));
        }
    }
}

fn list_to_i64_vec(ptr: i64) -> Vec<i64> {
    if ptr == 0 {
        return Vec::new();
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    match list.elem_tag {
        TAG_INT => slice.to_vec(),
        TAG_FLOAT => slice
            .iter()
            .map(|&bits| f64::from_bits(bits as u64) as i64)
            .collect(),
        TAG_BOOL => slice.iter().map(|&v| i64::from(v != 0)).collect(),
        LIST_ELEM_DYNAMIC => slice
            .iter()
            .enumerate()
            .map(|(i, &raw)| match talqor_list_tag_at(list, i, raw) {
                TAG_INT => raw,
                TAG_FLOAT => f64::from_bits(raw as u64) as i64,
                TAG_BOOL => i64::from(raw != 0),
                _ => 0,
            })
            .collect(),
        _ => vec![0; slice.len()],
    }
}

fn list_to_f64_vec(ptr: i64) -> Vec<f64> {
    if ptr == 0 {
        return Vec::new();
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let slice = talqor_list_data_slice(list);
    match list.elem_tag {
        TAG_FLOAT => slice
            .iter()
            .map(|&bits| f64::from_bits(bits as u64))
            .collect(),
        TAG_INT => slice.iter().map(|&v| v as f64).collect(),
        TAG_BOOL => slice
            .iter()
            .map(|&v| if v != 0 { 1.0 } else { 0.0 })
            .collect(),
        LIST_ELEM_DYNAMIC => (0..slice.len())
            .map(|i| list_number_to_f64(list, i))
            .collect(),
        _ => vec![0.0; slice.len()],
    }
}

fn vec_i64_to_list(values: &[i64]) -> i64 {
    let mut data = values.to_vec();
    note_allocation(size_of::<TalqorList>() + data.capacity() * size_of::<i64>());
    let len = data.len() as i64;
    let data_ptr = data.as_mut_ptr();
    let cap = data.capacity() as i64;
    let list = Box::new(TalqorList {
        ref_count: 1,
        len,
        data_ptr,
        cap,
        elem_tag: TAG_INT,
        tags: Vec::new(),
        data,
        is_static_typed: true,
        gc_buffered: false,
    });
    register_live_list(Box::into_raw(list) as i64)
}

fn vec_f64_to_list(values: &[f64]) -> i64 {
    let mut data: Vec<i64> = values.iter().map(|v| v.to_bits() as i64).collect();
    note_allocation(size_of::<TalqorList>() + data.capacity() * size_of::<i64>());
    let len = data.len() as i64;
    let data_ptr = data.as_mut_ptr();
    let cap = data.capacity() as i64;
    let list = Box::new(TalqorList {
        ref_count: 1,
        len,
        data_ptr,
        cap,
        elem_tag: TAG_FLOAT,
        tags: Vec::new(),
        data,
        is_static_typed: true,
        gc_buffered: false,
    });
    register_live_list(Box::into_raw(list) as i64)
}

fn tensor_is_contiguous(tensor: &TalqorTensor) -> bool {
    tensor.offset == 0
        && try_contiguous_stride(&tensor.shape)
            .map(|expected| tensor.stride == expected)
            .unwrap_or(false)
}

fn strided_storage_index(
    offset: i64,
    shape: &[i64],
    stride: &[i64],
    linear: usize,
    storage_len: usize,
    context: &str,
) -> Result<usize, String> {
    let rank = shape.len();
    let mut rem = linear;
    let mut storage_index = offset;
    for axis in (0..rank).rev() {
        let size = shape[axis] as usize;
        let coord =
            i64::try_from(rem % size).map_err(|_| format!("tensor coordinate overflow ({context})"))?;
        rem /= size;
        let step_offset = stride[axis]
            .checked_mul(coord)
            .ok_or_else(|| format!("tensor strided index overflow ({context})"))?;
        storage_index = storage_index
            .checked_add(step_offset)
            .ok_or_else(|| format!("tensor strided index overflow ({context})"))?;
    }
    if storage_index < 0 {
        return Err(format!("tensor storage negative index for {context}"));
    }
    let idx = usize::try_from(storage_index)
        .map_err(|_| format!("tensor storage out-of-range for {context}"))?;
    if idx >= storage_len {
        return Err(format!("tensor storage out-of-range for {context}"));
    }
    Ok(idx)
}

fn tensor_collect_data(tensor: &TalqorTensor) -> Result<Vec<f64>, String> {
    if tensor.storage_ptr == 0 {
        return Err("tensor has no storage".to_string());
    }
    if tensor.offset < 0 {
        return Err(format!("tensor offset must be >= 0, got {}", tensor.offset));
    }
    let rank = tensor.shape.len();
    if tensor.stride.len() != rank {
        return Err(format!(
            "tensor stride rank mismatch: expected {}, got {}",
            rank,
            tensor.stride.len()
        ));
    }
    let storage = unsafe { &*(tensor.storage_ptr as *const TalqorTensorStorage) };
    let numel = checked_numel(&tensor.shape)?;
    if numel == 0 {
        return Ok(Vec::new());
    }
    let start = usize::try_from(tensor.offset)
        .map_err(|_| "tensor storage out-of-range for contiguous view".to_string())?;
    if tensor_is_contiguous(tensor) {
        let end = start
            .checked_add(numel)
            .ok_or_else(|| "tensor storage out-of-range for contiguous view".to_string())?;
        if end > storage.data.len() {
            return Err("tensor storage out-of-range for contiguous view".to_string());
        }
        return Ok(storage.data[start..end].to_vec());
    }
    let mut out = vec![0.0; numel];
    for (linear, dst) in out.iter_mut().enumerate().take(numel) {
        let idx = strided_storage_index(
            tensor.offset,
            &tensor.shape,
            &tensor.stride,
            linear,
            storage.data.len(),
            "strided view",
        )?;
        *dst = storage.data[idx];
    }
    Ok(out)
}

fn tensor_scatter_data(tensor: &mut TalqorTensor, data: &[f64]) -> Result<(), String> {
    if tensor.storage_ptr == 0 {
        return Err("tensor has no storage".to_string());
    }
    if tensor.offset < 0 {
        return Err(format!("tensor offset must be >= 0, got {}", tensor.offset));
    }
    let rank = tensor.shape.len();
    if tensor.stride.len() != rank {
        return Err(format!(
            "tensor stride rank mismatch: expected {}, got {}",
            rank,
            tensor.stride.len()
        ));
    }
    let numel = checked_numel(&tensor.shape)?;
    if numel != data.len() {
        return Err(format!(
            "tensor scatter length mismatch: expected {}, got {}",
            numel,
            data.len()
        ));
    }
    let start = usize::try_from(tensor.offset)
        .map_err(|_| "tensor storage out-of-range for contiguous scatter".to_string())?;
    let storage = unsafe { &mut *(tensor.storage_ptr as *mut TalqorTensorStorage) };
    if tensor_is_contiguous(tensor) {
        let end = start
            .checked_add(numel)
            .ok_or_else(|| "tensor storage out-of-range for contiguous scatter".to_string())?;
        if end > storage.data.len() {
            return Err("tensor storage out-of-range for contiguous scatter".to_string());
        }
        storage.data[start..end].copy_from_slice(data);
        return Ok(());
    }
    for (linear, src) in data.iter().enumerate().take(numel) {
        let idx = strided_storage_index(
            tensor.offset,
            &tensor.shape,
            &tensor.stride,
            linear,
            storage.data.len(),
            "strided scatter",
        )?;
        storage.data[idx] = *src;
    }
    Ok(())
}

fn tensor_to_core(tensor_ptr: i64) -> Result<TensorCore, String> {
    if tensor_ptr == 0 {
        return Err("tensor pointer is null".to_string());
    }
    let tensor = unsafe { &*(tensor_ptr as *const TalqorTensor) };
    Ok(TensorCore {
        shape: tensor.shape.clone(),
        data: tensor_collect_data(tensor)?,
        dtype: tensor.dtype,
        device: tensor.device,
    })
}

fn allocate_storage(backend: i64, device: i64, data: Vec<f64>) -> i64 {
    let storage = Box::new(TalqorTensorStorage {
        ref_count: 1,
        backend,
        device,
        data,
    });
    Box::into_raw(storage) as i64
}

fn new_tensor_with_storage(
    storage_ptr: i64,
    shape: Vec<i64>,
    stride: Vec<i64>,
    offset: i64,
    dtype: i64,
    device: i64,
    backend: i64,
    requires_grad: bool,
    grad_fn: TensorGradFn,
) -> i64 {
    retain_grad_parents(&grad_fn);
    let tensor = Box::new(TalqorTensor {
        ref_count: 1,
        dtype,
        rank: shape.len() as i64,
        shape,
        stride,
        device,
        backend,
        storage_ptr,
        offset,
        requires_grad: if requires_grad { 1 } else { 0 },
        grad_data: None,
        grad_fn,
        version_counter: 0,
    });
    Box::into_raw(tensor) as i64
}

fn new_tensor_from_core(
    core: TensorCore,
    backend: i64,
    requires_grad: bool,
    grad_fn: TensorGradFn,
) -> i64 {
    let stride = contiguous_stride(&core.shape);
    let storage_ptr = allocate_storage(backend, core.device, core.data);
    new_tensor_with_storage(
        storage_ptr,
        core.shape,
        stride,
        0,
        core.dtype,
        core.device,
        backend,
        requires_grad,
        grad_fn,
    )
}

fn require_tensor_ptr(ptr: i64) -> Result<&'static TalqorTensor, String> {
    if ptr == 0 {
        return Err("tensor pointer is null".to_string());
    }
    Ok(unsafe { &*(ptr as *const TalqorTensor) })
}

fn require_tensor_mut_ptr(ptr: i64) -> Result<&'static mut TalqorTensor, String> {
    if ptr == 0 {
        return Err("tensor pointer is null".to_string());
    }
    Ok(unsafe { &mut *(ptr as *mut TalqorTensor) })
}

fn require_list_ptr(ptr: i64) -> Result<&'static TalqorList, String> {
    if ptr == 0 {
        return Err("list pointer is null".to_string());
    }
    if !is_live_list_ptr(ptr) {
        return Err("value is not a list".to_string());
    }
    Ok(unsafe { &*(ptr as *const TalqorList) })
}

fn tensor_output_requires_grad(a: i64, b: Option<i64>) -> bool {
    let a_req = require_tensor_ptr(a)
        .map(|t| t.requires_grad != 0)
        .unwrap_or(false);
    let b_req = b
        .and_then(|ptr| require_tensor_ptr(ptr).ok())
        .map(|t| t.requires_grad != 0)
        .unwrap_or(false);
    a_req || b_req
}

fn tensor_accumulate_grad(ptr: i64, grad: &[f64]) {
    if ptr == 0 {
        return;
    }
    let Ok(tensor) = require_tensor_mut_ptr(ptr) else {
        return;
    };
    if tensor.requires_grad == 0 {
        return;
    }
    if let Some(existing) = tensor.grad_data.as_mut() {
        if existing.len() != grad.len() {
            return;
        }
        for (slot, g) in existing.iter_mut().zip(grad.iter()) {
            *slot += *g;
        }
    } else {
        tensor.grad_data = Some(grad.to_vec());
    }
}

fn tensor_clear_grad(ptr: i64) {
    if let Ok(tensor) = require_tensor_mut_ptr(ptr) {
        tensor.grad_data = None;
    }
}

fn transpose_2d(data: &[f64], rows: usize, cols: usize) -> Vec<f64> {
    let mut out = vec![0.0; rows * cols];
    for r in 0..rows {
        for c in 0..cols {
            out[c * rows + r] = data[r * cols + c];
        }
    }
    out
}

fn autograd_topo(root: i64) -> Vec<i64> {
    fn dfs(ptr: i64, visited: &mut HashSet<i64>, out: &mut Vec<i64>) {
        if ptr == 0 || !visited.insert(ptr) {
            return;
        }
        let parents = {
            let tensor = unsafe { &*(ptr as *const TalqorTensor) };
            grad_parents(&tensor.grad_fn)
        };
        for parent in parents {
            dfs(parent, visited, out);
        }
        out.push(ptr);
    }

    let mut visited = HashSet::new();
    let mut out = Vec::new();
    dfs(root, &mut visited, &mut out);
    out
}

fn autograd_step(node_ptr: i64, grad: &[f64]) {
    let grad_fn = {
        let tensor = unsafe { &*(node_ptr as *const TalqorTensor) };
        tensor.grad_fn.clone()
    };
    match grad_fn {
        TensorGradFn::None => {}
        TensorGradFn::Add { a, b } => {
            tensor_accumulate_grad(a, grad);
            tensor_accumulate_grad(b, grad);
        }
        TensorGradFn::Sub { a, b } => {
            tensor_accumulate_grad(a, grad);
            let mut neg = grad.to_vec();
            for v in &mut neg {
                *v = -*v;
            }
            tensor_accumulate_grad(b, &neg);
        }
        TensorGradFn::Mul { a, b } => {
            let Ok(a_data) = tensor_to_core(a).map(|c| c.data) else {
                return;
            };
            let Ok(b_data) = tensor_to_core(b).map(|c| c.data) else {
                return;
            };
            if a_data.len() != grad.len() || b_data.len() != grad.len() {
                return;
            }
            let mut grad_a = vec![0.0; grad.len()];
            let mut grad_b = vec![0.0; grad.len()];
            for i in 0..grad.len() {
                grad_a[i] = grad[i] * b_data[i];
                grad_b[i] = grad[i] * a_data[i];
            }
            tensor_accumulate_grad(a, &grad_a);
            tensor_accumulate_grad(b, &grad_b);
        }
        TensorGradFn::Div { a, b } => {
            let Ok(a_data) = tensor_to_core(a).map(|c| c.data) else {
                return;
            };
            let Ok(b_data) = tensor_to_core(b).map(|c| c.data) else {
                return;
            };
            if a_data.len() != grad.len() || b_data.len() != grad.len() {
                return;
            }
            let mut grad_a = vec![0.0; grad.len()];
            let mut grad_b = vec![0.0; grad.len()];
            for i in 0..grad.len() {
                let denom = if b_data[i] == 0.0 { 1e-12 } else { b_data[i] };
                grad_a[i] = grad[i] / denom;
                grad_b[i] = -grad[i] * a_data[i] / (denom * denom);
            }
            tensor_accumulate_grad(a, &grad_a);
            tensor_accumulate_grad(b, &grad_b);
        }
        TensorGradFn::Scale { input, scale } => {
            let mut grad_input = grad.to_vec();
            for g in &mut grad_input {
                *g *= scale;
            }
            tensor_accumulate_grad(input, &grad_input);
        }
        TensorGradFn::MatMul { a, b, m, k, n } => {
            let Ok(a_data) = tensor_to_core(a).map(|c| c.data) else {
                return;
            };
            let Ok(b_data) = tensor_to_core(b).map(|c| c.data) else {
                return;
            };
            if grad.len() != m * n || a_data.len() != m * k || b_data.len() != k * n {
                return;
            }
            let mut grad_a = vec![0.0; m * k];
            let mut grad_b = vec![0.0; k * n];
            for i in 0..m {
                for kk in 0..k {
                    let mut acc = 0.0;
                    for j in 0..n {
                        acc += grad[i * n + j] * b_data[kk * n + j];
                    }
                    grad_a[i * k + kk] += acc;
                }
            }
            for kk in 0..k {
                for j in 0..n {
                    let mut acc = 0.0;
                    for i in 0..m {
                        acc += a_data[i * k + kk] * grad[i * n + j];
                    }
                    grad_b[kk * n + j] += acc;
                }
            }
            tensor_accumulate_grad(a, &grad_a);
            tensor_accumulate_grad(b, &grad_b);
        }
        TensorGradFn::Mean { input, n } => {
            if grad.is_empty() || n == 0 {
                return;
            }
            let scalar = grad[0] / n as f64;
            let grad_input = vec![scalar; n];
            tensor_accumulate_grad(input, &grad_input);
        }
        TensorGradFn::Relu { input, mask } => {
            if mask.len() != grad.len() {
                return;
            }
            let mut grad_input = vec![0.0; grad.len()];
            for i in 0..grad.len() {
                grad_input[i] = if mask[i] != 0 { grad[i] } else { 0.0 };
            }
            tensor_accumulate_grad(input, &grad_input);
        }
        TensorGradFn::Sigmoid { input, output } => {
            if output.len() != grad.len() {
                return;
            }
            let mut grad_input = vec![0.0; grad.len()];
            for i in 0..grad.len() {
                grad_input[i] = grad[i] * output[i] * (1.0 - output[i]);
            }
            tensor_accumulate_grad(input, &grad_input);
        }
        TensorGradFn::Softmax {
            input,
            output,
            rows,
            cols,
        } => {
            if grad.len() != rows * cols || output.len() != rows * cols {
                return;
            }
            let mut grad_input = vec![0.0; grad.len()];
            for r in 0..rows {
                let row_base = r * cols;
                let mut dot = 0.0;
                for c in 0..cols {
                    dot += grad[row_base + c] * output[row_base + c];
                }
                for c in 0..cols {
                    let y = output[row_base + c];
                    grad_input[row_base + c] = y * (grad[row_base + c] - dot);
                }
            }
            tensor_accumulate_grad(input, &grad_input);
        }
        TensorGradFn::Gelu { input, input_cache } => {
            if input_cache.len() != grad.len() {
                return;
            }
            let c = (2.0 / std::f64::consts::PI).sqrt();
            let mut grad_input = vec![0.0; grad.len()];
            for i in 0..grad.len() {
                let x = input_cache[i];
                let u = c * (x + 0.044715 * x * x * x);
                let t = u.tanh();
                let du_dx = c * (1.0 + 3.0 * 0.044715 * x * x);
                let d_gelu = 0.5 * (1.0 + t) + 0.5 * x * (1.0 - t * t) * du_dx;
                grad_input[i] = grad[i] * d_gelu;
            }
            tensor_accumulate_grad(input, &grad_input);
        }
        TensorGradFn::Dropout { input, mask, scale } => {
            if mask.len() != grad.len() {
                return;
            }
            let mut grad_input = vec![0.0; grad.len()];
            for i in 0..grad.len() {
                grad_input[i] = grad[i] * mask[i] * scale;
            }
            tensor_accumulate_grad(input, &grad_input);
        }
        TensorGradFn::Embedding {
            weights,
            indices,
            vocab,
            dim,
        } => {
            if grad.len() != indices.len() * dim {
                return;
            }
            let mut grad_weights = vec![0.0; vocab * dim];
            for (i, &idx) in indices.iter().enumerate() {
                if idx >= vocab {
                    continue;
                }
                let src_base = i * dim;
                let dst_base = idx * dim;
                for d in 0..dim {
                    grad_weights[dst_base + d] += grad[src_base + d];
                }
            }
            tensor_accumulate_grad(weights, &grad_weights);
        }
        TensorGradFn::LayerNorm {
            input,
            gamma,
            beta,
            y_norm,
            inv_std,
            batch,
            features,
        } => {
            if grad.len() != batch * features
                || y_norm.len() != batch * features
                || inv_std.len() != batch
            {
                return;
            }
            let Ok(gamma_data) = tensor_to_core(gamma).map(|c| c.data) else {
                return;
            };
            if gamma_data.len() < features {
                return;
            }
            let Ok(beta_data) = tensor_to_core(beta).map(|c| c.data) else {
                return;
            };
            if beta_data.len() < features {
                return;
            }

            let mut grad_input = vec![0.0; batch * features];
            let mut grad_gamma = vec![0.0; gamma_data.len()];
            let mut grad_beta = vec![0.0; beta_data.len()];

            for b in 0..batch {
                let mut sum_dy = 0.0;
                let mut sum_dy_y = 0.0;
                for f in 0..features {
                    let idx = b * features + f;
                    let dy = grad[idx] * gamma_data[f];
                    sum_dy += dy;
                    sum_dy_y += dy * y_norm[idx];
                    grad_gamma[f] += grad[idx] * y_norm[idx];
                    grad_beta[f] += grad[idx];
                }
                let inv = inv_std[b];
                let n = features as f64;
                for f in 0..features {
                    let idx = b * features + f;
                    let dy = grad[idx] * gamma_data[f];
                    grad_input[idx] = (inv / n) * (n * dy - sum_dy - y_norm[idx] * sum_dy_y);
                }
            }

            tensor_accumulate_grad(input, &grad_input);
            tensor_accumulate_grad(gamma, &grad_gamma);
            tensor_accumulate_grad(beta, &grad_beta);
        }
        TensorGradFn::RmsNorm {
            input,
            weight,
            normalized,
            rms,
            batch,
            features,
        } => {
            if grad.len() != batch * features
                || normalized.len() != batch * features
                || rms.len() != batch
            {
                return;
            }
            let Ok(weight_data) = tensor_to_core(weight).map(|c| c.data) else {
                return;
            };
            if weight_data.len() < features {
                return;
            }
            let Ok(input_data) = tensor_to_core(input).map(|c| c.data) else {
                return;
            };
            if input_data.len() != batch * features {
                return;
            }

            let mut grad_input = vec![0.0; batch * features];
            let mut grad_weight = vec![0.0; weight_data.len()];

            for b in 0..batch {
                let mut sum_dy_x = 0.0;
                for f in 0..features {
                    let idx = b * features + f;
                    let dy = grad[idx] * weight_data[f];
                    sum_dy_x += dy * input_data[idx];
                    grad_weight[f] += grad[idx] * normalized[idx];
                }
                let r = rms[b].max(1e-12);
                let n = features as f64;
                let r3 = r * r * r;
                for f in 0..features {
                    let idx = b * features + f;
                    let dy = grad[idx] * weight_data[f];
                    grad_input[idx] = dy / r - input_data[idx] * sum_dy_x / (n * r3);
                }
            }

            tensor_accumulate_grad(input, &grad_input);
            tensor_accumulate_grad(weight, &grad_weight);
        }
        TensorGradFn::Conv2dValid {
            input,
            kernel,
            in_h,
            in_w,
            k_h,
            k_w,
            out_h,
            out_w,
        } => {
            if grad.len() != out_h * out_w {
                return;
            }
            let Ok(input_data) = tensor_to_core(input).map(|c| c.data) else {
                return;
            };
            let Ok(kernel_data) = tensor_to_core(kernel).map(|c| c.data) else {
                return;
            };
            if input_data.len() != in_h * in_w || kernel_data.len() != k_h * k_w {
                return;
            }
            let mut grad_input = vec![0.0; in_h * in_w];
            let mut grad_kernel = vec![0.0; k_h * k_w];
            for oy in 0..out_h {
                for ox in 0..out_w {
                    let go = grad[oy * out_w + ox];
                    for ky in 0..k_h {
                        for kx in 0..k_w {
                            grad_input[(oy + ky) * in_w + (ox + kx)] +=
                                go * kernel_data[ky * k_w + kx];
                            grad_kernel[ky * k_w + kx] +=
                                go * input_data[(oy + ky) * in_w + (ox + kx)];
                        }
                    }
                }
            }
            tensor_accumulate_grad(input, &grad_input);
            tensor_accumulate_grad(kernel, &grad_kernel);
        }
        TensorGradFn::Mse {
            pred,
            target,
            diff,
            n,
        } => {
            if grad.is_empty() || n == 0 || diff.len() != n {
                return;
            }
            let scale = (2.0 / n as f64) * grad[0];
            let mut grad_pred = vec![0.0; n];
            let mut grad_target = vec![0.0; n];
            for i in 0..n {
                grad_pred[i] = scale * diff[i];
                grad_target[i] = -scale * diff[i];
            }
            tensor_accumulate_grad(pred, &grad_pred);
            tensor_accumulate_grad(target, &grad_target);
        }
        TensorGradFn::Bce {
            pred,
            target: _target,
            pred_cache,
            target_cache,
            n,
        } => {
            if grad.is_empty() || n == 0 || pred_cache.len() != n || target_cache.len() != n {
                return;
            }
            let scale = grad[0] / n as f64;
            let mut grad_pred = vec![0.0; n];
            for i in 0..n {
                let p = pred_cache[i].clamp(1e-7, 1.0 - 1e-7);
                let y = target_cache[i];
                grad_pred[i] = scale * (p - y) / (p * (1.0 - p));
            }
            tensor_accumulate_grad(pred, &grad_pred);
        }
        TensorGradFn::CrossEntropy {
            logits,
            target: _target,
            probs,
            target_data,
            batch,
            classes,
        } => {
            if grad.is_empty()
                || batch == 0
                || classes == 0
                || probs.len() != batch * classes
                || target_data.len() != batch * classes
            {
                return;
            }
            let scale = grad[0] / batch as f64;
            let mut grad_logits = vec![0.0; probs.len()];
            for i in 0..probs.len() {
                grad_logits[i] = scale * (probs[i] - target_data[i]);
            }
            tensor_accumulate_grad(logits, &grad_logits);
        }
        TensorGradFn::Reshape { input, input_shape } => {
            let Ok(expected) = checked_numel(&input_shape) else {
                return;
            };
            if expected != grad.len() {
                return;
            }
            tensor_accumulate_grad(input, grad);
        }
        TensorGradFn::Transpose2D { input, rows, cols } => {
            if grad.len() != rows * cols {
                return;
            }
            let grad_input = transpose_2d(grad, cols, rows);
            tensor_accumulate_grad(input, &grad_input);
        }
    }
}

fn make_tensor_or_raise(result: Result<i64, String>) -> i64 {
    match result {
        Ok(ptr) => ptr,
        Err(error) => {
            raise_runtime_error(error);
            0
        }
    }
}

fn run_binary_op(
    lhs_ptr: i64,
    rhs_ptr: i64,
    op: TensorBinaryOp,
    grad_fn_ctor: fn(i64, i64) -> TensorGradFn,
) -> Result<i64, String> {
    let lhs = require_tensor_ptr(lhs_ptr)?;
    let rhs = require_tensor_ptr(rhs_ptr)?;
    if lhs.device != rhs.device {
        return Err("tensor binary op requires same device".to_string());
    }
    let backend_kind = if lhs.backend == rhs.backend {
        lhs.backend
    } else {
        get_default_backend()
    };
    let backend = get_backend_adapter(backend_kind)?;
    let lhs_core = tensor_to_core(lhs_ptr)?;
    let rhs_core = tensor_to_core(rhs_ptr)?;
    let out_core = backend.binary(op, &lhs_core, &rhs_core)?;
    let requires_grad = tensor_output_requires_grad(lhs_ptr, Some(rhs_ptr));
    let grad_fn = if requires_grad {
        grad_fn_ctor(lhs_ptr, rhs_ptr)
    } else {
        TensorGradFn::None
    };
    Ok(new_tensor_from_core(
        out_core,
        backend.kind(),
        requires_grad,
        grad_fn,
    ))
}

#[no_mangle]
pub extern "C" fn talqor_write_tensor(ptr: i64) {
    if ptr == 0 {
        print!("tensor(none)");
        return;
    }
    let Ok(tensor) = require_tensor_ptr(ptr) else {
        print!("tensor(<invalid>)");
        return;
    };
    let data = tensor_collect_data(tensor).unwrap_or_default();
    print!("tensor(shape={:?}, dtype=", tensor.shape);
    match tensor.dtype {
        TENSOR_DTYPE_F32 => print!("f32"),
        TENSOR_DTYPE_F64 => print!("f64"),
        TENSOR_DTYPE_I32 => print!("i32"),
        TENSOR_DTYPE_I64 => print!("i64"),
        TENSOR_DTYPE_BOOL => print!("bool"),
        _ => print!("unknown"),
    }
    print!(
        ", device={}, backend={}, data=[",
        device_name(tensor.device),
        backend_name(tensor.backend)
    );
    let display = data.len().min(8);
    for (i, value) in data.iter().take(display).enumerate() {
        if i > 0 {
            print!(", ");
        }
        if value.fract() == 0.0 && value.is_finite() {
            print!("{:.1}", value);
        } else {
            print!("{}", value);
        }
    }
    if data.len() > display {
        print!(", ...");
    }
    print!("])");
}

#[no_mangle]
pub extern "C" fn talqor_tensor_from_list(data_ptr: i64, shape_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let shape = list_to_i64_vec(shape_ptr);
        let data = list_to_f64_vec(data_ptr);
        let backend_kind = get_default_backend();
        let backend = get_backend_adapter(backend_kind)?;
        let core = backend.create_from_data(&shape, data, TENSOR_DTYPE_F64, TENSOR_DEVICE_CPU)?;
        Ok(new_tensor_from_core(
            core,
            backend.kind(),
            false,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_from_list_grad(
    data_ptr: i64,
    shape_ptr: i64,
    requires_grad: i64,
) -> i64 {
    make_tensor_or_raise((|| {
        let shape = list_to_i64_vec(shape_ptr);
        let data = list_to_f64_vec(data_ptr);
        let backend_kind = get_default_backend();
        let backend = get_backend_adapter(backend_kind)?;
        let core = backend.create_from_data(&shape, data, TENSOR_DTYPE_F64, TENSOR_DEVICE_CPU)?;
        Ok(new_tensor_from_core(
            core,
            backend.kind(),
            requires_grad != 0,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_zeros(shape_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let shape = list_to_i64_vec(shape_ptr);
        let numel = checked_numel(&shape)?;
        let data = vec![0.0; numel];
        let backend_kind = get_default_backend();
        let backend = get_backend_adapter(backend_kind)?;
        let core = backend.create_from_data(&shape, data, TENSOR_DTYPE_F64, TENSOR_DEVICE_CPU)?;
        Ok(new_tensor_from_core(
            core,
            backend.kind(),
            false,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_ones(shape_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let shape = list_to_i64_vec(shape_ptr);
        let numel = checked_numel(&shape)?;
        let data = vec![1.0; numel];
        let backend_kind = get_default_backend();
        let backend = get_backend_adapter(backend_kind)?;
        let core = backend.create_from_data(&shape, data, TENSOR_DTYPE_F64, TENSOR_DEVICE_CPU)?;
        Ok(new_tensor_from_core(
            core,
            backend.kind(),
            false,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_randn(shape_ptr: i64, seed: i64, scale: f64) -> i64 {
    make_tensor_or_raise((|| {
        let shape = list_to_i64_vec(shape_ptr);
        let numel = checked_numel(&shape)?;
        let mut state = seed as u64 ^ 0x9e37_79b9_7f4a_7c15_u64;
        let mut data = Vec::with_capacity(numel);
        let mut i = 0usize;
        while i < numel {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let u1 = ((state >> 11) as f64) / ((1_u64 << 53) as f64);
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let u2 = ((state >> 11) as f64) / ((1_u64 << 53) as f64);
            let r = (-2.0 * (u1.max(1e-12)).ln()).sqrt();
            let theta = 2.0 * std::f64::consts::PI * u2;
            let z0 = r * theta.cos() * scale;
            let z1 = r * theta.sin() * scale;
            data.push(z0);
            i += 1;
            if i < numel {
                data.push(z1);
                i += 1;
            }
        }
        let backend_kind = get_default_backend();
        let backend = get_backend_adapter(backend_kind)?;
        let core = backend.create_from_data(&shape, data, TENSOR_DTYPE_F64, TENSOR_DEVICE_CPU)?;
        Ok(new_tensor_from_core(
            core,
            backend.kind(),
            false,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_data(tensor_ptr: i64) -> i64 {
    match require_tensor_ptr(tensor_ptr).and_then(tensor_collect_data) {
        Ok(data) => vec_f64_to_list(&data),
        Err(error) => {
            raise_runtime_error(error);
            talqor_typed_list_with_capacity(TAG_FLOAT, 0)
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_shape(tensor_ptr: i64) -> i64 {
    match require_tensor_ptr(tensor_ptr) {
        Ok(tensor) => vec_i64_to_list(&tensor.shape),
        Err(error) => {
            raise_runtime_error(error);
            talqor_typed_list_with_capacity(TAG_INT, 0)
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_rank(tensor_ptr: i64) -> i64 {
    match require_tensor_ptr(tensor_ptr) {
        Ok(tensor) => tensor.rank,
        Err(error) => {
            raise_runtime_error(error);
            0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_numel(tensor_ptr: i64) -> i64 {
    match require_tensor_ptr(tensor_ptr).and_then(|t| checked_numel(&t.shape)) {
        Ok(numel) => numel as i64,
        Err(error) => {
            raise_runtime_error(error);
            0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_item(tensor_ptr: i64) -> f64 {
    match require_tensor_ptr(tensor_ptr).and_then(tensor_collect_data) {
        Ok(data) => data.first().copied().unwrap_or(0.0),
        Err(error) => {
            raise_runtime_error(error);
            0.0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_reshape(tensor_ptr: i64, shape_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let shape = list_to_i64_vec(shape_ptr);
        let old_numel = checked_numel(&tensor.shape)?;
        let new_numel = checked_numel(&shape)?;
        if old_numel != new_numel {
            return Err("tensor_reshape changes number of elements".to_string());
        }
        let requires_grad = tensor.requires_grad != 0;
        if tensor_is_contiguous(tensor) {
            tensor_storage_retain(tensor.storage_ptr);
            let grad_fn = if requires_grad {
                TensorGradFn::Reshape {
                    input: tensor_ptr,
                    input_shape: tensor.shape.clone(),
                }
            } else {
                TensorGradFn::None
            };
            Ok(new_tensor_with_storage(
                tensor.storage_ptr,
                shape.clone(),
                contiguous_stride(&shape),
                tensor.offset,
                tensor.dtype,
                tensor.device,
                tensor.backend,
                requires_grad,
                grad_fn,
            ))
        } else {
            let core = TensorCore {
                shape: shape.clone(),
                data: tensor_collect_data(tensor)?,
                dtype: tensor.dtype,
                device: tensor.device,
            };
            let grad_fn = if requires_grad {
                TensorGradFn::Reshape {
                    input: tensor_ptr,
                    input_shape: tensor.shape.clone(),
                }
            } else {
                TensorGradFn::None
            };
            Ok(new_tensor_from_core(
                core,
                tensor.backend,
                requires_grad,
                grad_fn,
            ))
        }
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_view(tensor_ptr: i64, shape_ptr: i64) -> i64 {
    talqor_tensor_reshape(tensor_ptr, shape_ptr)
}

#[no_mangle]
pub extern "C" fn talqor_tensor_transpose(tensor_ptr: i64, dim0: i64, dim1: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        if tensor.shape.len() != 2 {
            return Err("tensor_transpose currently supports rank-2 tensors".to_string());
        }
        if !((dim0 == 0 && dim1 == 1) || (dim0 == 1 && dim1 == 0)) {
            return Err("tensor_transpose only supports swapping dim 0 and 1".to_string());
        }
        tensor_storage_retain(tensor.storage_ptr);
        let mut shape = tensor.shape.clone();
        shape.swap(0, 1);
        let mut stride = tensor.stride.clone();
        stride.swap(0, 1);
        let requires_grad = tensor.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Transpose2D {
                input: tensor_ptr,
                rows: tensor.shape[0] as usize,
                cols: tensor.shape[1] as usize,
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_with_storage(
            tensor.storage_ptr,
            shape,
            stride,
            tensor.offset,
            tensor.dtype,
            tensor.device,
            tensor.backend,
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_slice(tensor_ptr: i64, start: i64, end: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        if tensor.shape.is_empty() {
            return Err("tensor_slice does not support scalar tensors".to_string());
        }
        let len = tensor.shape[0];
        if len <= 0 {
            return Err(format!("tensor shape dimension must be > 0, got {}", len));
        }
        let s = if start < 0 {
            len.saturating_add(start).clamp(0, len)
        } else {
            start.min(len)
        };
        let e = if end < 0 {
            len.saturating_add(end).clamp(0, len)
        } else {
            end.min(len)
        };
        if e <= s {
            return Err("tensor_slice produces empty tensor (end <= start)".to_string());
        }
        let data = tensor_collect_data(tensor)?;
        let inner = if tensor.shape.len() <= 1 {
            1usize
        } else {
            checked_numel(&tensor.shape[1..])?
        };
        let s_idx = (s as usize)
            .checked_mul(inner)
            .ok_or_else(|| "tensor_slice start index overflow".to_string())?;
        let e_idx = (e as usize)
            .checked_mul(inner)
            .ok_or_else(|| "tensor_slice end index overflow".to_string())?;
        if s_idx > e_idx || e_idx > data.len() {
            return Err("tensor_slice range out of bounds".to_string());
        }
        let out = data[s_idx..e_idx].to_vec();
        let mut out_shape = tensor.shape.clone();
        out_shape[0] = e - s;
        let core = TensorCore {
            shape: out_shape,
            data: out,
            dtype: tensor.dtype,
            device: tensor.device,
        };
        Ok(new_tensor_from_core(
            core,
            tensor.backend,
            false,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_broadcast_to(tensor_ptr: i64, shape_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let src = tensor_to_core(tensor_ptr)?;
        let target_shape = list_to_i64_vec(shape_ptr);
        let target_numel = checked_numel(&target_shape)?;
        let source_numel = checked_numel(&src.shape)?;
        if source_numel == 0 {
            return Err("cannot broadcast empty tensor".to_string());
        }
        let mut out = Vec::with_capacity(target_numel);
        for i in 0..target_numel {
            out.push(src.data[i % source_numel]);
        }
        let core = TensorCore {
            shape: target_shape,
            data: out,
            dtype: src.dtype,
            device: src.device,
        };
        Ok(new_tensor_from_core(
            core,
            tensor.backend,
            false,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_contiguous(tensor_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        if tensor_is_contiguous(tensor) {
            talqor_arc_retain(TAG_TENSOR, tensor_ptr);
            return Ok(tensor_ptr);
        }
        let core = tensor_to_core(tensor_ptr)?;
        Ok(new_tensor_from_core(
            core,
            tensor.backend,
            tensor.requires_grad != 0,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_add(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    make_tensor_or_raise(run_binary_op(
        lhs_ptr,
        rhs_ptr,
        TensorBinaryOp::Add,
        |a, b| TensorGradFn::Add { a, b },
    ))
}

#[no_mangle]
pub extern "C" fn talqor_tensor_sub(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    make_tensor_or_raise(run_binary_op(
        lhs_ptr,
        rhs_ptr,
        TensorBinaryOp::Sub,
        |a, b| TensorGradFn::Sub { a, b },
    ))
}

#[no_mangle]
pub extern "C" fn talqor_tensor_mul(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    make_tensor_or_raise(run_binary_op(
        lhs_ptr,
        rhs_ptr,
        TensorBinaryOp::Mul,
        |a, b| TensorGradFn::Mul { a, b },
    ))
}

#[no_mangle]
pub extern "C" fn talqor_tensor_div(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    make_tensor_or_raise(run_binary_op(
        lhs_ptr,
        rhs_ptr,
        TensorBinaryOp::Div,
        |a, b| TensorGradFn::Div { a, b },
    ))
}

#[no_mangle]
pub extern "C" fn talqor_tensor_scale(tensor_ptr: i64, scale: f64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let backend = get_backend_adapter(tensor.backend)?;
        let src = tensor_to_core(tensor_ptr)?;
        let out = backend.scale(&src, scale)?;
        let requires_grad = tensor.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Scale {
                input: tensor_ptr,
                scale,
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_from_core(
            out,
            backend.kind(),
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_matmul(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let lhs = require_tensor_ptr(lhs_ptr)?;
        let rhs = require_tensor_ptr(rhs_ptr)?;
        if lhs.device != rhs.device {
            return Err("tensor_matmul requires same device".to_string());
        }
        let backend_kind = if lhs.backend == rhs.backend {
            lhs.backend
        } else {
            get_default_backend()
        };
        let backend = get_backend_adapter(backend_kind)?;
        let lhs_core = tensor_to_core(lhs_ptr)?;
        let rhs_core = tensor_to_core(rhs_ptr)?;
        let out = backend.matmul(&lhs_core, &rhs_core)?;
        let requires_grad = tensor_output_requires_grad(lhs_ptr, Some(rhs_ptr));
        let grad_fn = if requires_grad {
            let m = lhs_core.shape[0] as usize;
            let k = lhs_core.shape[1] as usize;
            let n = rhs_core.shape[1] as usize;
            TensorGradFn::MatMul {
                a: lhs_ptr,
                b: rhs_ptr,
                m,
                k,
                n,
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_from_core(
            out,
            backend.kind(),
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_mean(tensor_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let backend = get_backend_adapter(tensor.backend)?;
        let src = tensor_to_core(tensor_ptr)?;
        let n = src.data.len();
        let out = backend.mean(&src)?;
        let requires_grad = tensor.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Mean {
                input: tensor_ptr,
                n,
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_from_core(
            out,
            backend.kind(),
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_relu(tensor_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let backend = get_backend_adapter(tensor.backend)?;
        let src = tensor_to_core(tensor_ptr)?;
        let (out, mask) = backend.relu(&src)?;
        let requires_grad = tensor.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Relu {
                input: tensor_ptr,
                mask,
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_from_core(
            out,
            backend.kind(),
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_sigmoid(tensor_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let backend = get_backend_adapter(tensor.backend)?;
        let src = tensor_to_core(tensor_ptr)?;
        let (out, output_cache) = backend.sigmoid(&src)?;
        let requires_grad = tensor.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Sigmoid {
                input: tensor_ptr,
                output: output_cache,
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_from_core(
            out,
            backend.kind(),
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_softmax(tensor_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let src = tensor_to_core(tensor_ptr)?;
        let (rows, cols) = match src.shape.as_slice() {
            [cols] => (1usize, *cols as usize),
            [rows, cols] => (*rows as usize, *cols as usize),
            _ => return Err("tensor_softmax expects rank-1 or rank-2 tensor".to_string()),
        };
        if rows == 0 || cols == 0 || src.data.len() != rows * cols {
            return Err("tensor_softmax expects non-empty contiguous data".to_string());
        }

        let mut out = vec![0.0; src.data.len()];
        for r in 0..rows {
            let row_base = r * cols;
            let row = &src.data[row_base..row_base + cols];
            let max_v = row.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            let mut sum_exp = 0.0;
            for c in 0..cols {
                let e = (row[c] - max_v).exp();
                out[row_base + c] = e;
                sum_exp += e;
            }
            let denom = sum_exp.max(1e-12);
            for c in 0..cols {
                out[row_base + c] /= denom;
            }
        }

        let requires_grad = tensor.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Softmax {
                input: tensor_ptr,
                output: out.clone(),
                rows,
                cols,
            }
        } else {
            TensorGradFn::None
        };

        Ok(new_tensor_from_core(
            TensorCore {
                shape: src.shape,
                data: out,
                dtype: src.dtype,
                device: src.device,
            },
            tensor.backend,
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_gelu(tensor_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let src = tensor_to_core(tensor_ptr)?;
        let c = (2.0 / std::f64::consts::PI).sqrt();
        let mut out = vec![0.0; src.data.len()];
        for (i, &x) in src.data.iter().enumerate() {
            let u = c * (x + 0.044715 * x * x * x);
            out[i] = 0.5 * x * (1.0 + u.tanh());
        }
        let requires_grad = tensor.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Gelu {
                input: tensor_ptr,
                input_cache: src.data.clone(),
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_from_core(
            TensorCore {
                shape: src.shape,
                data: out,
                dtype: src.dtype,
                device: src.device,
            },
            tensor.backend,
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_dropout(tensor_ptr: i64, p: f64, seed: i64, step: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let src = tensor_to_core(tensor_ptr)?;
        let p = p.clamp(0.0, 0.999_999);
        if p <= 0.0 {
            talqor_arc_retain(TAG_TENSOR, tensor_ptr);
            return Ok(tensor_ptr);
        }
        let keep_prob = (1.0 - p).max(1e-12);
        let scale = 1.0 / keep_prob;
        let mut state = (seed as u64)
            ^ 0x9e37_79b9_7f4a_7c15_u64
            ^ (step as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9_u64);
        let mut out = vec![0.0; src.data.len()];
        let mut mask = vec![0.0; src.data.len()];
        for i in 0..src.data.len() {
            let r = lcg_next_unit(&mut state);
            if r >= p {
                mask[i] = 1.0;
                out[i] = src.data[i] * scale;
            }
        }
        let requires_grad = tensor.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Dropout {
                input: tensor_ptr,
                mask,
                scale,
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_from_core(
            TensorCore {
                shape: src.shape,
                data: out,
                dtype: src.dtype,
                device: src.device,
            },
            tensor.backend,
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_embedding(weight_ptr: i64, indices_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let weight = require_tensor_ptr(weight_ptr)?;
        let w = tensor_to_core(weight_ptr)?;
        let i = tensor_to_core(indices_ptr)?;
        if w.shape.len() != 2 {
            return Err("tensor_embedding expects weight rank-2 [vocab, dim]".to_string());
        }
        let (n, indices_data): (usize, Vec<usize>) = match i.shape.as_slice() {
            [n] => (
                *n as usize,
                i.data
                    .iter()
                    .map(|v| if *v < 0.0 { 0usize } else { *v as usize })
                    .collect(),
            ),
            [n, one] if *one == 1 => (
                *n as usize,
                i.data
                    .iter()
                    .map(|v| if *v < 0.0 { 0usize } else { *v as usize })
                    .collect(),
            ),
            _ => return Err("tensor_embedding expects indices rank-1 or [n,1]".to_string()),
        };
        let vocab = w.shape[0] as usize;
        let dim = w.shape[1] as usize;
        if w.data.len() != vocab * dim || indices_data.len() != n {
            return Err("tensor_embedding shape/data mismatch".to_string());
        }

        let mut out = vec![0.0; n * dim];
        for (row, &idx) in indices_data.iter().enumerate() {
            if idx >= vocab {
                return Err(format!(
                    "tensor_embedding index {} out of range for vocab {}",
                    idx, vocab
                ));
            }
            let src_base = idx * dim;
            let dst_base = row * dim;
            out[dst_base..dst_base + dim].copy_from_slice(&w.data[src_base..src_base + dim]);
        }

        let requires_grad = weight.requires_grad != 0;
        let grad_fn = if requires_grad {
            TensorGradFn::Embedding {
                weights: weight_ptr,
                indices: indices_data,
                vocab,
                dim,
            }
        } else {
            TensorGradFn::None
        };

        Ok(new_tensor_from_core(
            TensorCore {
                shape: vec![n as i64, dim as i64],
                data: out,
                dtype: w.dtype,
                device: w.device,
            },
            weight.backend,
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_layernorm(
    input_ptr: i64,
    gamma_ptr: i64,
    beta_ptr: i64,
    eps: f64,
) -> i64 {
    make_tensor_or_raise((|| {
        let input = require_tensor_ptr(input_ptr)?;
        let gamma = require_tensor_ptr(gamma_ptr)?;
        let beta = require_tensor_ptr(beta_ptr)?;
        let x = tensor_to_core(input_ptr)?;
        let g = tensor_to_core(gamma_ptr)?;
        let b = tensor_to_core(beta_ptr)?;
        if x.shape.len() != 2 {
            return Err("tensor_layernorm expects input rank-2 [batch, features]".to_string());
        }
        let batch = x.shape[0] as usize;
        let features = x.shape[1] as usize;
        if g.data.len() < features || b.data.len() < features {
            return Err(
                "tensor_layernorm expects gamma/beta with at least `features` values".to_string(),
            );
        }
        if x.data.len() != batch * features {
            return Err("tensor_layernorm input data shape mismatch".to_string());
        }

        let mut y_norm = vec![0.0; x.data.len()];
        let mut inv_std = vec![0.0; batch];
        let mut out = vec![0.0; x.data.len()];

        for row in 0..batch {
            let base = row * features;
            let slice = &x.data[base..base + features];
            let mean = slice.iter().copied().sum::<f64>() / features as f64;
            let var = slice
                .iter()
                .map(|v| {
                    let d = *v - mean;
                    d * d
                })
                .sum::<f64>()
                / features as f64;
            let inv = 1.0 / (var + eps.max(1e-12)).sqrt();
            inv_std[row] = inv;
            for f in 0..features {
                let y = (x.data[base + f] - mean) * inv;
                y_norm[base + f] = y;
                out[base + f] = y * g.data[f] + b.data[f];
            }
        }

        let requires_grad =
            (input.requires_grad != 0) || (gamma.requires_grad != 0) || (beta.requires_grad != 0);
        let grad_fn = if requires_grad {
            TensorGradFn::LayerNorm {
                input: input_ptr,
                gamma: gamma_ptr,
                beta: beta_ptr,
                y_norm,
                inv_std,
                batch,
                features,
            }
        } else {
            TensorGradFn::None
        };

        Ok(new_tensor_from_core(
            TensorCore {
                shape: x.shape,
                data: out,
                dtype: x.dtype,
                device: x.device,
            },
            input.backend,
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_rmsnorm(input_ptr: i64, weight_ptr: i64, eps: f64) -> i64 {
    make_tensor_or_raise((|| {
        let input = require_tensor_ptr(input_ptr)?;
        let weight = require_tensor_ptr(weight_ptr)?;
        let x = tensor_to_core(input_ptr)?;
        let w = tensor_to_core(weight_ptr)?;
        if x.shape.len() != 2 {
            return Err("tensor_rmsnorm expects input rank-2 [batch, features]".to_string());
        }
        let batch = x.shape[0] as usize;
        let features = x.shape[1] as usize;
        if w.data.len() < features {
            return Err(
                "tensor_rmsnorm expects weight with at least `features` values".to_string(),
            );
        }
        if x.data.len() != batch * features {
            return Err("tensor_rmsnorm input data shape mismatch".to_string());
        }

        let mut normalized = vec![0.0; x.data.len()];
        let mut rms = vec![0.0; batch];
        let mut out = vec![0.0; x.data.len()];
        for row in 0..batch {
            let base = row * features;
            let slice = &x.data[base..base + features];
            let ms = slice.iter().map(|v| *v * *v).sum::<f64>() / features as f64;
            let r = (ms + eps.max(1e-12)).sqrt();
            rms[row] = r;
            for f in 0..features {
                let y = x.data[base + f] / r;
                normalized[base + f] = y;
                out[base + f] = y * w.data[f];
            }
        }

        let requires_grad = (input.requires_grad != 0) || (weight.requires_grad != 0);
        let grad_fn = if requires_grad {
            TensorGradFn::RmsNorm {
                input: input_ptr,
                weight: weight_ptr,
                normalized,
                rms,
                batch,
                features,
            }
        } else {
            TensorGradFn::None
        };

        Ok(new_tensor_from_core(
            TensorCore {
                shape: x.shape,
                data: out,
                dtype: x.dtype,
                device: x.device,
            },
            input.backend,
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_conv2d_valid(input_ptr: i64, kernel_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let input = require_tensor_ptr(input_ptr)?;
        let kernel = require_tensor_ptr(kernel_ptr)?;
        if input.device != kernel.device {
            return Err("tensor_conv2d_valid requires same device".to_string());
        }
        let backend_kind = if input.backend == kernel.backend {
            input.backend
        } else {
            get_default_backend()
        };
        let backend = get_backend_adapter(backend_kind)?;
        let input_core = tensor_to_core(input_ptr)?;
        let kernel_core = tensor_to_core(kernel_ptr)?;
        let out = backend.conv2d_valid(&input_core, &kernel_core)?;
        let requires_grad = tensor_output_requires_grad(input_ptr, Some(kernel_ptr));
        let grad_fn = if requires_grad {
            let in_h = input_core.shape[0] as usize;
            let in_w = input_core.shape[1] as usize;
            let k_h = kernel_core.shape[0] as usize;
            let k_w = kernel_core.shape[1] as usize;
            let out_h = out.shape[0] as usize;
            let out_w = out.shape[1] as usize;
            TensorGradFn::Conv2dValid {
                input: input_ptr,
                kernel: kernel_ptr,
                in_h,
                in_w,
                k_h,
                k_w,
                out_h,
                out_w,
            }
        } else {
            TensorGradFn::None
        };
        Ok(new_tensor_from_core(
            out,
            backend.kind(),
            requires_grad,
            grad_fn,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_requires_grad(tensor_ptr: i64) -> i64 {
    match require_tensor_ptr(tensor_ptr) {
        Ok(tensor) => {
            if tensor.requires_grad != 0 {
                1
            } else {
                0
            }
        }
        Err(error) => {
            raise_runtime_error(error);
            0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_set_requires_grad(tensor_ptr: i64, flag: i64) {
    if let Ok(tensor) = require_tensor_mut_ptr(tensor_ptr) {
        tensor.requires_grad = if flag != 0 { 1 } else { 0 };
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_parameter(tensor_ptr: i64) -> i64 {
    match require_tensor_mut_ptr(tensor_ptr) {
        Ok(tensor) => {
            tensor.requires_grad = 1;
            talqor_arc_retain(TAG_TENSOR, tensor_ptr);
            tensor_ptr
        }
        Err(error) => {
            raise_runtime_error(error);
            0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_module_new() -> i64 {
    talqor_list_new()
}

#[no_mangle]
pub extern "C" fn talqor_tensor_module_add_parameter(module_ptr: i64, param_ptr: i64) {
    let Ok(module) = require_list_ptr(module_ptr) else {
        return;
    };
    if module.elem_tag != LIST_ELEM_DYNAMIC && module.elem_tag != TAG_TENSOR {
        raise_runtime_error("tensor_module_add_parameter expects list or list[tensor]");
        return;
    }
    if require_tensor_mut_ptr(param_ptr).is_err() {
        return;
    }
    let is_static_typed = module.is_static_typed;
    let slice = talqor_list_data_slice(module);
    let already_exists = slice
        .iter()
        .enumerate()
        .any(|(idx, &data)| data == param_ptr && talqor_list_tag_at(module, idx, data) == TAG_TENSOR);
    if !already_exists {
        if is_static_typed {
            talqor_typed_list_push_ptr(module_ptr, TAG_TENSOR, param_ptr, 1);
        } else {
            talqor_list_push(module_ptr, TAG_TENSOR, param_ptr);
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_module_parameters(module_ptr: i64) -> i64 {
    match require_list_ptr(module_ptr) {
        Ok(module) => {
            let slice = talqor_list_data_slice(module);
            let out = talqor_typed_list_with_capacity(TAG_TENSOR, slice.len() as i64);
            for (idx, &data) in slice.iter().enumerate() {
                let tag = talqor_list_tag_at(module, idx, data);
                if tag == TAG_TENSOR && require_tensor_ptr(data).is_ok() {
                    talqor_typed_list_push_ptr(out, TAG_TENSOR, data, 1);
                }
            }
            out
        }
        Err(error) => {
            raise_runtime_error(error);
            talqor_typed_list_with_capacity(TAG_TENSOR, 0)
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_backward(tensor_ptr: i64) {
    let Ok(root) = require_tensor_ptr(tensor_ptr) else {
        return;
    };
    let Ok(root_numel) = checked_numel(&root.shape) else {
        return;
    };
    if root_numel == 0 {
        return;
    }
    let topo = autograd_topo(tensor_ptr);
    tensor_accumulate_grad(tensor_ptr, &vec![1.0; root_numel]);
    for ptr in topo.into_iter().rev() {
        let grad = {
            let tensor = unsafe { &*(ptr as *const TalqorTensor) };
            tensor.grad_data.clone().unwrap_or_default()
        };
        if grad.is_empty() {
            continue;
        }
        autograd_step(ptr, &grad);
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_zero_grad(tensor_ptr: i64) {
    tensor_clear_grad(tensor_ptr);
}

#[no_mangle]
pub extern "C" fn talqor_tensor_grad(tensor_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let grad = tensor
            .grad_data
            .clone()
            .unwrap_or_else(|| vec![0.0; checked_numel(&tensor.shape).unwrap_or(0)]);
        let core = TensorCore {
            shape: tensor.shape.clone(),
            data: grad,
            dtype: tensor.dtype,
            device: tensor.device,
        };
        Ok(new_tensor_from_core(
            core,
            tensor.backend,
            false,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_sgd_step(tensor_ptr: i64, lr: f64) {
    let updated = {
        let Ok(tensor) = require_tensor_ptr(tensor_ptr) else {
            return;
        };
        let Some(grad) = tensor.grad_data.as_ref() else {
            return;
        };
        let Ok(data) = tensor_collect_data(tensor) else {
            return;
        };
        if data.len() != grad.len() {
            return;
        }
        let mut next = Vec::with_capacity(data.len());
        for (value, g) in data.iter().zip(grad.iter()) {
            next.push(*value - lr * *g);
        }
        next
    };
    let Ok(tensor) = require_tensor_mut_ptr(tensor_ptr) else {
        return;
    };
    if tensor_scatter_data(tensor, &updated).is_ok() {
        tensor.version_counter = tensor.version_counter.saturating_add(1);
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_momentum_step(
    param_ptr: i64,
    velocity_ptr: i64,
    lr: f64,
    momentum: f64,
) {
    if param_ptr == 0 || velocity_ptr == 0 || param_ptr == velocity_ptr {
        return;
    }
    let (new_v, new_p) = {
        let Ok(param) = require_tensor_ptr(param_ptr) else {
            return;
        };
        let Some(grad) = param.grad_data.as_ref() else {
            return;
        };
        let Ok(velocity) = require_tensor_ptr(velocity_ptr) else {
            return;
        };
        let Ok(v_data) = tensor_collect_data(velocity) else {
            return;
        };
        let Ok(p_data) = tensor_collect_data(param) else {
            return;
        };
        if grad.len() != v_data.len() || p_data.len() != grad.len() {
            return;
        }
        let mut next_v = vec![0.0; grad.len()];
        let mut next_p = vec![0.0; p_data.len()];
        for i in 0..grad.len() {
            let v_val = momentum * v_data[i] + grad[i];
            next_v[i] = v_val;
            next_p[i] = p_data[i] - lr * v_val;
        }
        (next_v, next_p)
    };
    {
        let Ok(velocity) = require_tensor_mut_ptr(velocity_ptr) else {
            return;
        };
        if tensor_scatter_data(velocity, &new_v).is_err() {
            return;
        }
    }
    {
        let Ok(param) = require_tensor_mut_ptr(param_ptr) else {
            return;
        };
        if tensor_scatter_data(param, &new_p).is_ok() {
            param.version_counter = param.version_counter.saturating_add(1);
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_adam_step(
    param_ptr: i64,
    m_ptr: i64,
    v_ptr: i64,
    lr: f64,
    beta1: f64,
    beta2: f64,
    eps: f64,
    step: i64,
) {
    if param_ptr == 0
        || m_ptr == 0
        || v_ptr == 0
        || param_ptr == m_ptr
        || param_ptr == v_ptr
        || m_ptr == v_ptr
    {
        return;
    }
    let (m_data, v_data, new_param) = {
        let Ok(param) = require_tensor_ptr(param_ptr) else {
            return;
        };
        let Some(grad) = param.grad_data.as_ref() else {
            return;
        };
        let Ok(m) = require_tensor_ptr(m_ptr) else {
            return;
        };
        let Ok(v) = require_tensor_ptr(v_ptr) else {
            return;
        };
        let Ok(mut m_vec) = tensor_collect_data(m) else {
            return;
        };
        let Ok(mut v_vec) = tensor_collect_data(v) else {
            return;
        };
        let Ok(param_data) = tensor_collect_data(param) else {
            return;
        };
        if grad.len() != m_vec.len() || grad.len() != v_vec.len() || param_data.len() != grad.len()
        {
            return;
        }
        for i in 0..grad.len() {
            m_vec[i] = beta1 * m_vec[i] + (1.0 - beta1) * grad[i];
            v_vec[i] = beta2 * v_vec[i] + (1.0 - beta2) * grad[i] * grad[i];
        }
        let t = if step <= 0 { 1 } else { step } as f64;
        let bias1 = 1.0 - beta1.powf(t);
        let bias2 = 1.0 - beta2.powf(t);
        let mut next_param = vec![0.0; grad.len()];
        for i in 0..grad.len() {
            let m_hat = m_vec[i] / bias1.max(1e-12);
            let v_hat = v_vec[i] / bias2.max(1e-12);
            next_param[i] = param_data[i] - lr * m_hat / (v_hat.sqrt() + eps);
        }
        (m_vec, v_vec, next_param)
    };
    {
        let Ok(m) = require_tensor_mut_ptr(m_ptr) else {
            return;
        };
        let _ = tensor_scatter_data(m, &m_data);
    }
    {
        let Ok(v) = require_tensor_mut_ptr(v_ptr) else {
            return;
        };
        let _ = tensor_scatter_data(v, &v_data);
    }
    {
        let Ok(param) = require_tensor_mut_ptr(param_ptr) else {
            return;
        };
        if tensor_scatter_data(param, &new_param).is_ok() {
            param.version_counter = param.version_counter.saturating_add(1);
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_adamw_step(
    param_ptr: i64,
    m_ptr: i64,
    v_ptr: i64,
    lr: f64,
    beta1: f64,
    beta2: f64,
    eps: f64,
    weight_decay: f64,
    step: i64,
) {
    if param_ptr == 0
        || m_ptr == 0
        || v_ptr == 0
        || param_ptr == m_ptr
        || param_ptr == v_ptr
        || m_ptr == v_ptr
    {
        return;
    }
    talqor_tensor_adam_step(param_ptr, m_ptr, v_ptr, lr, beta1, beta2, eps, step);
    let new_param = {
        let Ok(param) = require_tensor_ptr(param_ptr) else {
            return;
        };
        let Ok(param_data) = tensor_collect_data(param) else {
            return;
        };
        let mut next = vec![0.0; param_data.len()];
        for i in 0..param_data.len() {
            next[i] = param_data[i] - lr * weight_decay * param_data[i];
        }
        next
    };
    let Ok(param) = require_tensor_mut_ptr(param_ptr) else {
        return;
    };
    let _ = tensor_scatter_data(param, &new_param);
}

#[no_mangle]
pub extern "C" fn talqor_tensor_mse(pred_ptr: i64, target_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let pred = tensor_to_core(pred_ptr)?;
        let target = tensor_to_core(target_ptr)?;
        if pred.shape != target.shape {
            return Err("tensor_mse expects identical shapes".to_string());
        }
        let n = pred.data.len();
        if n == 0 {
            return Err("tensor_mse expects non-empty tensors".to_string());
        }
        let mut diff = vec![0.0; n];
        let mut acc = 0.0;
        for (i, (p, t)) in pred.data.iter().zip(target.data.iter()).enumerate() {
            diff[i] = *p - *t;
            acc += diff[i] * diff[i];
        }
        let out = TensorCore {
            shape: vec![1],
            data: vec![acc / n as f64],
            dtype: pred.dtype,
            device: pred.device,
        };
        let requires_grad = tensor_output_requires_grad(pred_ptr, Some(target_ptr));
        let grad_fn = if requires_grad {
            TensorGradFn::Mse {
                pred: pred_ptr,
                target: target_ptr,
                diff,
                n,
            }
        } else {
            TensorGradFn::None
        };
        let backend = require_tensor_ptr(pred_ptr)?.backend;
        Ok(new_tensor_from_core(out, backend, requires_grad, grad_fn))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_bce(pred_ptr: i64, target_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let pred = tensor_to_core(pred_ptr)?;
        let target = tensor_to_core(target_ptr)?;
        if pred.shape != target.shape {
            return Err("tensor_bce expects identical shapes".to_string());
        }
        let n = pred.data.len();
        if n == 0 {
            return Err("tensor_bce expects non-empty tensors".to_string());
        }
        let mut pred_cache = vec![0.0; n];
        let mut target_cache = vec![0.0; n];
        let mut acc = 0.0;
        for i in 0..n {
            let p = pred.data[i].clamp(1e-7, 1.0 - 1e-7);
            let y = target.data[i];
            pred_cache[i] = p;
            target_cache[i] = y;
            acc += -(y * p.ln() + (1.0 - y) * (1.0 - p).ln());
        }
        let out = TensorCore {
            shape: vec![1],
            data: vec![acc / n as f64],
            dtype: pred.dtype,
            device: pred.device,
        };
        let requires_grad = tensor_output_requires_grad(pred_ptr, Some(target_ptr));
        let grad_fn = if requires_grad {
            TensorGradFn::Bce {
                pred: pred_ptr,
                target: target_ptr,
                pred_cache,
                target_cache,
                n,
            }
        } else {
            TensorGradFn::None
        };
        let backend = require_tensor_ptr(pred_ptr)?.backend;
        Ok(new_tensor_from_core(out, backend, requires_grad, grad_fn))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_cross_entropy(logits_ptr: i64, target_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let logits = tensor_to_core(logits_ptr)?;
        let target = tensor_to_core(target_ptr)?;
        if logits.shape.len() != 2 {
            return Err("tensor_cross_entropy expects logits rank-2 [batch, classes]".to_string());
        }
        let batch = logits.shape[0] as usize;
        let classes = logits.shape[1] as usize;
        if batch == 0 || classes == 0 {
            return Err("tensor_cross_entropy expects non-empty logits".to_string());
        }
        let mut target_data = if target.shape == logits.shape {
            target.data.clone()
        } else if target.shape.len() == 1 && target.shape[0] as usize == batch {
            let mut one_hot = vec![0.0; batch * classes];
            for i in 0..batch {
                let class_idx = target.data[i] as isize;
                if class_idx >= 0 && (class_idx as usize) < classes {
                    one_hot[i * classes + class_idx as usize] = 1.0;
                }
            }
            one_hot
        } else {
            return Err("tensor_cross_entropy target must be one-hot [batch, classes] or class index [batch]".to_string());
        };
        if target_data.len() != batch * classes {
            return Err("tensor_cross_entropy target data length mismatch".to_string());
        }
        let mut probs = vec![0.0; batch * classes];
        let mut loss = 0.0;
        for i in 0..batch {
            let row = &logits.data[i * classes..(i + 1) * classes];
            let max_v = row.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            let mut sum_exp = 0.0;
            for j in 0..classes {
                let ex = (row[j] - max_v).exp();
                probs[i * classes + j] = ex;
                sum_exp += ex;
            }
            for j in 0..classes {
                probs[i * classes + j] /= sum_exp.max(1e-12);
                let y = target_data[i * classes + j];
                if y != 0.0 {
                    loss += -y * probs[i * classes + j].max(1e-12).ln();
                }
            }
        }
        loss /= batch as f64;
        let out = TensorCore {
            shape: vec![1],
            data: vec![loss],
            dtype: logits.dtype,
            device: logits.device,
        };
        let requires_grad = tensor_output_requires_grad(logits_ptr, Some(target_ptr));
        let grad_fn = if requires_grad {
            TensorGradFn::CrossEntropy {
                logits: logits_ptr,
                target: target_ptr,
                probs,
                target_data: std::mem::take(&mut target_data),
                batch,
                classes,
            }
        } else {
            TensorGradFn::None
        };
        let backend = require_tensor_ptr(logits_ptr)?.backend;
        Ok(new_tensor_from_core(out, backend, requires_grad, grad_fn))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_set_backend(name_ptr: i64) -> i64 {
    let name = clone_string(name_ptr);
    let Some(kind) = parse_backend_name(&name) else {
        raise_runtime_error(format!(
            "unknown tensor backend '{}'; expected cpu-ref|aten|onnxruntime",
            name
        ));
        return 0;
    };
    set_default_backend(kind);
    1
}

#[no_mangle]
pub extern "C" fn talqor_tensor_get_backend() -> i64 {
    string_ptr(backend_name(get_default_backend()))
}

#[no_mangle]
pub extern "C" fn talqor_tensor_backend_of(tensor_ptr: i64) -> i64 {
    match require_tensor_ptr(tensor_ptr) {
        Ok(tensor) => string_ptr(backend_name(tensor.backend)),
        Err(error) => {
            raise_runtime_error(error);
            string_ptr("unknown")
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_tensor_to_device(tensor_ptr: i64, device_ptr: i64) -> i64 {
    make_tensor_or_raise((|| {
        let tensor = require_tensor_ptr(tensor_ptr)?;
        let device_name_str = clone_string(device_ptr);
        let Some(device) = parse_device_name(&device_name_str) else {
            return Err(format!(
                "unsupported device '{}' (supported: cpu; cuda requires backend integration)",
                device_name_str
            ));
        };
        if device != TENSOR_DEVICE_CPU {
            return Err("only cpu device is available in current build".to_string());
        }
        if tensor.device == device {
            talqor_arc_retain(TAG_TENSOR, tensor_ptr);
            return Ok(tensor_ptr);
        }
        let core = tensor_to_core(tensor_ptr)?;
        Ok(new_tensor_from_core(
            TensorCore { device, ..core },
            tensor.backend,
            tensor.requires_grad != 0,
            TensorGradFn::None,
        ))
    })())
}

#[no_mangle]
pub extern "C" fn talqor_tensor_device_of(tensor_ptr: i64) -> i64 {
    match require_tensor_ptr(tensor_ptr) {
        Ok(tensor) => string_ptr(device_name(tensor.device)),
        Err(error) => {
            raise_runtime_error(error);
            string_ptr("unknown")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tensor_matmul_and_backward_work() {
        let a_data = vec_f64_to_list(&[1.0, 2.0, 3.0, 4.0]);
        let a_shape = vec_i64_to_list(&[2, 2]);
        let b_data = vec_f64_to_list(&[5.0, 6.0, 7.0, 8.0]);
        let b_shape = vec_i64_to_list(&[2, 2]);
        let a = talqor_tensor_from_list_grad(a_data, a_shape, 1);
        let b = talqor_tensor_from_list_grad(b_data, b_shape, 1);
        let c = talqor_tensor_matmul(a, b);
        let m = talqor_tensor_mean(c);
        talqor_tensor_backward(m);

        let ga = talqor_tensor_grad(a);
        let gb = talqor_tensor_grad(b);
        let ga_list = talqor_tensor_data(ga);
        let gb_list = talqor_tensor_data(gb);
        let ga_vals = list_to_f64_vec(ga_list);
        let gb_vals = list_to_f64_vec(gb_list);
        assert_eq!(ga_vals.len(), 4);
        assert_eq!(gb_vals.len(), 4);
        assert!(ga_vals.iter().all(|v| v.is_finite()));
        assert!(gb_vals.iter().all(|v| v.is_finite()));

        talqor_arc_release(TAG_TENSOR, ga);
        talqor_arc_release(TAG_TENSOR, gb);
        talqor_arc_release(TAG_TENSOR, m);
        talqor_arc_release(TAG_TENSOR, c);
        talqor_arc_release(TAG_TENSOR, a);
        talqor_arc_release(TAG_TENSOR, b);
    }

    #[test]
    fn tensor_conv2d_valid_shape() {
        let input = talqor_tensor_from_list(
            vec_f64_to_list(&[
                1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0,
            ]),
            vec_i64_to_list(&[4, 4]),
        );
        let kernel = talqor_tensor_from_list(
            vec_f64_to_list(&[1.0, 0.0, 0.0, 1.0]),
            vec_i64_to_list(&[2, 2]),
        );
        let out = talqor_tensor_conv2d_valid(input, kernel);
        let shape = list_to_i64_vec(talqor_tensor_shape(out));
        assert_eq!(shape, vec![3, 3]);
        talqor_arc_release(TAG_TENSOR, out);
        talqor_arc_release(TAG_TENSOR, input);
        talqor_arc_release(TAG_TENSOR, kernel);
    }

    #[test]
    fn parameter_and_module_registry_work() {
        let p = talqor_tensor_from_list(
            vec_f64_to_list(&[0.1, -0.2, 0.3, -0.4]),
            vec_i64_to_list(&[2, 2]),
        );
        let parameter = talqor_tensor_parameter(p);
        assert_eq!(talqor_tensor_requires_grad(parameter), 1);

        let module = talqor_tensor_module_new();
        talqor_tensor_module_add_parameter(module, parameter);
        talqor_tensor_module_add_parameter(module, parameter);

        let params = talqor_tensor_module_parameters(module);
        let list = unsafe { &*(params as *const TalqorList) };
        assert_eq!(list.data.len(), 1);
        assert_eq!(list.elem_tag, TAG_TENSOR);
        assert!(list.tags.is_empty());
        assert_eq!(talqor_list_get_tag(params, 0), TAG_TENSOR);

        // Guard against corrupting non-tensor typed lists passed as module_ptr.
        talqor_clear_exception();
        let int_list = talqor_typed_list_with_capacity(TAG_INT, 2);
        talqor_typed_list_push_i64(int_list, 42);
        talqor_tensor_module_add_parameter(int_list, parameter);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
        assert_eq!(unsafe { (*(int_list as *const TalqorList)).elem_tag }, TAG_INT);
        assert_eq!(talqor_list_len(int_list), 1);
        talqor_arc_release(TAG_LIST, int_list);

        talqor_arc_release(TAG_LIST, params);
        talqor_arc_release(TAG_LIST, module);
        talqor_arc_release(TAG_TENSOR, parameter);
        talqor_arc_release(TAG_TENSOR, p);
    }

    #[test]
    fn tensor_matmul_rank1_sets_exception_without_panic() {
        talqor_clear_exception();
        let a_data = vec_f64_to_list(&[1.0, 2.0, 3.0]);
        let a_shape = vec_i64_to_list(&[3]);
        let b_data = vec_f64_to_list(&[4.0, 5.0, 6.0]);
        let b_shape = vec_i64_to_list(&[3]);
        let a = talqor_tensor_from_list(a_data, a_shape);
        let b = talqor_tensor_from_list(b_data, b_shape);
        assert_eq!(talqor_has_exception(), 0);

        let out = talqor_tensor_matmul(a, b);
        assert_eq!(out, 0);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_arc_release(TAG_TENSOR, a);
        talqor_arc_release(TAG_TENSOR, b);
        talqor_arc_release(TAG_LIST, a_data);
        talqor_arc_release(TAG_LIST, a_shape);
        talqor_arc_release(TAG_LIST, b_data);
        talqor_arc_release(TAG_LIST, b_shape);
    }

    #[test]
    fn tensor_conv2d_valid_oversized_kernel_sets_exception_without_panic() {
        talqor_clear_exception();
        let in_data = vec_f64_to_list(&[1.0; 4]);
        let in_shape = vec_i64_to_list(&[2, 2]);
        let k_data = vec_f64_to_list(&[1.0; 9]);
        let k_shape = vec_i64_to_list(&[3, 3]);
        let input = talqor_tensor_from_list(in_data, in_shape);
        let kernel = talqor_tensor_from_list(k_data, k_shape);
        assert_eq!(talqor_has_exception(), 0);

        let out = talqor_tensor_conv2d_valid(input, kernel);
        assert_eq!(out, 0);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_arc_release(TAG_TENSOR, input);
        talqor_arc_release(TAG_TENSOR, kernel);
        talqor_arc_release(TAG_LIST, in_data);
        talqor_arc_release(TAG_LIST, in_shape);
        talqor_arc_release(TAG_LIST, k_data);
        talqor_arc_release(TAG_LIST, k_shape);
    }

    #[test]
    fn tensor_null_storage_and_adam_length_mismatch_do_not_panic() {
        talqor_clear_exception();
        let null_storage_tensor = new_tensor_with_storage(
            0,
            vec![2],
            vec![1],
            0,
            TENSOR_DTYPE_F64,
            TENSOR_DEVICE_CPU,
            TENSOR_BACKEND_CPU_REF,
            true,
            TensorGradFn::None,
        );
        assert!(tensor_collect_data(unsafe { &*(null_storage_tensor as *const TalqorTensor) }).is_err());

        let slice_out = talqor_tensor_slice(null_storage_tensor, 0, 1);
        assert_eq!(slice_out, 0);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        let p_data = vec_f64_to_list(&[1.0, 2.0]);
        let p_shape = vec_i64_to_list(&[2]);
        let param = talqor_tensor_from_list_grad(p_data, p_shape, 1);
        let m_data = vec_f64_to_list(&[0.0, 0.0, 0.0]);
        let m_shape = vec_i64_to_list(&[3]);
        let m = talqor_tensor_from_list(m_data, m_shape);
        let v_data = vec_f64_to_list(&[0.0, 0.0, 0.0]);
        let v_shape = vec_i64_to_list(&[3]);
        let v = talqor_tensor_from_list(v_data, v_shape);
        unsafe {
            (*(param as *mut TalqorTensor)).grad_data = Some(vec![0.5, 0.5, 0.5]);
        }
        talqor_tensor_adam_step(param, m, v, 0.01, 0.9, 0.999, 1e-8, 1);

        talqor_arc_release(TAG_TENSOR, v);
        talqor_arc_release(TAG_TENSOR, m);
        talqor_arc_release(TAG_TENSOR, param);
        talqor_arc_release(TAG_TENSOR, null_storage_tensor);
        talqor_arc_release(TAG_LIST, v_shape);
        talqor_arc_release(TAG_LIST, v_data);
        talqor_arc_release(TAG_LIST, m_shape);
        talqor_arc_release(TAG_LIST, m_data);
        talqor_arc_release(TAG_LIST, p_shape);
        talqor_arc_release(TAG_LIST, p_data);
    }

    #[test]
    fn optimizer_steps_reject_aliased_pointers_and_update_distinct_tensors() {
        let p_data = vec_f64_to_list(&[2.0, 4.0]);
        let p_shape = vec_i64_to_list(&[2]);
        let param = talqor_tensor_from_list_grad(p_data, p_shape, 1);
        let m_data = vec_f64_to_list(&[0.0, 0.0]);
        let m_shape = vec_i64_to_list(&[2]);
        let m = talqor_tensor_from_list(m_data, m_shape);
        let v_data = vec_f64_to_list(&[0.0, 0.0]);
        let v_shape = vec_i64_to_list(&[2]);
        let v = talqor_tensor_from_list(v_data, v_shape);

        unsafe {
            (*(param as *mut TalqorTensor)).grad_data = Some(vec![1.0, -1.0]);
        }

        // Aliased pointers must not create overlapping &mut borrows or mutate param.
        talqor_tensor_momentum_step(param, param, 0.1, 0.9);
        talqor_tensor_adam_step(param, param, v, 0.1, 0.9, 0.999, 1e-8, 1);
        talqor_tensor_adam_step(param, m, param, 0.1, 0.9, 0.999, 1e-8, 1);
        talqor_tensor_adam_step(param, m, m, 0.1, 0.9, 0.999, 1e-8, 1);
        assert_eq!(unsafe { (*(param as *const TalqorTensor)).version_counter }, 0);

        // Distinct tensors update cleanly.
        talqor_tensor_momentum_step(param, m, 0.1, 0.9);
        assert_eq!(unsafe { (*(param as *const TalqorTensor)).version_counter }, 1);
        talqor_tensor_adam_step(param, m, v, 0.01, 0.9, 0.999, 1e-8, 1);
        assert_eq!(unsafe { (*(param as *const TalqorTensor)).version_counter }, 2);

        talqor_arc_release(TAG_TENSOR, v);
        talqor_arc_release(TAG_TENSOR, m);
        talqor_arc_release(TAG_TENSOR, param);
        talqor_arc_release(TAG_LIST, v_shape);
        talqor_arc_release(TAG_LIST, v_data);
        talqor_arc_release(TAG_LIST, m_shape);
        talqor_arc_release(TAG_LIST, m_data);
        talqor_arc_release(TAG_LIST, p_shape);
        talqor_arc_release(TAG_LIST, p_data);
    }

    #[test]
    fn strided_bounds_numel_overflow_and_empty_slice_return_errors_without_panic() {
        talqor_clear_exception();

        // Capacity-overflowing numel (> isize::MAX / 8) must fail checked_numel.
        let huge_dim = (MAX_TENSOR_NUMEL as i64) + 1;
        assert!(checked_numel(&[huge_dim]).is_err());
        assert!(checked_numel(&[1_i64 << 32, 1_i64 << 30]).is_err());
        // contiguous_stride must not panic on signed i64 multiplication overflow.
        let _ = contiguous_stride(&[i64::MAX, 4]);

        // Malformed negative offset, mismatched stride rank, and overflowing stride must return Err.
        let storage_ptr = allocate_storage(
            TENSOR_BACKEND_CPU_REF,
            TENSOR_DEVICE_CPU,
            vec![1.0, 2.0, 3.0, 4.0],
        );
        tensor_storage_retain(storage_ptr);
        tensor_storage_retain(storage_ptr);

        let neg_offset = new_tensor_with_storage(
            storage_ptr,
            vec![2, 2],
            vec![2, 1],
            -1,
            TENSOR_DTYPE_F64,
            TENSOR_DEVICE_CPU,
            TENSOR_BACKEND_CPU_REF,
            false,
            TensorGradFn::None,
        );
        assert!(tensor_collect_data(unsafe { &*(neg_offset as *const TalqorTensor) }).is_err());
        assert!(
            tensor_scatter_data(unsafe { &mut *(neg_offset as *mut TalqorTensor) }, &[0.0; 4])
                .is_err()
        );

        let bad_stride_rank = new_tensor_with_storage(
            storage_ptr,
            vec![2, 2],
            vec![1],
            0,
            TENSOR_DTYPE_F64,
            TENSOR_DEVICE_CPU,
            TENSOR_BACKEND_CPU_REF,
            false,
            TensorGradFn::None,
        );
        assert!(
            tensor_collect_data(unsafe { &*(bad_stride_rank as *const TalqorTensor) }).is_err()
        );

        let overflow_stride = new_tensor_with_storage(
            storage_ptr,
            vec![2, 2],
            vec![i64::MAX, -5],
            0,
            TENSOR_DTYPE_F64,
            TENSOR_DEVICE_CPU,
            TENSOR_BACKEND_CPU_REF,
            false,
            TensorGradFn::None,
        );
        assert!(
            tensor_collect_data(unsafe { &*(overflow_stride as *const TalqorTensor) }).is_err()
        );
        assert!(
            tensor_scatter_data(
                unsafe { &mut *(overflow_stride as *mut TalqorTensor) },
                &[0.0; 4]
            )
            .is_err()
        );

        // Empty slices (start == end or clamped out-of-range) must raise an exception instead of creating dim 0.
        let t_data = vec_f64_to_list(&[10.0, 20.0, 30.0]);
        let t_shape = vec_i64_to_list(&[3]);
        let t = talqor_tensor_from_list(t_data, t_shape);
        assert_eq!(talqor_has_exception(), 0);

        for (start, end) in [(1, 1), (0, 0), (5, 10), (-10, -5)] {
            let empty = talqor_tensor_slice(t, start, end);
            assert_eq!(empty, 0);
            assert_eq!(talqor_has_exception(), 1);
            talqor_clear_exception();
        }

        let valid = talqor_tensor_slice(t, 1, 3);
        assert_ne!(valid, 0);
        assert_eq!(talqor_has_exception(), 0);
        let valid_shape = talqor_tensor_shape(valid);
        assert_eq!(list_to_i64_vec(valid_shape), vec![2]);

        talqor_arc_release(TAG_LIST, valid_shape);
        talqor_arc_release(TAG_TENSOR, valid);
        talqor_arc_release(TAG_TENSOR, t);
        talqor_arc_release(TAG_LIST, t_shape);
        talqor_arc_release(TAG_LIST, t_data);
        talqor_arc_release(TAG_TENSOR, overflow_stride);
        talqor_arc_release(TAG_TENSOR, bad_stride_rank);
        talqor_arc_release(TAG_TENSOR, neg_offset);
    }
}
