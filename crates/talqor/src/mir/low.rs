//! Backend-independent Typed LowMIR.
//!
//! LowMIR is a persistent, verified hand-off from SSA MidMIR to native
//! backends.  It exposes physical scalar/pointer categories, memory effects,
//! alias classes and proof-bearing unchecked operations without committing to
//! either Cranelift or LLVM data structures.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::TyKind;
use crate::mir::mid::{
    MidAliasClass, MidBlock, MidEffectDefinition, MidEffectId, MidFunction, MidMemoryOp,
    MidOperand, MidOperandKind, MidRValue, MidTerminator, MidValueDefinition,
};
use crate::mir::{
    BlockId, LocalId, MirBlock, MirFuncSig, MirFunction, MirLocal, MirModule, MirOperand,
    MirRValue, MirStmt, MirTerminator,
};
use std::sync::atomic::{AtomicUsize, Ordering};

pub type LowValueId = u32;
pub type LowProofId = u32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowScalarType {
    I1,
    I64,
    F64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowPointerKind {
    String,
    Object,
    List,
    Tuple,
    Dict,
    Vector,
    Closure,
    Iterator,
    Exception,
    Task,
    PyObject,
    Tensor,
    Slice,
    Buffer,
    TextSink,
    TaskFrame,
    Opaque,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowType {
    Void,
    Unit,
    Scalar(LowScalarType),
    Pointer(LowPointerKind),
}

impl LowType {
    pub const I1: Self = Self::Scalar(LowScalarType::I1);
    pub const I64: Self = Self::Scalar(LowScalarType::I64);
    pub const F64: Self = Self::Scalar(LowScalarType::F64);

    pub fn from_tykind(ty: &TyKind) -> Self {
        match ty {
            TyKind::Int64
            | TyKind::Class(_)
            | TyKind::List(_)
            | TyKind::Nullable(_)
            | TyKind::Any => Self::I64,
            TyKind::Float64 => Self::F64,
            TyKind::Bool => Self::I1,
            TyKind::None => Self::Unit,
            TyKind::Void => Self::Void,
            TyKind::String => Self::Pointer(LowPointerKind::String),
            TyKind::Object => Self::Pointer(LowPointerKind::Object),
            TyKind::Tuple => Self::Pointer(LowPointerKind::Tuple),
            TyKind::Dict => Self::Pointer(LowPointerKind::Dict),
            TyKind::Vector => Self::Pointer(LowPointerKind::Vector),
            TyKind::Closure => Self::Pointer(LowPointerKind::Closure),
            TyKind::Iterator => Self::Pointer(LowPointerKind::Iterator),
            TyKind::Exception => Self::Pointer(LowPointerKind::Exception),
            TyKind::Task => Self::Pointer(LowPointerKind::Task),
            TyKind::PyObject => Self::Pointer(LowPointerKind::PyObject),
            TyKind::Tensor => Self::Pointer(LowPointerKind::Tensor),
        }
    }

    fn is_address(self) -> bool {
        matches!(self, Self::I64 | Self::Pointer(_))
    }
}

#[derive(Debug, Clone)]
pub struct LowFunction {
    pub name: String,
    pub source_sig: MirFuncSig,
    pub signature: LowSignature,
    pub source_local_types: Vec<LowType>,
    pub blocks: Vec<LowBlock>,
    pub values: Vec<LowValue>,
    pub effects: Vec<LowEffectValue>,
    pub entry_effect: MidEffectId,
    pub proofs: Vec<LowProof>,
    pub is_closure_body: bool,
    pub is_async_resume: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowSignature {
    pub params: Vec<LowType>,
    pub return_ty: LowType,
    pub abi: CallConvention,
}

#[derive(Debug, Clone)]
pub struct LowBlock {
    pub id: BlockId,
    pub params: Vec<LowBlockParam>,
    pub effect_param: Option<LowEffectParam>,
    pub instructions: Vec<LowInstruction>,
    pub terminator: LowTerminator,
}

#[derive(Debug, Clone)]
pub struct LowBlockParam {
    pub value: LowValueId,
    pub ty: LowType,
    pub incoming: Vec<(BlockId, LowOperand)>,
}

#[derive(Debug, Clone)]
pub struct LowEffectParam {
    pub token: MidEffectId,
    pub incoming: Vec<(BlockId, MidEffectId)>,
}

#[derive(Debug, Clone)]
pub struct LowInstruction {
    pub result: LowValueId,
    pub ty: LowType,
    pub op: LowOp,
    pub effect: LowEffectKind,
    pub effect_flow: Option<LowEffectFlow>,
}

#[derive(Debug, Clone)]
pub struct LowValue {
    pub id: LowValueId,
    pub ty: LowType,
    pub definition: LowValueDefinition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LowValueDefinition {
    Parameter { index: usize },
    Undef,
    BlockParam { block: BlockId },
    Instruction { block: BlockId, index: usize },
}

#[derive(Debug, Clone)]
pub struct LowEffectValue {
    pub id: MidEffectId,
    pub definition: LowEffectDefinition,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LowEffectDefinition {
    Entry,
    BlockParam { block: BlockId },
    Instruction { block: BlockId, index: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LowEffectFlow {
    pub input: MidEffectId,
    pub output: MidEffectId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LowEffectKind {
    Pure,
    Read,
    Write,
    Allocate,
    Control,
    Unknown,
}

impl LowEffectKind {
    pub const fn requires_token(self) -> bool {
        !matches!(self, Self::Pure)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct LowOperand {
    pub ty: LowType,
    pub kind: LowOperandKind,
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowOperandKind {
    Value(LowValueId),
    ConstInt(i64),
    ConstFloat(f64),
    ConstBool(bool),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallConvention {
    Talqor,
    C,
    Runtime,
    Closure,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArgumentAccess {
    None,
    Read,
    Write,
    ReadWrite,
    Capture,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallEffects {
    pub reads_memory: bool,
    pub writes_memory: bool,
    pub allocates: bool,
    pub may_throw: bool,
    pub may_suspend: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallAbi {
    pub convention: CallConvention,
    pub params: Vec<LowType>,
    pub return_ty: LowType,
    pub argument_access: Vec<ArgumentAccess>,
    pub effects: CallEffects,
    pub returns_fresh: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowAliasClass {
    Unknown,
    Stack(LocalId),
    ContainerData(LowValueId),
    TaskFrame(LowValueId),
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowOp {
    Copy(LowOperand),
    Binary {
        op: BinaryOp,
        left: LowOperand,
        right: LowOperand,
    },
    Unary {
        op: UnaryOp,
        operand: LowOperand,
    },
    Load {
        address: LowOperand,
        loaded_ty: LowType,
        alias: LowAliasClass,
        alignment: u32,
    },
    Store {
        address: LowOperand,
        value: LowOperand,
        stored_ty: LowType,
        alias: LowAliasClass,
        alignment: u32,
    },
    Guard {
        condition: LowOperand,
        proof: LowProofId,
    },
    Assume {
        condition: LowOperand,
    },
    SliceGuard {
        base: LowOperand,
        start: LowOperand,
        end: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
    },
    SliceLoadUnchecked {
        slice: LowOperand,
        index: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
        alias: LowAliasClass,
    },
    VectorGetChecked {
        vector: LowOperand,
        index: LowOperand,
        element_ty: LowType,
    },
    VectorLoadUnchecked {
        vector: LowOperand,
        index: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
        alias: LowAliasClass,
    },
    ListGetChecked {
        list: LowOperand,
        index: LowOperand,
        element_ty: LowType,
    },
    ListLoadUnchecked {
        list: LowOperand,
        index: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
        alias: LowAliasClass,
    },
    BufferAlloc {
        capacity: LowOperand,
        element_ty: LowType,
    },
    BufferPushUnchecked {
        buffer: LowOperand,
        value: LowOperand,
        proof: LowProofId,
    },
    BufferLoadUnchecked {
        buffer: LowOperand,
        index: LowOperand,
        element_ty: LowType,
        proof: LowProofId,
    },
    BufferMaterialize {
        buffer: LowOperand,
        result_kind: LowPointerKind,
    },
    Text(TextOp),
    Task(TaskOp),
    Call {
        callee: LowCallee,
        args: Vec<LowOperand>,
        abi: CallAbi,
    },
    FunctionAddress(String),
    Print {
        value: LowOperand,
    },
    StringFrom {
        value: LowOperand,
    },
    StringConcat {
        left: LowOperand,
        right: LowOperand,
    },
    StringLiteral(String),
    ImmortalStringLiteral(String),
    Power {
        left: LowOperand,
        right: LowOperand,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum TextOp {
    New { capacity: LowOperand },
    AppendBytes { sink: LowOperand, bytes: String },
    AppendInt { sink: LowOperand, value: LowOperand },
    AppendFloat { sink: LowOperand, value: LowOperand },
    AppendBool { sink: LowOperand, value: LowOperand },
    Len { sink: LowOperand },
    Clear { sink: LowOperand },
    Finish { sink: LowOperand },
}

#[derive(Debug, Clone, PartialEq)]
pub enum TaskOp {
    ReadyValue {
        value: LowOperand,
    },
    Poll {
        task: LowOperand,
    },
    FrameLoad {
        frame: LowOperand,
        slot: LowOperand,
        loaded_ty: LowType,
        alias: LowAliasClass,
    },
    FrameStore {
        frame: LowOperand,
        slot: LowOperand,
        value: LowOperand,
        alias: LowAliasClass,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowCallee {
    Direct(String),
    Runtime(String),
    Closure(LowOperand),
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowTerminator {
    Return(LowOperand),
    ReturnVoid,
    Goto(BlockId),
    Branch {
        cond: LowOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
}

#[derive(Debug, Clone)]
pub struct LowProof {
    pub id: LowProofId,
    pub kind: LowProofKind,
    pub definition: LowProofDefinition,
}

#[derive(Debug, Clone, PartialEq)]
pub enum LowProofKind {
    DominatingGuard {
        condition: LowOperand,
    },
    BranchBounds {
        condition: LowOperand,
        index: LowOperand,
        upper_bound: LowOperand,
        guarded_block: BlockId,
    },
    SliceBounds {
        base: LowOperand,
        start: LowOperand,
        end: LowOperand,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LowProofDefinition {
    pub block: BlockId,
    pub instruction: usize,
}

impl LowFunction {
    pub fn from_mid(mid: &MidFunction) -> Result<Self, String> {
        mid.verify()?;
        LowBuilder::new(mid).build()
    }

    pub fn verify(&self) -> Result<(), String> {
        LowVerifier::new(self)?.verify()
    }
}

/// Result of selecting the persistent LowMIR path for a backend module.
///
/// Backends consume `module`; `diagnostics` makes every conservative fallback
/// inspectable without changing program output. Process-wide counters are also
/// available through [`low_codegen_counters`].
#[derive(Debug, Clone)]
pub struct LowCodegenPreparation {
    pub module: MirModule,
    pub lowered_functions: usize,
    pub fallback_functions: usize,
    pub diagnostics: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct LowCodegenSummary {
    pub lowered_functions: usize,
    pub fallback_functions: usize,
    pub diagnostics: Vec<String>,
}

static LOW_CODEGEN_LOWERED: AtomicUsize = AtomicUsize::new(0);
static LOW_CODEGEN_FALLBACK: AtomicUsize = AtomicUsize::new(0);

/// Cumulative `(lowered, fallback)` function counts for compiler diagnostics.
pub fn low_codegen_counters() -> (usize, usize) {
    (
        LOW_CODEGEN_LOWERED.load(Ordering::Relaxed),
        LOW_CODEGEN_FALLBACK.load(Ordering::Relaxed),
    )
}

/// Build the common backend input from verified MidMIR/LowMIR.
///
/// The first production slice deliberately covers scalar/control functions.
/// Anything outside that contract retains the already-verified Semantic MIR
/// implementation and records an explicit fallback reason. This gives both
/// Cranelift and LLVM precisely the same LowMIR interpretation.
pub fn prepare_module_for_codegen(source: &MirModule) -> LowCodegenPreparation {
    let mut functions = Vec::with_capacity(source.functions.len());
    let mut diagnostics = Vec::new();
    let mut lowered_functions = 0;

    for function in &source.functions {
        match prepare_function_for_codegen(function) {
            Ok(lowered) => {
                lowered_functions += 1;
                functions.push(lowered);
            }
            Err(reason) => {
                diagnostics.push(format!("LowMIR fallback '{}': {reason}", function.name));
                functions.push(function.clone());
            }
        }
    }

    let fallback_functions = source.functions.len() - lowered_functions;
    LOW_CODEGEN_LOWERED.fetch_add(lowered_functions, Ordering::Relaxed);
    LOW_CODEGEN_FALLBACK.fetch_add(fallback_functions, Ordering::Relaxed);

    LowCodegenPreparation {
        module: MirModule {
            functions,
            externs: source.externs.clone(),
            type_layouts: source.type_layouts.clone(),
        },
        lowered_functions,
        fallback_functions,
        diagnostics,
    }
}

/// Analyze selection for `--mir-stats` without mutating process counters.
pub fn summarize_module_for_codegen(source: &MirModule) -> LowCodegenSummary {
    let mut lowered_functions = 0;
    let mut diagnostics = Vec::new();
    for function in &source.functions {
        match prepare_function_for_codegen(function) {
            Ok(_) => lowered_functions += 1,
            Err(reason) => {
                diagnostics.push(format!("LowMIR fallback '{}': {reason}", function.name))
            }
        }
    }
    LowCodegenSummary {
        lowered_functions,
        fallback_functions: source.functions.len() - lowered_functions,
        diagnostics,
    }
}

fn prepare_function_for_codegen(source: &MirFunction) -> Result<MirFunction, String> {
    let mid = MidFunction::from_mir(source).map_err(|error| format!("MidMIR: {error}"))?;
    let low = LowFunction::from_mid(&mid).map_err(|error| format!("LowMIR: {error}"))?;
    if let Some(callee) = source.blocks.iter().find_map(|block| {
        block.stmts.iter().find_map(|stmt| match stmt {
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                if is_semantic_mir_only_layout_intrinsic(func) =>
            {
                Some(func.as_str())
            }
            _ => None,
        })
    }) {
        return Err(format!(
            "runtime intrinsic '{callee}' requires Semantic MIR codegen"
        ));
    }
    let lowered = scalar_low_to_backend_mir(&low)?;
    if let Some(ptr_ty) = source
        .sig
        .params
        .iter()
        .chain(std::iter::once(&source.sig.return_ty))
        .chain(source.locals.iter().map(|local| &local.ty))
        .find(|ty| ty.is_pointer())
    {
        return Err(format!("unsupported pointer type {ptr_ty:?}"));
    }
    Ok(lowered)
}

fn is_semantic_mir_only_layout_intrinsic(func: &str) -> bool {
    matches!(
        func,
        "talqor_intrinsic_struct_stack_alloc"
            | "talqor_intrinsic_obj_alloc_fixed"
            | "talqor_intrinsic_struct_box"
            | "talqor_intrinsic_struct_unbox"
    )
}

fn scalar_low_to_backend_mir(low: &LowFunction) -> Result<MirFunction, String> {
    low.verify()?;
    for ty in low
        .signature
        .params
        .iter()
        .chain(std::iter::once(&low.signature.return_ty))
    {
        low_scalar_tykind(*ty)?;
    }
    for value in &low.values {
        low_scalar_tykind(value.ty)?;
    }

    for (index, parameter) in low.signature.params.iter().enumerate() {
        let value = low
            .values
            .get(index)
            .ok_or_else(|| format!("missing SSA parameter value v{index}"))?;
        if value.definition != (LowValueDefinition::Parameter { index }) || value.ty != *parameter {
            return Err(format!(
                "SSA parameter v{index} does not match ABI position {index}"
            ));
        }
    }

    let mut locals = low
        .values
        .iter()
        .map(|value| {
            let ty = match value.definition {
                LowValueDefinition::Parameter { index } => low
                    .source_sig
                    .params
                    .get(index)
                    .cloned()
                    .unwrap_or(low_scalar_tykind(value.ty)?),
                _ => low_scalar_tykind(value.ty)?,
            };
            Ok(MirLocal {
                id: value.id,
                name: format!("__low_v{}", value.id),
                ty,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;

    let original_block_count = low.blocks.len() as BlockId;
    let mut next_block = original_block_count;
    let mut edge_blocks = BTreeMap::<(BlockId, BlockId), BlockId>::new();
    let mut synthetic = Vec::new();

    for block in &low.blocks {
        for successor in low_successors(&block.terminator) {
            let params = &low.blocks[successor as usize].params;
            if params.is_empty() {
                continue;
            }
            let edge = next_block;
            next_block += 1;
            edge_blocks.insert((block.id, successor), edge);
            // Materialize every source before assigning any phi destination.
            // This is a true parallel copy even for a loop-carried swap
            // (p0 <- p1, p1 <- p0).
            let mut staged = Vec::with_capacity(params.len());
            for param in params {
                let (_, incoming) = param
                    .incoming
                    .iter()
                    .find(|(pred, _)| *pred == block.id)
                    .ok_or_else(|| {
                        format!(
                            "b{successor} parameter v{} has no b{} input",
                            param.value, block.id
                        )
                    })?;
                let temp = locals.len() as LocalId;
                let ty = low_scalar_tykind(param.ty)?;
                locals.push(MirLocal {
                    id: temp,
                    name: format!("__low_edge_b{}_b{}_v{}", block.id, successor, param.value),
                    ty,
                });
                staged.push((param.value, temp, incoming));
            }
            let mut stmts = staged
                .iter()
                .map(|(_, temp, incoming)| {
                    Ok(MirStmt::Assign(
                        *temp,
                        MirRValue::Use(low_operand_to_mir(incoming)?),
                    ))
                })
                .collect::<Result<Vec<_>, String>>()?;
            stmts.extend(staged.iter().map(|(param, temp, _)| {
                MirStmt::Assign(*param, MirRValue::Use(MirOperand::Local(*temp)))
            }));
            synthetic.push(MirBlock {
                id: edge,
                stmts,
                terminator: Some(MirTerminator::Goto(successor)),
            });
        }
    }

    let mut blocks = low
        .blocks
        .iter()
        .map(|block| {
            let stmts = block
                .instructions
                .iter()
                .map(|instruction| {
                    Ok(MirStmt::Assign(
                        instruction.result,
                        low_op_to_mir(&instruction.op, instruction.ty)?,
                    ))
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(MirBlock {
                id: block.id,
                stmts,
                terminator: Some(low_terminator_to_mir(
                    block.id,
                    &block.terminator,
                    &edge_blocks,
                )?),
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    blocks.extend(synthetic);

    let function = MirFunction {
        name: low.name.clone(),
        sig: low.source_sig.clone(),
        locals,
        blocks,
        is_closure_body: low.is_closure_body,
        is_async_resume: low.is_async_resume,
        moved_locals: Default::default(),
    };
    crate::mir::opt::verify_function(&function)
        .map_err(|error| format!("backend adapter: {error}"))?;
    Ok(function)
}

fn low_scalar_tykind(ty: LowType) -> Result<TyKind, String> {
    match ty {
        LowType::I1 => Ok(TyKind::Bool),
        LowType::I64 => Ok(TyKind::Int64),
        LowType::F64 => Ok(TyKind::Float64),
        LowType::Void => Ok(TyKind::Void),
        LowType::Unit => Ok(TyKind::None),
        LowType::Pointer(kind) => Err(format!("unsupported pointer type {kind:?}")),
    }
}

fn low_operand_to_mir(operand: &LowOperand) -> Result<MirOperand, String> {
    low_scalar_tykind(operand.ty)?;
    Ok(match operand.kind {
        LowOperandKind::Value(value) => MirOperand::Local(value),
        LowOperandKind::ConstInt(value) => MirOperand::ConstInt(value),
        LowOperandKind::ConstFloat(value) => MirOperand::ConstFloat(value),
        LowOperandKind::ConstBool(value) => MirOperand::ConstBool(value),
    })
}

fn low_op_to_mir(op: &LowOp, result_ty: LowType) -> Result<MirRValue, String> {
    Ok(match op {
        LowOp::Copy(value) => MirRValue::Use(low_operand_to_mir(value)?),
        LowOp::Binary { op, left, right } => MirRValue::BinaryOp(
            *op,
            low_operand_to_mir(left)?,
            low_operand_to_mir(right)?,
            low_scalar_tykind(result_ty)?,
        ),
        LowOp::Unary { op, operand } => MirRValue::UnaryOp(
            *op,
            low_operand_to_mir(operand)?,
            low_scalar_tykind(result_ty)?,
        ),
        LowOp::Call { callee, args, abi } => {
            let args = args
                .iter()
                .map(low_operand_to_mir)
                .collect::<Result<Vec<_>, _>>()?;
            match callee {
                LowCallee::Direct(func) => MirRValue::Call {
                    func: func.clone(),
                    args,
                    ret_ty: low_scalar_tykind(abi.return_ty)?,
                },
                LowCallee::Runtime(func) => {
                    if is_semantic_mir_only_layout_intrinsic(func) {
                        return Err(format!(
                            "runtime intrinsic '{func}' requires Semantic MIR codegen"
                        ));
                    }
                    MirRValue::RuntimeCall {
                        func: func.clone(),
                        args,
                        arg_types: abi
                            .params
                            .iter()
                            .copied()
                            .map(low_scalar_tykind)
                            .collect::<Result<Vec<_>, _>>()?,
                        ret_ty: low_scalar_tykind(abi.return_ty)?,
                    }
                }
                LowCallee::Closure(_) => return Err("closure call is outside scalar slice".into()),
            }
        }
        unsupported => {
            return Err(format!(
                "operation {unsupported:?} is outside scalar/control slice (result {result_ty:?})"
            ))
        }
    })
}

fn low_terminator_to_mir(
    block: BlockId,
    terminator: &LowTerminator,
    edges: &BTreeMap<(BlockId, BlockId), BlockId>,
) -> Result<MirTerminator, String> {
    let target = |successor| edges.get(&(block, successor)).copied().unwrap_or(successor);
    Ok(match terminator {
        LowTerminator::Return(value) => MirTerminator::Return(low_operand_to_mir(value)?),
        LowTerminator::ReturnVoid => MirTerminator::ReturnVoid,
        LowTerminator::Goto(successor) => MirTerminator::Goto(target(*successor)),
        LowTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => MirTerminator::Branch {
            cond: low_operand_to_mir(cond)?,
            then_block: target(*then_block),
            else_block: target(*else_block),
        },
    })
}

struct LowBuilder<'a> {
    mid: &'a MidFunction,
    proofs: Vec<LowProof>,
    guard_by_site: BTreeMap<(BlockId, usize), LowProofId>,
    dominators: Vec<BTreeSet<BlockId>>,
}

impl<'a> LowBuilder<'a> {
    fn new(mid: &'a MidFunction) -> Self {
        let predecessors = low_predecessors_from_mid(&mid.blocks);
        let dominators = compute_dominators(&predecessors);
        Self {
            mid,
            proofs: Vec::new(),
            guard_by_site: BTreeMap::new(),
            dominators,
        }
    }

    fn build(mut self) -> Result<LowFunction, String> {
        self.collect_guards()?;
        let blocks = self
            .mid
            .blocks
            .iter()
            .map(|block| self.lower_block(block))
            .collect::<Result<Vec<_>, _>>()?;
        let values = self
            .mid
            .values
            .iter()
            .map(|value| LowValue {
                id: value.id,
                ty: LowType::from_tykind(&value.ty),
                definition: lower_value_definition(value.definition),
            })
            .collect();
        let effects = self
            .mid
            .effects
            .iter()
            .map(|effect| LowEffectValue {
                id: effect.id,
                definition: lower_effect_definition(effect.definition),
            })
            .collect();
        let function = LowFunction {
            name: self.mid.name.clone(),
            source_sig: self.mid.sig.clone(),
            signature: LowSignature {
                params: self
                    .mid
                    .sig
                    .params
                    .iter()
                    .map(LowType::from_tykind)
                    .collect(),
                return_ty: LowType::from_tykind(&self.mid.sig.return_ty),
                abi: CallConvention::Talqor,
            },
            source_local_types: self
                .mid
                .source_locals
                .iter()
                .map(|local| LowType::from_tykind(&local.ty))
                .collect(),
            blocks,
            values,
            effects,
            entry_effect: self.mid.entry_effect,
            proofs: self.proofs,
            is_closure_body: self.mid.is_closure_body,
            is_async_resume: self.mid.is_async_resume,
        };
        function.verify()?;
        Ok(function)
    }

    fn collect_guards(&mut self) -> Result<(), String> {
        for block in &self.mid.blocks {
            for (index, instruction) in block.instructions.iter().enumerate() {
                if let MidRValue::Memory(MidMemoryOp::Guard(condition)) = &instruction.rvalue {
                    let condition = lower_operand(condition);
                    let id = self.proofs.len() as LowProofId;
                    self.guard_by_site.insert((block.id, index), id);
                    self.proofs.push(LowProof {
                        id,
                        kind: LowProofKind::DominatingGuard { condition },
                        definition: LowProofDefinition {
                            block: block.id,
                            instruction: index,
                        },
                    });
                }
            }
            let MidTerminator::Branch {
                cond, then_block, ..
            } = &block.terminator
            else {
                continue;
            };
            let MidOperandKind::Value(condition_value) = cond.kind else {
                continue;
            };
            let Some(value) = self.mid.values.get(condition_value as usize) else {
                continue;
            };
            let MidValueDefinition::Instruction {
                block: condition_block,
                index: condition_index,
            } = value.definition
            else {
                continue;
            };
            if condition_block != block.id {
                continue;
            }
            let Some(condition_instruction) = block.instructions.get(condition_index) else {
                continue;
            };
            let MidRValue::BinaryOp(BinaryOp::Lt, index, upper_bound, TyKind::Bool) =
                &condition_instruction.rvalue
            else {
                continue;
            };
            if index.ty != TyKind::Int64 || upper_bound.ty != TyKind::Int64 {
                continue;
            }
            let id = self.proofs.len() as LowProofId;
            self.proofs.push(LowProof {
                id,
                kind: LowProofKind::BranchBounds {
                    condition: lower_operand(cond),
                    index: lower_operand(index),
                    upper_bound: lower_operand(upper_bound),
                    guarded_block: *then_block,
                },
                definition: LowProofDefinition {
                    block: block.id,
                    instruction: block.instructions.len(),
                },
            });
        }
        Ok(())
    }

    fn lower_block(&self, block: &MidBlock) -> Result<LowBlock, String> {
        let instructions = block
            .instructions
            .iter()
            .enumerate()
            .map(|(index, instruction)| {
                let op = self.lower_rvalue(block.id, index, &instruction.rvalue)?;
                let effect = effect_for_op(&op);
                Ok(LowInstruction {
                    result: instruction.result,
                    ty: LowType::from_tykind(&instruction.ty),
                    op,
                    effect,
                    effect_flow: instruction.effect_flow.map(|flow| LowEffectFlow {
                        input: flow.input,
                        output: flow.output,
                    }),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(LowBlock {
            id: block.id,
            params: block
                .params
                .iter()
                .map(|param| LowBlockParam {
                    value: param.value,
                    ty: LowType::from_tykind(&param.ty),
                    incoming: param
                        .incoming
                        .iter()
                        .map(|(pred, operand)| (*pred, lower_operand(operand)))
                        .collect(),
                })
                .collect(),
            effect_param: block.effect_param.as_ref().map(|param| LowEffectParam {
                token: param.token,
                incoming: param.incoming.clone(),
            }),
            instructions,
            terminator: lower_terminator(&block.terminator),
        })
    }

    fn lower_rvalue(
        &self,
        block: BlockId,
        index: usize,
        rvalue: &MidRValue,
    ) -> Result<LowOp, String> {
        Ok(match rvalue {
            MidRValue::Use(value) => LowOp::Copy(lower_operand(value)),
            MidRValue::BinaryOp(op, left, right, _) => LowOp::Binary {
                op: *op,
                left: lower_operand(left),
                right: lower_operand(right),
            },
            MidRValue::UnaryOp(op, operand, _) => LowOp::Unary {
                op: *op,
                operand: lower_operand(operand),
            },
            MidRValue::Call { func, args, ret_ty } => LowOp::Call {
                callee: LowCallee::Direct(func.clone()),
                args: lower_operands(args),
                abi: conservative_call_abi(CallConvention::Talqor, args, ret_ty, false),
            },
            MidRValue::RuntimeCall {
                func,
                args,
                arg_types,
                ret_ty,
            } => self.lower_runtime_call(block, index, func, args, arg_types, ret_ty)?,
            MidRValue::ClosureCall {
                closure,
                args,
                arg_types,
                ret_ty,
            } => LowOp::Call {
                callee: LowCallee::Closure(lower_operand(closure)),
                args: lower_operands(args),
                abi: explicit_call_abi(CallConvention::Closure, arg_types, ret_ty, false),
            },
            MidRValue::FuncAddr(name) => LowOp::FunctionAddress(name.clone()),
            MidRValue::PrintInt(value)
            | MidRValue::PrintFloat(value)
            | MidRValue::PrintBool(value)
            | MidRValue::PrintStr(value) => LowOp::Print {
                value: lower_operand(value),
            },
            MidRValue::StrFromInt(value) | MidRValue::StrFromFloat(value) => LowOp::StringFrom {
                value: lower_operand(value),
            },
            MidRValue::StrConcat(left, right) => LowOp::StringConcat {
                left: lower_operand(left),
                right: lower_operand(right),
            },
            MidRValue::StringLit(value) => LowOp::StringLiteral(value.clone()),
            MidRValue::ImmortalStringLit(value) => LowOp::ImmortalStringLiteral(value.clone()),
            MidRValue::StringBuilderAppendLiteral { builder, text } => {
                LowOp::Text(TextOp::AppendBytes {
                    sink: lower_operand(builder),
                    bytes: text.clone(),
                })
            }
            MidRValue::PowInt(left, right) | MidRValue::PowFloat(left, right) => LowOp::Power {
                left: lower_operand(left),
                right: lower_operand(right),
            },
            MidRValue::Memory(memory) => match memory {
                MidMemoryOp::Load {
                    address,
                    loaded_ty,
                    alias,
                } => LowOp::Load {
                    address: lower_operand(address),
                    loaded_ty: LowType::from_tykind(loaded_ty),
                    alias: lower_alias(*alias),
                    alignment: natural_alignment(LowType::from_tykind(loaded_ty)),
                },
                MidMemoryOp::Store {
                    address,
                    value,
                    stored_ty,
                    alias,
                } => LowOp::Store {
                    address: lower_operand(address),
                    value: lower_operand(value),
                    stored_ty: LowType::from_tykind(stored_ty),
                    alias: lower_alias(*alias),
                    alignment: natural_alignment(LowType::from_tykind(stored_ty)),
                },
                MidMemoryOp::Guard(condition) => LowOp::Guard {
                    condition: lower_operand(condition),
                    proof: self.guard_by_site[&(block, index)],
                },
                MidMemoryOp::Assume(condition) => LowOp::Assume {
                    condition: lower_operand(condition),
                },
            },
        })
    }

    fn lower_runtime_call(
        &self,
        block: BlockId,
        index: usize,
        func: &str,
        args: &[MidOperand],
        arg_types: &[TyKind],
        ret_ty: &TyKind,
    ) -> Result<LowOp, String> {
        let lowered = lower_operands(args);
        let binary_args = || -> Result<(LowOperand, LowOperand), String> {
            if lowered.len() != 2 {
                return Err(format!(
                    "LowMIR lowering '{}': {func} expects two arguments",
                    self.mid.name
                ));
            }
            Ok((lowered[0].clone(), lowered[1].clone()))
        };
        match func {
            "talqor_vec_get" | "talqor_intrinsic_vector_get_unchecked_guarded" => {
                let (vector, index) = binary_args()?;
                Ok(LowOp::VectorGetChecked {
                    vector,
                    index,
                    element_ty: LowType::from_tykind(ret_ty),
                })
            }
            "talqor_intrinsic_vector_load_unchecked" => {
                let (vector, index_operand) = binary_args()?;
                let proof = self
                    .dominating_guard(block, index, &index_operand)
                    .ok_or_else(|| {
                    format!(
                        "LowMIR lowering '{}': unchecked vector load at b{block}:{index} has no dominating guard",
                        self.mid.name
                    )
                })?;
                let alias = match vector.kind {
                    LowOperandKind::Value(value) => LowAliasClass::ContainerData(value),
                    _ => LowAliasClass::Unknown,
                };
                Ok(LowOp::VectorLoadUnchecked {
                    vector,
                    index: index_operand,
                    element_ty: LowType::from_tykind(ret_ty),
                    proof,
                    alias,
                })
            }
            "talqor_list_get" => {
                let (list, index) = binary_args()?;
                Ok(LowOp::ListGetChecked {
                    list,
                    index,
                    element_ty: LowType::from_tykind(ret_ty),
                })
            }
            _ => Ok(LowOp::Call {
                callee: LowCallee::Runtime(func.to_string()),
                args: lowered,
                abi: explicit_call_abi(CallConvention::Runtime, arg_types, ret_ty, true),
            }),
        }
    }

    fn dominating_guard(
        &self,
        block: BlockId,
        instruction: usize,
        load_index: &LowOperand,
    ) -> Option<LowProofId> {
        self.proofs
            .iter()
            .filter(|proof| {
                let definition = proof.definition;
                match &proof.kind {
                    LowProofKind::DominatingGuard { .. } => {
                        (definition.block == block && definition.instruction < instruction)
                            || (definition.block != block
                                && self.dominators[block as usize].contains(&definition.block))
                    }
                    LowProofKind::BranchBounds {
                        index,
                        guarded_block,
                        ..
                    } => {
                        index == load_index
                            && self.dominators[block as usize].contains(guarded_block)
                    }
                    LowProofKind::SliceBounds { .. } => false,
                }
            })
            .max_by_key(|proof| {
                let same_block = usize::from(proof.definition.block == block);
                (
                    same_block,
                    self.dominators[proof.definition.block as usize].len(),
                    proof.definition.instruction,
                )
            })
            .map(|proof| proof.id)
    }
}

fn conservative_call_abi(
    convention: CallConvention,
    args: &[MidOperand],
    ret_ty: &TyKind,
    runtime: bool,
) -> CallAbi {
    explicit_call_abi(
        convention,
        &args.iter().map(|arg| arg.ty.clone()).collect::<Vec<_>>(),
        ret_ty,
        runtime,
    )
}

fn explicit_call_abi(
    convention: CallConvention,
    params: &[TyKind],
    ret_ty: &TyKind,
    runtime: bool,
) -> CallAbi {
    CallAbi {
        convention,
        params: params.iter().map(LowType::from_tykind).collect(),
        return_ty: LowType::from_tykind(ret_ty),
        argument_access: params
            .iter()
            .map(|ty| {
                if ty.is_pointer() {
                    ArgumentAccess::Capture
                } else {
                    ArgumentAccess::None
                }
            })
            .collect(),
        effects: CallEffects {
            reads_memory: true,
            writes_memory: true,
            allocates: runtime,
            may_throw: true,
            may_suspend: *ret_ty == TyKind::Task,
        },
        returns_fresh: false,
    }
}

fn lower_operand(operand: &MidOperand) -> LowOperand {
    LowOperand {
        ty: LowType::from_tykind(&operand.ty),
        kind: match operand.kind {
            MidOperandKind::Value(value) => LowOperandKind::Value(value),
            MidOperandKind::ConstInt(value) => LowOperandKind::ConstInt(value),
            MidOperandKind::ConstFloat(value) => LowOperandKind::ConstFloat(value),
            MidOperandKind::ConstBool(value) => LowOperandKind::ConstBool(value),
        },
    }
}

fn lower_operands(operands: &[MidOperand]) -> Vec<LowOperand> {
    operands.iter().map(lower_operand).collect()
}

fn lower_alias(alias: MidAliasClass) -> LowAliasClass {
    match alias {
        MidAliasClass::Unknown => LowAliasClass::Unknown,
        MidAliasClass::Stack(local) => LowAliasClass::Stack(local),
        MidAliasClass::ContainerData(value) => LowAliasClass::ContainerData(value),
        MidAliasClass::TaskFrame(value) => LowAliasClass::TaskFrame(value),
    }
}

fn lower_value_definition(definition: MidValueDefinition) -> LowValueDefinition {
    match definition {
        MidValueDefinition::Parameter { index } => LowValueDefinition::Parameter { index },
        MidValueDefinition::Undef => LowValueDefinition::Undef,
        MidValueDefinition::BlockParam { block } => LowValueDefinition::BlockParam { block },
        MidValueDefinition::Instruction { block, index } => {
            LowValueDefinition::Instruction { block, index }
        }
    }
}

fn lower_effect_definition(definition: MidEffectDefinition) -> LowEffectDefinition {
    match definition {
        MidEffectDefinition::Entry => LowEffectDefinition::Entry,
        MidEffectDefinition::BlockParam { block } => LowEffectDefinition::BlockParam { block },
        MidEffectDefinition::Instruction { block, index } => {
            LowEffectDefinition::Instruction { block, index }
        }
    }
}

fn effect_for_op(op: &LowOp) -> LowEffectKind {
    match op {
        LowOp::Copy(_) | LowOp::Binary { .. } | LowOp::Unary { .. } | LowOp::FunctionAddress(_) => {
            LowEffectKind::Pure
        }
        LowOp::Load { .. }
        | LowOp::SliceLoadUnchecked { .. }
        | LowOp::VectorGetChecked { .. }
        | LowOp::VectorLoadUnchecked { .. }
        | LowOp::ListGetChecked { .. }
        | LowOp::ListLoadUnchecked { .. }
        | LowOp::BufferLoadUnchecked { .. }
        | LowOp::Text(TextOp::Len { .. })
        | LowOp::Task(TaskOp::FrameLoad { .. }) => LowEffectKind::Read,
        LowOp::Store { .. }
        | LowOp::BufferPushUnchecked { .. }
        | LowOp::Text(
            TextOp::AppendBytes { .. }
            | TextOp::AppendInt { .. }
            | TextOp::AppendFloat { .. }
            | TextOp::AppendBool { .. }
            | TextOp::Clear { .. },
        )
        | LowOp::Task(TaskOp::FrameStore { .. })
        | LowOp::Print { .. } => LowEffectKind::Write,
        LowOp::Guard { .. } | LowOp::Assume { .. } | LowOp::SliceGuard { .. } => {
            LowEffectKind::Control
        }
        LowOp::BufferAlloc { .. }
        | LowOp::BufferMaterialize { .. }
        | LowOp::Text(TextOp::New { .. })
        | LowOp::StringFrom { .. }
        | LowOp::StringConcat { .. }
        | LowOp::StringLiteral(_)
        | LowOp::ImmortalStringLiteral(_) => LowEffectKind::Allocate,
        LowOp::Call { .. }
        | LowOp::Text(TextOp::Finish { .. })
        | LowOp::Task(TaskOp::ReadyValue { .. } | TaskOp::Poll { .. })
        | LowOp::Power { .. } => LowEffectKind::Unknown,
    }
}

fn low_copy_compatible(source: LowType, target: LowType) -> bool {
    source == target
        || (matches!(source, LowType::I64 | LowType::Unit | LowType::Pointer(_))
            && matches!(target, LowType::I64 | LowType::Unit | LowType::Pointer(_)))
}

fn low_abi_compatible(left: LowType, right: LowType) -> bool {
    left == right || (is_i64_abi_type(left) && is_i64_abi_type(right))
}

fn low_abi_result_compatible(declared: LowType, storage: LowType) -> bool {
    low_abi_compatible(declared, storage)
        // Semantic MIR represents a void call assignment with an unused i64
        // destination. There is no physical return value; the destination is
        // only a statement anchor and must not be consumed.
        || (declared == LowType::Void && storage == LowType::I64)
}

fn is_i64_abi_type(ty: LowType) -> bool {
    matches!(
        ty,
        LowType::I1 | LowType::I64 | LowType::Unit | LowType::Pointer(_)
    )
}

fn lower_terminator(terminator: &MidTerminator) -> LowTerminator {
    match terminator {
        MidTerminator::Return(value) => LowTerminator::Return(lower_operand(value)),
        MidTerminator::ReturnVoid => LowTerminator::ReturnVoid,
        MidTerminator::Goto(target) => LowTerminator::Goto(*target),
        MidTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => LowTerminator::Branch {
            cond: lower_operand(cond),
            then_block: *then_block,
            else_block: *else_block,
        },
    }
}

fn natural_alignment(ty: LowType) -> u32 {
    match ty {
        LowType::Scalar(LowScalarType::I1) => 1,
        LowType::Scalar(LowScalarType::I64 | LowScalarType::F64) | LowType::Pointer(_) => 8,
        LowType::Unit | LowType::Void => 1,
    }
}

fn low_predecessors_from_mid(blocks: &[MidBlock]) -> Vec<BTreeSet<BlockId>> {
    let mut predecessors = vec![BTreeSet::new(); blocks.len()];
    for block in blocks {
        for successor in mid_successors(&block.terminator) {
            if let Some(target) = predecessors.get_mut(successor as usize) {
                target.insert(block.id);
            }
        }
    }
    predecessors
}

fn mid_successors(terminator: &MidTerminator) -> Vec<BlockId> {
    match terminator {
        MidTerminator::Goto(target) => vec![*target],
        MidTerminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        MidTerminator::Return(_) | MidTerminator::ReturnVoid => Vec::new(),
    }
}

fn low_successors(terminator: &LowTerminator) -> Vec<BlockId> {
    match terminator {
        LowTerminator::Goto(target) => vec![*target],
        LowTerminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        LowTerminator::Return(_) | LowTerminator::ReturnVoid => Vec::new(),
    }
}

fn compute_dominators(predecessors: &[BTreeSet<BlockId>]) -> Vec<BTreeSet<BlockId>> {
    let all = (0..predecessors.len() as BlockId).collect::<BTreeSet<_>>();
    let mut dominators = vec![all.clone(); predecessors.len()];
    if dominators.is_empty() {
        return dominators;
    }
    dominators[0] = BTreeSet::from([0]);
    let mut changed = true;
    while changed {
        changed = false;
        for block in 1..predecessors.len() {
            let mut next = all.clone();
            for predecessor in &predecessors[block] {
                next = next
                    .intersection(&dominators[*predecessor as usize])
                    .copied()
                    .collect();
            }
            next.insert(block as BlockId);
            if next != dominators[block] {
                dominators[block] = next;
                changed = true;
            }
        }
    }
    dominators
}

struct LowVerifier<'a> {
    function: &'a LowFunction,
    predecessors: Vec<BTreeSet<BlockId>>,
    dominators: Vec<BTreeSet<BlockId>>,
}

impl<'a> LowVerifier<'a> {
    fn new(function: &'a LowFunction) -> Result<Self, String> {
        if function.blocks.is_empty() {
            return Err(Self::error(function, "function has no entry block"));
        }
        let mut predecessors = vec![BTreeSet::new(); function.blocks.len()];
        for (index, block) in function.blocks.iter().enumerate() {
            if block.id as usize != index {
                return Err(Self::error(
                    function,
                    format!("block b{} lives at index {index}", block.id),
                ));
            }
            for successor in low_successors(&block.terminator) {
                if successor as usize >= function.blocks.len() {
                    return Err(Self::error(function, format!("missing block b{successor}")));
                }
                predecessors[successor as usize].insert(block.id);
            }
        }
        let dominators = compute_dominators(&predecessors);
        Ok(Self {
            function,
            predecessors,
            dominators,
        })
    }

    fn verify(&self) -> Result<(), String> {
        self.verify_signature()?;
        self.verify_tables()?;
        self.verify_proofs()?;
        for block in &self.function.blocks {
            self.verify_block(block)?;
        }
        self.verify_effect_edges()?;
        Ok(())
    }

    fn verify_signature(&self) -> Result<(), String> {
        let expected_params = self
            .function
            .source_sig
            .params
            .iter()
            .map(LowType::from_tykind)
            .collect::<Vec<_>>();
        if self.function.signature.params != expected_params
            || self.function.signature.return_ty
                != LowType::from_tykind(&self.function.source_sig.return_ty)
        {
            return self.fail("lowered signature does not match source signature");
        }
        Ok(())
    }

    fn verify_tables(&self) -> Result<(), String> {
        let mut value_definitions = BTreeMap::new();
        for block in &self.function.blocks {
            for param in &block.params {
                if value_definitions
                    .insert(
                        param.value,
                        LowValueDefinition::BlockParam { block: block.id },
                    )
                    .is_some()
                {
                    return self.fail(format!("value v{} has multiple definitions", param.value));
                }
            }
            for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                if value_definitions
                    .insert(
                        instruction.result,
                        LowValueDefinition::Instruction {
                            block: block.id,
                            index: instruction_index,
                        },
                    )
                    .is_some()
                {
                    return self.fail(format!(
                        "value v{} has multiple definitions",
                        instruction.result
                    ));
                }
            }
        }
        let mut parameters = BTreeSet::new();
        for (index, value) in self.function.values.iter().enumerate() {
            if value.id as usize != index {
                return self.fail(format!("value v{} lives at index {index}", value.id));
            }
            match value.definition {
                LowValueDefinition::Parameter { index } => {
                    if index >= self.function.signature.params.len()
                        || value.ty != self.function.signature.params[index]
                        || !parameters.insert(index)
                    {
                        return self.fail(format!(
                            "parameter v{} has an invalid index or type",
                            value.id
                        ));
                    }
                }
                LowValueDefinition::Undef => {}
                definition => {
                    if value_definitions.remove(&value.id) != Some(definition) {
                        return self.fail(format!(
                            "value v{} has an inconsistent definition",
                            value.id
                        ));
                    }
                }
            }
        }
        if parameters.len() != self.function.signature.params.len() {
            return self.fail("not every signature parameter has an SSA value");
        }
        if let Some(value) = value_definitions.keys().next() {
            return self.fail(format!("definition references missing value v{value}"));
        }
        let mut effect_definitions = BTreeMap::new();
        for block in &self.function.blocks {
            if let Some(param) = &block.effect_param {
                if effect_definitions
                    .insert(
                        param.token,
                        LowEffectDefinition::BlockParam { block: block.id },
                    )
                    .is_some()
                {
                    return self.fail(format!("effect e{} has multiple definitions", param.token));
                }
            }
            for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                if let Some(flow) = instruction.effect_flow {
                    if effect_definitions
                        .insert(
                            flow.output,
                            LowEffectDefinition::Instruction {
                                block: block.id,
                                index: instruction_index,
                            },
                        )
                        .is_some()
                    {
                        return self
                            .fail(format!("effect e{} has multiple definitions", flow.output));
                    }
                }
            }
        }
        for (index, effect) in self.function.effects.iter().enumerate() {
            if effect.id as usize != index {
                return self.fail(format!("effect e{} lives at index {index}", effect.id));
            }
            if effect.definition != LowEffectDefinition::Entry
                && effect_definitions.remove(&effect.id) != Some(effect.definition)
            {
                return self.fail(format!(
                    "effect e{} has an inconsistent definition",
                    effect.id
                ));
            }
        }
        if let Some(effect) = effect_definitions.keys().next() {
            return self.fail(format!("definition references missing effect e{effect}"));
        }
        if self
            .function
            .effects
            .get(self.function.entry_effect as usize)
            .map(|effect| effect.definition)
            != Some(LowEffectDefinition::Entry)
        {
            return self.fail("entry effect is missing or malformed");
        }
        Ok(())
    }

    fn verify_proofs(&self) -> Result<(), String> {
        for (index, proof) in self.function.proofs.iter().enumerate() {
            if proof.id as usize != index {
                return self.fail(format!("proof p{} lives at index {index}", proof.id));
            }
            if let LowProofKind::BranchBounds {
                condition,
                index,
                upper_bound,
                guarded_block,
            } = &proof.kind
            {
                let block = self
                    .function
                    .blocks
                    .get(proof.definition.block as usize)
                    .ok_or_else(|| {
                        Self::error(
                            self.function,
                            format!("proof p{} has no defining block", proof.id),
                        )
                    })?;
                let condition_matches_bounds = match condition.kind {
                    LowOperandKind::Value(value_id) => self
                        .function
                        .values
                        .get(value_id as usize)
                        .and_then(|value| match value.definition {
                            LowValueDefinition::Instruction { block, index } => self
                                .function
                                .blocks
                                .get(block as usize)
                                .and_then(|block| block.instructions.get(index)),
                            _ => None,
                        })
                        .is_some_and(|instruction| {
                            matches!(
                                &instruction.op,
                                LowOp::Binary {
                                    op: BinaryOp::Lt,
                                    left,
                                    right,
                                } if left == index && right == upper_bound
                            )
                        }),
                    _ => false,
                };
                if proof.definition.instruction != block.instructions.len()
                    || !matches!(
                        &block.terminator,
                        LowTerminator::Branch { cond, then_block, .. }
                            if cond == condition && then_block == guarded_block
                    )
                    || condition.ty != LowType::I1
                    || index.ty != LowType::I64
                    || upper_bound.ty != LowType::I64
                    || !condition_matches_bounds
                {
                    return self.fail(format!(
                        "branch-bounds proof p{} does not match its true CFG edge",
                        proof.id
                    ));
                }
                self.verify_operand(condition, UseSite::Terminator(block.id))?;
                self.verify_operand(index, UseSite::Terminator(block.id))?;
                self.verify_operand(upper_bound, UseSite::Terminator(block.id))?;
                continue;
            }
            let instruction = self
                .function
                .blocks
                .get(proof.definition.block as usize)
                .and_then(|block| block.instructions.get(proof.definition.instruction))
                .ok_or_else(|| {
                    Self::error(
                        self.function,
                        format!("proof p{} has no defining instruction", proof.id),
                    )
                })?;
            if !matches!(instruction.op, LowOp::Guard { proof: id, .. } if id == proof.id)
                && !matches!(instruction.op, LowOp::SliceGuard { proof: id, .. } if id == proof.id)
            {
                return self.fail(format!("proof p{} is not defined by a guard", proof.id));
            }
        }
        Ok(())
    }

    fn verify_block(&self, block: &LowBlock) -> Result<(), String> {
        if block.id == 0 && (!block.params.is_empty() || block.effect_param.is_some()) {
            return self.fail("entry block must not have block parameters");
        }
        if block.id != 0 && block.effect_param.is_none() {
            return self.fail(format!(
                "non-entry block b{} has no effect parameter",
                block.id
            ));
        }
        for param in &block.params {
            let value = self.value(param.value)?;
            if value.ty != param.ty
                || value.definition != (LowValueDefinition::BlockParam { block: block.id })
            {
                return self.fail(format!(
                    "block parameter v{} has inconsistent type or definition",
                    param.value
                ));
            }
            self.verify_incoming(block.id, param.incoming.iter().map(|(pred, _)| *pred))?;
            for (pred, operand) in &param.incoming {
                self.verify_operand(operand, UseSite::Terminator(*pred))?;
                if !low_copy_compatible(operand.ty, param.ty) {
                    return self.fail(format!(
                        "block parameter v{} has an incoming type mismatch",
                        param.value
                    ));
                }
            }
        }
        let mut current_effect = block
            .effect_param
            .as_ref()
            .map(|param| param.token)
            .unwrap_or(self.function.entry_effect);
        if let Some(param) = &block.effect_param {
            self.verify_incoming(block.id, param.incoming.iter().map(|(pred, _)| *pred))?;
        }
        for (index, instruction) in block.instructions.iter().enumerate() {
            let value = self.value(instruction.result)?;
            if value.ty != instruction.ty
                || value.definition
                    != (LowValueDefinition::Instruction {
                        block: block.id,
                        index,
                    })
            {
                return self.fail(format!(
                    "instruction b{}:{index} has inconsistent result",
                    block.id
                ));
            }
            match (instruction.effect.requires_token(), instruction.effect_flow) {
                (false, None) => {}
                (true, Some(flow)) if flow.input == current_effect => current_effect = flow.output,
                (true, Some(flow)) => {
                    return self.fail(format!(
                        "effect chain break at b{}:{index}: expected e{current_effect}, got e{}",
                        block.id, flow.input
                    ))
                }
                (true, None) => {
                    return self.fail(format!(
                        "effectful instruction b{}:{index} has no effect token",
                        block.id
                    ))
                }
                (false, Some(_)) => {
                    return self.fail(format!(
                        "pure instruction b{}:{index} carries an effect token",
                        block.id
                    ))
                }
            }
            self.effect(current_effect)?;
            self.verify_op(block.id, index, instruction)?;
        }
        self.verify_terminator(block)
    }

    fn verify_op(
        &self,
        block: BlockId,
        index: usize,
        instruction: &LowInstruction,
    ) -> Result<(), String> {
        let site = UseSite::Instruction(block, index);
        let expected_effect = effect_for_op(&instruction.op);
        if instruction.effect != expected_effect {
            return self.fail(format!(
                "instruction b{block}:{index} has effect {:?}, expected {expected_effect:?}",
                instruction.effect
            ));
        }
        let mut operands = Vec::new();
        match &instruction.op {
            LowOp::Copy(value) => {
                operands.push(value);
                if !low_copy_compatible(value.ty, instruction.ty) {
                    return self.fail("copy result type mismatch");
                }
            }
            LowOp::Binary { left, right, .. } => {
                operands.extend([left, right]);
            }
            LowOp::Unary { operand, .. } => operands.push(operand),
            LowOp::Load {
                address,
                loaded_ty,
                alias,
                alignment,
            } => {
                operands.push(address);
                self.verify_alias(*alias, site)?;
                if !address.ty.is_address() || *loaded_ty != instruction.ty || *alignment == 0 {
                    return self.fail("invalid typed load");
                }
            }
            LowOp::Store {
                address,
                value,
                stored_ty,
                alias,
                alignment,
            } => {
                operands.extend([address, value]);
                self.verify_alias(*alias, site)?;
                if !address.ty.is_address() || value.ty != *stored_ty || *alignment == 0 {
                    return self.fail("invalid typed store");
                }
            }
            LowOp::Guard { condition, proof } => {
                operands.push(condition);
                self.verify_guard(*proof, block, index)?;
                if condition.ty != LowType::I1 {
                    return self.fail("guard condition is not i1");
                }
            }
            LowOp::Assume { condition } => {
                operands.push(condition);
                if condition.ty != LowType::I1 {
                    return self.fail("assume condition is not i1");
                }
            }
            LowOp::SliceGuard {
                base,
                start,
                end,
                proof,
                ..
            } => {
                operands.extend([base, start, end]);
                self.verify_guard(*proof, block, index)?;
            }
            LowOp::SliceLoadUnchecked {
                slice,
                index,
                proof,
                alias,
                ..
            } => {
                operands.extend([slice, index]);
                self.verify_unchecked_proof(*proof, site)?;
                self.verify_alias(*alias, site)?;
            }
            LowOp::VectorGetChecked { vector, index, .. } => operands.extend([vector, index]),
            LowOp::VectorLoadUnchecked {
                vector,
                index,
                proof,
                alias,
                ..
            } => {
                operands.extend([vector, index]);
                self.verify_unchecked_proof(*proof, site)?;
                if let LowProofKind::BranchBounds {
                    index: proved_index,
                    ..
                } = &self.proof(*proof)?.kind
                {
                    if proved_index != index {
                        return self.fail("unchecked vector index does not match bounds proof");
                    }
                }
                self.verify_alias(*alias, site)?;
            }
            LowOp::ListGetChecked { list, index, .. } => operands.extend([list, index]),
            LowOp::ListLoadUnchecked {
                list,
                index,
                proof,
                alias,
                ..
            } => {
                operands.extend([list, index]);
                self.verify_unchecked_proof(*proof, site)?;
                self.verify_alias(*alias, site)?;
            }
            LowOp::BufferAlloc { capacity, .. } => operands.push(capacity),
            LowOp::BufferPushUnchecked {
                buffer,
                value,
                proof,
            } => {
                operands.extend([buffer, value]);
                self.verify_unchecked_proof(*proof, site)?;
            }
            LowOp::BufferLoadUnchecked {
                buffer,
                index,
                proof,
                ..
            } => {
                operands.extend([buffer, index]);
                self.verify_unchecked_proof(*proof, site)?;
            }
            LowOp::BufferMaterialize { buffer, .. } => operands.push(buffer),
            LowOp::Text(text) => match text {
                TextOp::New { capacity } => operands.push(capacity),
                TextOp::AppendBytes { sink, .. }
                | TextOp::Len { sink }
                | TextOp::Clear { sink }
                | TextOp::Finish { sink } => operands.push(sink),
                TextOp::AppendInt { sink, value }
                | TextOp::AppendFloat { sink, value }
                | TextOp::AppendBool { sink, value } => operands.extend([sink, value]),
            },
            LowOp::Task(task) => match task {
                TaskOp::ReadyValue { value } => operands.push(value),
                TaskOp::Poll { task } => operands.push(task),
                TaskOp::FrameLoad {
                    frame, slot, alias, ..
                } => {
                    operands.extend([frame, slot]);
                    self.verify_alias(*alias, site)?;
                }
                TaskOp::FrameStore {
                    frame,
                    slot,
                    value,
                    alias,
                } => {
                    operands.extend([frame, slot, value]);
                    self.verify_alias(*alias, site)?;
                }
            },
            LowOp::Call { callee, args, abi } => {
                operands.extend(args);
                if let LowCallee::Closure(value) = callee {
                    operands.push(value);
                }
                if abi.params.len() != args.len()
                    || abi.argument_access.len() != args.len()
                    || !low_abi_result_compatible(abi.return_ty, instruction.ty)
                {
                    return self.fail(format!(
                        "call ABI {:?} {:?} -> {:?} does not match operands {:?} or result {:?}",
                        abi.convention,
                        abi.params,
                        abi.return_ty,
                        args.iter().map(|operand| operand.ty).collect::<Vec<_>>(),
                        instruction.ty
                    ));
                }
                for (operand, expected) in args.iter().zip(&abi.params) {
                    if !low_abi_compatible(operand.ty, *expected) {
                        return self.fail("call argument type does not match ABI");
                    }
                }
            }
            LowOp::FunctionAddress(_)
            | LowOp::StringLiteral(_)
            | LowOp::ImmortalStringLiteral(_) => {}
            LowOp::Print { value } | LowOp::StringFrom { value } => operands.push(value),
            LowOp::StringConcat { left, right } | LowOp::Power { left, right } => {
                operands.extend([left, right])
            }
        }
        for operand in operands {
            self.verify_operand(operand, site)?;
        }
        Ok(())
    }

    fn verify_effect_edges(&self) -> Result<(), String> {
        let outgoing = self
            .function
            .blocks
            .iter()
            .map(|block| {
                block
                    .instructions
                    .iter()
                    .filter_map(|instruction| instruction.effect_flow.map(|flow| flow.output))
                    .next_back()
                    .or_else(|| block.effect_param.as_ref().map(|param| param.token))
                    .unwrap_or(self.function.entry_effect)
            })
            .collect::<Vec<_>>();
        for block in self.function.blocks.iter().skip(1) {
            let param = block
                .effect_param
                .as_ref()
                .expect("checked in verify_block");
            for (predecessor, token) in &param.incoming {
                self.effect(*token)?;
                if outgoing[*predecessor as usize] != *token {
                    return self.fail(format!(
                        "effect parameter e{} in b{} receives e{} from b{}, expected e{}",
                        param.token, block.id, token, predecessor, outgoing[*predecessor as usize]
                    ));
                }
            }
        }
        Ok(())
    }

    fn verify_alias(&self, alias: LowAliasClass, site: UseSite) -> Result<(), String> {
        let (value, expected) = match alias {
            LowAliasClass::Unknown => return Ok(()),
            LowAliasClass::Stack(local) => {
                if local as usize >= self.function.source_local_types.len() {
                    return self.fail(format!("stack alias references missing local %{local}"));
                }
                return Ok(());
            }
            LowAliasClass::ContainerData(value) => (
                value,
                &[
                    LowPointerKind::List,
                    LowPointerKind::Tuple,
                    LowPointerKind::Dict,
                    LowPointerKind::Vector,
                    LowPointerKind::Tensor,
                    LowPointerKind::Slice,
                    LowPointerKind::Buffer,
                ][..],
            ),
            LowAliasClass::TaskFrame(value) => (
                value,
                &[LowPointerKind::Task, LowPointerKind::TaskFrame][..],
            ),
        };
        let referenced = self.value(value)?;
        match referenced.ty {
            LowType::Pointer(kind) if expected.contains(&kind) => {}
            LowType::I64 if matches!(alias, LowAliasClass::ContainerData(_)) => {}
            LowType::Pointer(_) => {
                return self.fail(format!(
                    "alias v{value} has incompatible type or does not dominate {}",
                    site.display()
                ));
            }
            _ => return self.fail(format!("alias v{value} is not a pointer")),
        }
        if !self.value_dominates(referenced, site) {
            return self.fail(format!(
                "alias v{value} has incompatible type or does not dominate {}",
                site.display()
            ));
        }
        Ok(())
    }

    fn verify_guard(
        &self,
        proof: LowProofId,
        block: BlockId,
        instruction: usize,
    ) -> Result<(), String> {
        let proof = self.proof(proof)?;
        if proof.definition != (LowProofDefinition { block, instruction }) {
            return self.fail(format!(
                "guard does not define proof p{} at its own site",
                proof.id
            ));
        }
        Ok(())
    }

    fn verify_unchecked_proof(&self, proof: LowProofId, site: UseSite) -> Result<(), String> {
        let proof = self.proof(proof)?;
        if let LowProofKind::BranchBounds { guarded_block, .. } = &proof.kind {
            if !self.dominators[site.block() as usize].contains(guarded_block) {
                return self.fail(format!(
                    "branch-bounds proof p{} true edge does not dominate unchecked operation at {}",
                    proof.id,
                    site.display()
                ));
            }
            return Ok(());
        }
        let definition = proof.definition;
        let dominates = if definition.block == site.block() {
            matches!(site, UseSite::Instruction(_, use_index) if definition.instruction < use_index)
        } else {
            self.dominators[site.block() as usize].contains(&definition.block)
        };
        if !dominates {
            return self.fail(format!(
                "proof p{} does not dominate unchecked operation at {}",
                proof.id,
                site.display()
            ));
        }
        Ok(())
    }

    fn verify_operand(&self, operand: &LowOperand, site: UseSite) -> Result<(), String> {
        if let LowOperandKind::Value(id) = operand.kind {
            let value = self.value(id)?;
            if value.ty != operand.ty || !self.value_dominates(value, site) {
                return self.fail(format!(
                    "value v{id} has wrong type or does not dominate {}",
                    site.display()
                ));
            }
        }
        Ok(())
    }

    fn value_dominates(&self, value: &LowValue, site: UseSite) -> bool {
        match value.definition {
            LowValueDefinition::Parameter { .. } | LowValueDefinition::Undef => true,
            LowValueDefinition::BlockParam { block } => {
                self.dominators[site.block() as usize].contains(&block)
            }
            LowValueDefinition::Instruction { block, index } if block == site.block() => match site
            {
                UseSite::Instruction(_, use_index) => index < use_index,
                UseSite::Terminator(_) => true,
            },
            LowValueDefinition::Instruction { block, .. } => {
                self.dominators[site.block() as usize].contains(&block)
            }
        }
    }

    fn verify_terminator(&self, block: &LowBlock) -> Result<(), String> {
        let site = UseSite::Terminator(block.id);
        match &block.terminator {
            LowTerminator::Return(value) => {
                self.verify_operand(value, site)?;
                if !low_copy_compatible(value.ty, self.function.signature.return_ty) {
                    return self.fail("return type mismatch");
                }
            }
            LowTerminator::ReturnVoid
                if self.function.signature.return_ty != LowType::Void
                    && self.function.signature.return_ty != LowType::Unit =>
            {
                return self.fail("void return from non-void function")
            }
            LowTerminator::ReturnVoid | LowTerminator::Goto(_) => {}
            LowTerminator::Branch { cond, .. } => {
                self.verify_operand(cond, site)?;
                if cond.ty != LowType::I1 {
                    return self.fail("branch condition is not i1");
                }
            }
        }
        Ok(())
    }

    fn verify_incoming(
        &self,
        block: BlockId,
        incoming: impl Iterator<Item = BlockId>,
    ) -> Result<(), String> {
        let incoming = incoming.collect::<BTreeSet<_>>();
        if incoming != self.predecessors[block as usize] {
            return self.fail(format!(
                "block b{block} incoming predecessors are incomplete"
            ));
        }
        Ok(())
    }

    fn value(&self, id: LowValueId) -> Result<&LowValue, String> {
        self.function
            .values
            .get(id as usize)
            .ok_or_else(|| Self::error(self.function, format!("missing value v{id}")))
    }

    fn proof(&self, id: LowProofId) -> Result<&LowProof, String> {
        self.function
            .proofs
            .get(id as usize)
            .ok_or_else(|| Self::error(self.function, format!("missing proof p{id}")))
    }

    fn effect(&self, id: MidEffectId) -> Result<&LowEffectValue, String> {
        self.function
            .effects
            .get(id as usize)
            .ok_or_else(|| Self::error(self.function, format!("missing effect e{id}")))
    }

    fn fail<T>(&self, message: impl Into<String>) -> Result<T, String> {
        Err(Self::error(self.function, message))
    }

    fn error(function: &LowFunction, message: impl Into<String>) -> String {
        format!("LowMIR verify '{}': {}", function.name, message.into())
    }
}

#[derive(Debug, Clone, Copy)]
enum UseSite {
    Instruction(BlockId, usize),
    Terminator(BlockId),
}

impl UseSite {
    fn block(self) -> BlockId {
        match self {
            Self::Instruction(block, _) | Self::Terminator(block) => block,
        }
    }

    fn display(self) -> String {
        match self {
            Self::Instruction(block, index) => format!("b{block}:{index}"),
            Self::Terminator(block) => format!("b{block} terminator"),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::mir::mid::{MidEffectKind, MidFunction};
    use crate::mir::{
        MirBlock, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt, MirTerminator,
    };

    fn local(id: LocalId, name: &str, ty: TyKind) -> MirLocal {
        MirLocal {
            id,
            name: name.into(),
            ty,
        }
    }

    fn function(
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

    fn block(id: BlockId, stmts: Vec<MirStmt>, terminator: MirTerminator) -> MirBlock {
        MirBlock {
            id,
            stmts,
            terminator: Some(terminator),
        }
    }

    #[test]
    fn lowers_pure_scalar_function() {
        let mir = function(
            "add",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![local(0, "x", TyKind::Int64), local(1, "y", TyKind::Int64)],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::BinaryOp(
                        BinaryOp::Add,
                        MirOperand::Local(0),
                        MirOperand::ConstInt(1),
                        TyKind::Int64,
                    ),
                )],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        let mid = MidFunction::from_mir(&mir).expect("MidMIR");
        let low = LowFunction::from_mid(&mid).expect("LowMIR");
        assert_eq!(low.signature.params, vec![LowType::I64]);
        assert!(matches!(
            low.blocks[0].instructions[0].op,
            LowOp::Binary { .. }
        ));
        low.verify().expect("valid LowMIR");
    }

    #[test]
    fn preserves_cfg_block_parameters() {
        let mir = function(
            "select",
            vec![TyKind::Bool],
            TyKind::Int64,
            vec![
                local(0, "c", TyKind::Bool),
                local(1, "x", TyKind::Int64),
                local(2, "y", TyKind::Int64),
                local(3, "sum", TyKind::Int64),
            ],
            vec![
                block(
                    0,
                    vec![],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(0),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                block(
                    1,
                    vec![
                        MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(1))),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(10))),
                    ],
                    MirTerminator::Goto(3),
                ),
                block(
                    2,
                    vec![
                        MirStmt::Assign(1, MirRValue::Use(MirOperand::ConstInt(2))),
                        MirStmt::Assign(2, MirRValue::Use(MirOperand::ConstInt(20))),
                    ],
                    MirTerminator::Goto(3),
                ),
                block(
                    3,
                    vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Add,
                            MirOperand::Local(1),
                            MirOperand::Local(2),
                            TyKind::Int64,
                        ),
                    )],
                    MirTerminator::Return(MirOperand::Local(3)),
                ),
            ],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        assert_eq!(low.blocks[3].params.len(), 2);
        assert_eq!(low.blocks[3].params[0].incoming.len(), 2);
        low.verify().unwrap();

        let prepared = prepare_module_for_codegen(&MirModule {
            functions: vec![mir],
            externs: vec![],
            type_layouts: Default::default(),
        });
        assert_eq!(prepared.lowered_functions, 1);
        assert_eq!(prepared.fallback_functions, 0);
        // The two incoming phi edges are split into explicit copy blocks.
        assert_eq!(prepared.module.functions[0].blocks.len(), 6);
        for edge in &prepared.module.functions[0].blocks[4..] {
            assert_eq!(edge.stmts.len(), 4, "two staged reads then two writes");
            let MirStmt::Assign(first_temp, _) = edge.stmts[0];
            let MirStmt::Assign(second_temp, _) = edge.stmts[1];
            let MirStmt::Assign(_, MirRValue::Use(MirOperand::Local(first_source))) = edge.stmts[2]
            else {
                panic!("first parallel write")
            };
            let MirStmt::Assign(_, MirRValue::Use(MirOperand::Local(second_source))) =
                edge.stmts[3]
            else {
                panic!("second parallel write")
            };
            assert_eq!(first_temp, first_source);
            assert_eq!(second_temp, second_source);
        }
        crate::mir::opt::verify_function(&prepared.module.functions[0]).unwrap();
    }

    #[test]
    fn lowers_checked_vector_to_typed_operation() {
        let mir = function(
            "get",
            vec![TyKind::Vector, TyKind::Int64],
            TyKind::Float64,
            vec![
                local(0, "v", TyKind::Vector),
                local(1, "i", TyKind::Int64),
                local(2, "x", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_get".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        assert!(matches!(
            low.blocks[0].instructions[0].op,
            LowOp::VectorGetChecked {
                element_ty: LowType::F64,
                ..
            }
        ));

        let prepared = prepare_module_for_codegen(&MirModule {
            functions: vec![mir],
            externs: vec![],
            type_layouts: Default::default(),
        });
        assert_eq!(prepared.lowered_functions, 0);
        assert_eq!(prepared.fallback_functions, 1);
        assert!(prepared.diagnostics[0].contains("unsupported pointer type"));
    }

    #[test]
    fn scalar_direct_and_runtime_calls_share_the_backend_adapter() {
        let mir = function(
            "call_scalar",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "x", TyKind::Int64),
                local(1, "a", TyKind::Int64),
                local(2, "b", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        1,
                        MirRValue::Call {
                            func: "twice".into(),
                            args: vec![MirOperand::Local(0)],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        2,
                        MirRValue::RuntimeCall {
                            func: "scalar_runtime".into(),
                            args: vec![MirOperand::Local(1)],
                            arg_types: vec![TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let prepared = prepare_module_for_codegen(&MirModule {
            functions: vec![mir],
            externs: vec![],
            type_layouts: Default::default(),
        });
        assert_eq!(prepared.lowered_functions, 1, "{:?}", prepared.diagnostics);
        let stmts = &prepared.module.functions[0].blocks[0].stmts;
        assert!(matches!(
            stmts[0],
            MirStmt::Assign(_, MirRValue::Call { .. })
        ));
        assert!(matches!(
            stmts[1],
            MirStmt::Assign(_, MirRValue::RuntimeCall { .. })
        ));
    }

    #[test]
    fn scalar_comparisons_keep_boolean_result_and_operand_codegen_types() {
        for (name, operand_ty, left, right) in [
            (
                "int_cmp",
                TyKind::Int64,
                MirOperand::ConstInt(2),
                MirOperand::ConstInt(3),
            ),
            (
                "float_cmp",
                TyKind::Float64,
                MirOperand::ConstFloat(2.0),
                MirOperand::ConstFloat(3.0),
            ),
        ] {
            let mir = function(
                name,
                vec![],
                TyKind::Bool,
                vec![local(0, "condition", TyKind::Bool)],
                vec![block(
                    0,
                    vec![MirStmt::Assign(
                        0,
                        MirRValue::BinaryOp(BinaryOp::Lt, left, right, TyKind::Bool),
                    )],
                    MirTerminator::Return(MirOperand::Local(0)),
                )],
            );
            let prepared = prepare_module_for_codegen(&MirModule {
                functions: vec![mir],
                externs: vec![],
                type_layouts: Default::default(),
            });
            assert_eq!(prepared.lowered_functions, 1, "{:?}", prepared.diagnostics);
            let MirStmt::Assign(_, MirRValue::BinaryOp(BinaryOp::Lt, left, _, result_ty)) =
                &prepared.module.functions[0].blocks[0].stmts[0]
            else {
                panic!("comparison")
            };
            assert_eq!(*result_ty, TyKind::Bool);
            let actual_operand_ty = match left {
                MirOperand::ConstInt(_) => TyKind::Int64,
                MirOperand::ConstFloat(_) => TyKind::Float64,
                _ => panic!("constant comparison"),
            };
            assert_eq!(actual_operand_ty, operand_ty);
        }
    }

    #[test]
    fn lowers_typed_memory_load_with_alias_and_alignment() {
        let mir = function(
            "load",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![local(0, "p", TyKind::Int64), local(1, "x", TyKind::Int64)],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "placeholder".into(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        let instruction = &mut mid.blocks[0].instructions[0];
        instruction.rvalue = MidRValue::Memory(MidMemoryOp::Load {
            address: MidOperand {
                ty: TyKind::Int64,
                kind: MidOperandKind::Value(0),
            },
            loaded_ty: TyKind::Int64,
            alias: MidAliasClass::Stack(0),
        });
        instruction.effect = MidEffectKind::Read;
        mid.verify().unwrap();
        let low = LowFunction::from_mid(&mid).unwrap();
        assert!(matches!(
            low.blocks[0].instructions[0].op,
            LowOp::Load {
                loaded_ty: LowType::I64,
                alias: LowAliasClass::Stack(0),
                alignment: 8,
                ..
            }
        ));
    }

    #[test]
    fn unchecked_vector_load_keeps_a_dominating_guard_proof() {
        let mir = function(
            "unchecked",
            vec![TyKind::Vector, TyKind::Int64, TyKind::Bool],
            TyKind::Float64,
            vec![
                local(0, "v", TyKind::Vector),
                local(1, "i", TyKind::Int64),
                local(2, "in_bounds", TyKind::Bool),
                local(3, "guard", TyKind::Int64),
                local(4, "x", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![
                    MirStmt::Assign(
                        3,
                        MirRValue::RuntimeCall {
                            func: "placeholder_guard".into(),
                            args: vec![MirOperand::Local(2)],
                            arg_types: vec![TyKind::Bool],
                            ret_ty: TyKind::Int64,
                        },
                    ),
                    MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "placeholder_load".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            arg_types: vec![TyKind::Vector, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ),
                ],
                MirTerminator::Return(MirOperand::Local(4)),
            )],
        );
        let mut mid = MidFunction::from_mir(&mir).unwrap();
        let condition = mid.blocks[0].instructions[0].rvalue.clone();
        let MidRValue::RuntimeCall { args, .. } = condition else {
            panic!("guard placeholder")
        };
        mid.blocks[0].instructions[0].rvalue =
            MidRValue::Memory(MidMemoryOp::Guard(args[0].clone()));
        mid.blocks[0].instructions[0].effect = MidEffectKind::Control;
        let MidRValue::RuntimeCall { func, .. } = &mut mid.blocks[0].instructions[1].rvalue else {
            panic!("load placeholder")
        };
        *func = "talqor_intrinsic_vector_load_unchecked".into();
        mid.verify().unwrap();

        let low = LowFunction::from_mid(&mid).unwrap();
        assert_eq!(low.proofs.len(), 1);
        assert!(matches!(
            low.blocks[0].instructions[1].op,
            LowOp::VectorLoadUnchecked {
                proof: 0,
                alias: LowAliasClass::ContainerData(0),
                ..
            }
        ));
        low.verify().unwrap();
    }

    #[test]
    fn unchecked_vector_load_accepts_matching_true_branch_bounds_proof() {
        let mir = function(
            "branch_unchecked",
            vec![TyKind::Vector, TyKind::Int64, TyKind::Int64],
            TyKind::Float64,
            vec![
                local(0, "v", TyKind::Vector),
                local(1, "i", TyKind::Int64),
                local(2, "len", TyKind::Int64),
                local(3, "in_bounds", TyKind::Bool),
                local(4, "x", TyKind::Float64),
            ],
            vec![
                block(
                    0,
                    vec![MirStmt::Assign(
                        3,
                        MirRValue::BinaryOp(
                            BinaryOp::Lt,
                            MirOperand::Local(1),
                            MirOperand::Local(2),
                            TyKind::Bool,
                        ),
                    )],
                    MirTerminator::Branch {
                        cond: MirOperand::Local(3),
                        then_block: 1,
                        else_block: 2,
                    },
                ),
                block(
                    1,
                    vec![MirStmt::Assign(
                        4,
                        MirRValue::RuntimeCall {
                            func: "talqor_intrinsic_vector_load_unchecked".into(),
                            args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                            arg_types: vec![TyKind::Vector, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    )],
                    MirTerminator::Return(MirOperand::Local(4)),
                ),
                block(
                    2,
                    vec![],
                    MirTerminator::Return(MirOperand::ConstFloat(0.0)),
                ),
            ],
        );

        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        assert!(matches!(
            low.proofs[0].kind,
            LowProofKind::BranchBounds {
                guarded_block: 1,
                ..
            }
        ));
        assert!(matches!(
            low.blocks[1].instructions[0].op,
            LowOp::VectorLoadUnchecked { proof: 0, .. }
        ));
        low.verify().unwrap();
    }

    #[test]
    fn verifier_rejects_call_abi_mismatch() {
        let mir = function(
            "call",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![local(0, "x", TyKind::Int64), local(1, "y", TyKind::Int64)],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "f".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Int64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(1)),
            )],
        );
        let mut low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        let LowOp::Call { abi, .. } = &mut low.blocks[0].instructions[0].op else {
            panic!("call")
        };
        abi.params[0] = LowType::F64;
        let error = low.verify().expect_err("bad ABI must fail");
        assert!(error.contains("call argument type"), "{error}");
    }

    #[test]
    fn accepts_i64_runtime_abi_for_boolean_and_pointer_handles() {
        let mir = function(
            "runtime_handles",
            vec![TyKind::Bool, TyKind::String],
            TyKind::Int64,
            vec![
                local(0, "flag", TyKind::Bool),
                local(1, "text", TyKind::String),
                local(2, "result", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "opaque_handle_call".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        let LowOp::Call { abi, args, .. } = &low.blocks[0].instructions[0].op else {
            panic!("runtime call")
        };
        assert_eq!(abi.params, vec![LowType::I64, LowType::I64]);
        assert_eq!(args[0].ty, LowType::I1);
        assert_eq!(args[1].ty, LowType::Pointer(LowPointerKind::String));
        low.verify().unwrap();
    }

    #[test]
    fn accepts_void_call_with_unused_statement_anchor() {
        let mir = function(
            "void_call",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "x", TyKind::Int64),
                local(1, "anchor", TyKind::Int64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    1,
                    MirRValue::Call {
                        func: "observe".into(),
                        args: vec![MirOperand::Local(0)],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(0)),
            )],
        );
        let low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        let LowOp::Call { abi, .. } = &low.blocks[0].instructions[0].op else {
            panic!("direct call")
        };
        assert_eq!(abi.return_ty, LowType::Void);
        assert_eq!(low.blocks[0].instructions[0].ty, LowType::I64);
        low.verify().unwrap();
    }

    #[test]
    fn verifier_rejects_unchecked_load_without_dominating_proof() {
        let mir = function(
            "get",
            vec![TyKind::Vector, TyKind::Int64],
            TyKind::Float64,
            vec![
                local(0, "v", TyKind::Vector),
                local(1, "i", TyKind::Int64),
                local(2, "x", TyKind::Float64),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_get".into(),
                        args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                )],
                MirTerminator::Return(MirOperand::Local(2)),
            )],
        );
        let mut low = LowFunction::from_mid(&MidFunction::from_mir(&mir).unwrap()).unwrap();
        let LowOp::VectorGetChecked {
            vector,
            index,
            element_ty,
        } = low.blocks[0].instructions[0].op.clone()
        else {
            panic!("vector get")
        };
        low.blocks[0].instructions[0].op = LowOp::VectorLoadUnchecked {
            vector,
            index,
            element_ty,
            proof: 0,
            alias: LowAliasClass::Unknown,
        };
        let error = low
            .verify()
            .expect_err("unchecked load without proof must fail");
        assert!(error.contains("missing proof"), "{error}");
    }

    #[test]
    fn lowers_nominal_class_parameterized_list_nullable_and_any_as_i64() {
        let node_ty = TyKind::Class("Node".into());
        let opt_node_ty = TyKind::nullable(node_ty.clone());
        let float_list_ty = TyKind::list_of(TyKind::Float64);
        let untyped_list_ty = TyKind::untyped_list();

        assert_eq!(LowType::from_tykind(&node_ty), LowType::I64);
        assert_eq!(LowType::from_tykind(&opt_node_ty), LowType::I64);
        assert_eq!(LowType::from_tykind(&float_list_ty), LowType::I64);
        assert_eq!(LowType::from_tykind(&untyped_list_ty), LowType::I64);
        assert_eq!(LowType::from_tykind(&TyKind::Any), LowType::I64);

        let mir = function(
            "typed_handles",
            vec![node_ty.clone(), float_list_ty.clone(), TyKind::Any],
            opt_node_ty.clone(),
            vec![
                local(0, "node", node_ty),
                local(1, "xs", float_list_ty),
                local(2, "slot", TyKind::Any),
                local(3, "out", opt_node_ty),
            ],
            vec![block(
                0,
                vec![MirStmt::Assign(
                    3,
                    MirRValue::Use(MirOperand::Local(0)),
                )],
                MirTerminator::Return(MirOperand::Local(3)),
            )],
        );

        let mid = MidFunction::from_mir(&mir).expect("MidMIR");
        let low = LowFunction::from_mid(&mid).expect("LowMIR");
        assert_eq!(
            low.signature.params,
            vec![LowType::I64, LowType::I64, LowType::I64]
        );
        assert_eq!(low.signature.return_ty, LowType::I64);
        low.verify().expect("LowMIR verification");

        // ARC pointer functions must still fall back to Semantic MIR so backend
        // ARC cleanup preserves `Class(_)` / `List(_)` local ownership metadata.
        let prepared = prepare_module_for_codegen(&MirModule {
            functions: vec![mir],
            externs: vec![],
            type_layouts: Default::default(),
        });
        assert_eq!(prepared.lowered_functions, 0);
        assert_eq!(prepared.fallback_functions, 1);
        assert!(prepared.diagnostics[0].contains("unsupported pointer type"));
    }

    #[test]
    fn layout_allocation_and_boxing_intrinsics_stay_on_semantic_mir_path() {
        for (callee, args, arg_types, ret_ty) in [
            (
                "talqor_intrinsic_struct_stack_alloc",
                vec![
                    MirOperand::ConstInt(1),
                    MirOperand::ConstInt(16),
                    MirOperand::ConstInt(8),
                ],
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                TyKind::Int64,
            ),
            (
                "talqor_intrinsic_obj_alloc_fixed",
                vec![MirOperand::ConstInt(1), MirOperand::ConstInt(16)],
                vec![TyKind::Int64, TyKind::Int64],
                TyKind::Int64,
            ),
            (
                "talqor_intrinsic_struct_box",
                vec![MirOperand::ConstInt(0), MirOperand::ConstInt(1)],
                vec![TyKind::Int64, TyKind::Int64],
                TyKind::Int64,
            ),
            (
                "talqor_intrinsic_struct_unbox",
                vec![
                    MirOperand::ConstInt(0),
                    MirOperand::ConstInt(0),
                    MirOperand::ConstInt(16),
                ],
                vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                TyKind::Void,
            ),
        ] {
            let mir = function(
                "layout_intrinsic_fallback",
                vec![],
                TyKind::Int64,
                vec![local(0, "raw", TyKind::Int64)],
                vec![block(
                    0,
                    vec![MirStmt::Assign(
                        0,
                        MirRValue::RuntimeCall {
                            func: callee.into(),
                            args,
                            arg_types,
                            ret_ty,
                        },
                    )],
                    MirTerminator::Return(MirOperand::ConstInt(0)),
                )],
            );
            let prepared = prepare_module_for_codegen(&MirModule {
                functions: vec![mir],
                externs: vec![],
                type_layouts: Default::default(),
            });
            assert_eq!(prepared.lowered_functions, 0);
            assert_eq!(prepared.fallback_functions, 1);
            assert!(prepared.diagnostics[0].contains(callee));
        }
    }
}
