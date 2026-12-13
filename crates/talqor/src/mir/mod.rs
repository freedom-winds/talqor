//! MIR — Mid-level Intermediate Representation
//!
//! Per tech route S4.5, MIR is Talqor's **formal semantic boundary**.
//! Phase 2: RuntimeCall for objects, collections, closures, iterators, exceptions.

pub mod low;
pub mod mid;
pub mod opt;

use crate::ast::{BinaryOp, UnaryOp};
use crate::hir::{self, HirExpr, HirExternFunction, HirFunction, HirModule, HirStmt, TyKind};
use std::collections::HashMap;

pub type LocalId = u32;
pub type BlockId = u32;

// ---------------------------------------------------------------------------
// MIR nodes
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct MirModule {
    pub functions: Vec<MirFunction>,
    /// C ABI extern function declarations (ADR 0001).
    /// Declared with Linkage::Import in codegen; resolved at JIT time via
    /// dlsym / GetProcAddress, or at AOT link time by the system linker.
    pub externs: Vec<HirExternFunction>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirFunction {
    pub name: String,
    pub sig: MirFuncSig,
    pub locals: Vec<MirLocal>,
    pub blocks: Vec<MirBlock>,
    pub is_closure_body: bool,
    /// True for `f__resume` emitted from an async function body (ADR 0003 §1).
    /// Codegen and downstream passes can treat this as an ordinary function;
    /// the flag is informational for tooling.
    pub is_async_resume: bool,
    /// Pointer-typed temps that were moved-out into named locals (via Let/Assign)
    /// or passed as the sole argument of a constructor chain. Cleanup skips them
    /// to avoid double-release; the receiving named local owns the ARC.
    pub moved_locals: std::collections::HashSet<LocalId>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirFuncSig {
    pub params: Vec<TyKind>,
    pub return_ty: TyKind,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirLocal {
    pub id: LocalId,
    pub name: String,
    pub ty: TyKind,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirBlock {
    pub id: BlockId,
    pub stmts: Vec<MirStmt>,
    pub terminator: Option<MirTerminator>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirStmt {
    Assign(LocalId, MirRValue),
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirRValue {
    Use(MirOperand),
    BinaryOp(BinaryOp, MirOperand, MirOperand, TyKind),
    UnaryOp(UnaryOp, MirOperand, TyKind),
    Call {
        func: String,
        args: Vec<MirOperand>,
        ret_ty: TyKind,
    },
    /// Generic runtime function call (C ABI)
    RuntimeCall {
        func: String,
        args: Vec<MirOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    /// Get function address as i64 pointer
    FuncAddr(String),
    /// Call through closure: get func_ptr, call_indirect(sig, func_ptr, [env, args...])
    ClosureCall {
        closure: MirOperand,
        args: Vec<MirOperand>,
        arg_types: Vec<TyKind>,
        ret_ty: TyKind,
    },
    // Runtime string operations
    PrintInt(MirOperand),
    PrintFloat(MirOperand),
    PrintBool(MirOperand),
    PrintStr(MirOperand),
    StrFromInt(MirOperand),
    StrFromFloat(MirOperand),
    StrConcat(MirOperand, MirOperand),
    StringLit(String),
    /// Function-entry pooled literal with an explicit immortal runtime header.
    ImmortalStringLit(String),
    StringBuilderAppendLiteral {
        builder: MirOperand,
        text: String,
    },
    // Power operations (replace placeholder)
    PowInt(MirOperand, MirOperand),
    PowFloat(MirOperand, MirOperand),
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirOperand {
    Local(LocalId),
    ConstInt(i64),
    ConstFloat(f64),
    ConstBool(bool),
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirTerminator {
    Return(MirOperand),
    ReturnVoid,
    Goto(BlockId),
    Branch {
        cond: MirOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
}

// ---------------------------------------------------------------------------
// HIR -> MIR lowering
// ---------------------------------------------------------------------------

pub struct MirBuilder {
    locals: Vec<MirLocal>,
    blocks: Vec<MirBlock>,
    current_block: BlockId,
    next_local: LocalId,
    next_block: BlockId,
    named_locals: HashMap<String, LocalId>,
    loop_stack: Vec<(BlockId, BlockId)>, // (continue_target, exit_block)
    // Exception handling
    in_try: bool,
    except_block: Option<BlockId>,
    // For-loop tag tracking: var_local_id -> tag_local_id
    tagged_locals: HashMap<LocalId, LocalId>,
    // Current function's return type (for raise to know what to return)
    current_return_ty: TyKind,
    // -- Async lowering (ADR 0003) --
    /// True while we are emitting the body of `f__resume` for an async
    /// function. Gates the Await lowering and the suspend/reload dance.
    is_async_resume: bool,
    /// Local holding the self-task pointer inside `f__resume` (always
    /// local 0 — the sole parameter).
    self_task_local: Option<LocalId>,
    /// Declared inner result type of the async function (the `T` in
    /// `async def f() -> T`), so we know whether to publish the final
    /// result via `talqor_task_set_result_i64` or `_f64`.
    async_return_ty: TyKind,
    /// Next state ID to use for an await suspend point. Starts at 1
    /// (state 0 = first entry).
    next_await_state: i64,
    /// Map from named local → slot index in `task.locals_i64`.
    i64_slot_of: HashMap<String, usize>,
    /// Map from named local → slot index in `task.locals_f64`.
    f64_slot_of: HashMap<String, usize>,
    /// Ownership-aware task-frame slots for named pointer locals.
    ptr_slot_of: HashMap<String, usize>,
    /// Running list of (state_id, resume_block) pairs. The state-dispatch
    /// prelude is built from this after the body has been lowered.
    resume_points: Vec<(i64, BlockId)>,
    /// The block where the original body starts (state == 0 target).
    body_entry_block: BlockId,
    /// Temps whose pointer value has been moved into a named local via Let/Assign.
    /// These are skipped by cleanup to avoid double-release — ownership now lives
    /// with the receiving named local. See ADR 0003 §5 (ARC ownership rules).
    moved_locals: std::collections::HashSet<LocalId>,
    /// Class and structure definitions for default field initialization.
    classes: HashMap<String, hir::HirClass>,
    /// Declared parameter types of functions/methods/externs for call-site coercion.
    func_sigs: HashMap<String, Vec<TyKind>>,
}

/// ADR 0003 §5 / ARC: types whose MIR locals are ref-counted pointers and
/// must be released at function exit (see `emit_arc_cleanup` in codegen).
fn is_arc_pointer_ty(ty: &TyKind) -> bool {
    ty.is_pointer()
}

/// Single-word `i64` sentinels encoding `none` for scalar nullable types
/// (`bool?`, `float?`, `int?`) across untagged boundaries (function params,
/// function returns, closure env, async task slots/results).
const SENTINEL_BOOL_NONE: i64 = -1;
const SENTINEL_FLOAT_NONE: i64 = 0x7ff8_0000_5451_0001_u64 as i64;
const SENTINEL_INT_NONE: i64 = i64::MIN + 0x5451;

/// Returns `(none_sentinel_i64, non_null_runtime_tag)` for scalar nullables.
fn scalar_nullable_none_sentinel(ty: &TyKind) -> Option<(i64, i64)> {
    match ty {
        TyKind::Nullable(inner) => match inner.as_ref() {
            TyKind::Bool => Some((SENTINEL_BOOL_NONE, crate::runtime::TAG_BOOL)),
            TyKind::Float64 => Some((SENTINEL_FLOAT_NONE, crate::runtime::TAG_FLOAT)),
            TyKind::Int64 => Some((SENTINEL_INT_NONE, crate::runtime::TAG_INT)),
            _ => None,
        },
        _ => None,
    }
}

/// Statically nullable scalar types (`int?`, `float?`, `bool?`) keep an `i64`
/// MIR local representation paired with a companion runtime tag local.
fn is_scalar_nullable(ty: &TyKind) -> bool {
    scalar_nullable_none_sentinel(ty).is_some()
}

/// Return the value of the side-effect-free integer literal forms that are
/// useful when selecting a range-loop direction during MIR construction.
fn hir_const_int(expr: &HirExpr) -> Option<i64> {
    match expr {
        HirExpr::IntLit(value) => Some(*value),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ty: TyKind::Int64,
        } => hir_const_int(operand)?.checked_neg(),
        _ => None,
    }
}

impl MirBuilder {
    fn new_with_context(
        classes: HashMap<String, hir::HirClass>,
        func_sigs: HashMap<String, Vec<TyKind>>,
    ) -> Self {
        Self {
            locals: Vec::new(),
            blocks: Vec::new(),
            current_block: 0,
            next_local: 0,
            next_block: 0,
            named_locals: HashMap::new(),
            loop_stack: Vec::new(),
            in_try: false,
            except_block: None,
            tagged_locals: HashMap::new(),
            current_return_ty: TyKind::Void,
            is_async_resume: false,
            self_task_local: None,
            async_return_ty: TyKind::Void,
            next_await_state: 1,
            i64_slot_of: HashMap::new(),
            f64_slot_of: HashMap::new(),
            ptr_slot_of: HashMap::new(),
            resume_points: Vec::new(),
            body_entry_block: 0,
            moved_locals: std::collections::HashSet::new(),
            classes,
            func_sigs,
        }
    }

    // -- Public entry --

    pub fn lower_module(hir: &HirModule) -> MirModule {
        let mut functions = Vec::new();
        let classes: HashMap<String, hir::HirClass> = hir
            .classes
            .iter()
            .map(|c| (c.name.clone(), c.clone()))
            .collect();
        let mut func_sigs: HashMap<String, Vec<TyKind>> = HashMap::new();
        for f in &hir.functions {
            func_sigs.insert(
                f.name.clone(),
                f.params.iter().map(|p| p.ty.clone()).collect(),
            );
        }
        for ext in &hir.externs {
            func_sigs
                .entry(ext.name.clone())
                .or_insert_with(|| ext.params.clone());
        }
        for cls in &hir.classes {
            if let Some(ref init_fn) = cls.init_method {
                func_sigs
                    .entry(init_fn.name.clone())
                    .or_insert_with(|| init_fn.params.iter().map(|p| p.ty.clone()).collect());
            }
            for m in cls.methods.iter().chain(cls.static_methods.iter()) {
                func_sigs
                    .entry(m.name.clone())
                    .or_insert_with(|| m.params.iter().map(|p| p.ty.clone()).collect());
            }
        }

        for f in &hir.functions {
            Self::emit_function_into(f, &classes, &func_sigs, &mut functions);
        }

        // Wrap top-level statements in __talqor_main
        if !hir.main_body.is_empty() {
            let main_fn = HirFunction {
                name: "__talqor_main".to_string(),
                params: vec![],
                return_ty: TyKind::Void,
                body: hir.main_body.clone(),
                is_closure_body: false,
                captures: Vec::new(),
                is_async: false,
            };
            Self::emit_function_into(&main_fn, &classes, &func_sigs, &mut functions);
        }

        MirModule {
            functions,
            externs: hir.externs.clone(),
        }
    }

    /// Dispatch: async functions produce a constructor + `__resume` pair
    /// (ADR 0003 §1); sync functions produce a single MirFunction.
    fn emit_function_into(
        f: &HirFunction,
        classes: &HashMap<String, hir::HirClass>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
        out: &mut Vec<MirFunction>,
    ) {
        if f.is_async {
            let (constructor, resume) = Self::lower_async_function(f, classes, func_sigs);
            out.push(constructor);
            out.push(resume);
        } else {
            out.push(Self::lower_function(f, classes, func_sigs));
        }
    }

    fn lower_function(
        f: &HirFunction,
        classes: &HashMap<String, hir::HirClass>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
    ) -> MirFunction {
        let mut b = MirBuilder::new_with_context(classes.clone(), func_sigs.clone());
        b.current_return_ty = f.return_ty.clone();

        let entry = b.new_block();
        b.current_block = entry;

        // Params become the first N locals
        for p in &f.params {
            let id = b.new_local(p.name.clone(), p.ty.clone());
            b.named_locals.insert(p.name.clone(), id);
        }
        b.retain_pointer_params((0..f.params.len() as LocalId).collect());
        for (idx, p) in f.params.iter().enumerate() {
            b.reconstruct_scalar_nullable_tag(idx as LocalId, &p.ty);
        }

        // Lower body
        b.lower_stmts(&f.body);

        // Default terminator
        if !b.block_terminated(b.current_block) {
            let term = if f.return_ty == TyKind::Void {
                MirTerminator::ReturnVoid
            } else if let Some((sentinel, _)) = scalar_nullable_none_sentinel(&f.return_ty) {
                MirTerminator::Return(MirOperand::ConstInt(sentinel))
            } else {
                let zero = match f.return_ty.clone() {
                    TyKind::Int64 => MirOperand::ConstInt(0),
                    TyKind::Float64 => MirOperand::ConstFloat(0.0),
                    TyKind::Bool => MirOperand::ConstBool(false),
                    ret_ty => MirOperand::Local(b.new_temp(ret_ty)),
                };
                MirTerminator::Return(zero)
            };
            b.set_terminator(b.current_block, term);
        }

        MirFunction {
            name: f.name.clone(),
            sig: MirFuncSig {
                params: f.params.iter().map(|p| p.ty.clone()).collect(),
                return_ty: f.return_ty.clone(),
            },
            locals: b.locals,
            blocks: b.blocks,
            is_closure_body: f.is_closure_body,
            is_async_resume: false,
            moved_locals: b.moved_locals,
        }
    }

    /// Walk the HIR body and pre-assign spill slots for every named local
    /// (params + `let` bindings). Keeps slot indices deterministic and
    /// shared between the constructor and `__resume` halves.
    fn plan_async_slots(
        f: &HirFunction,
    ) -> (
        HashMap<String, usize>,
        HashMap<String, usize>,
        HashMap<String, usize>,
    ) {
        fn visit(
            stmts: &[HirStmt],
            i64s: &mut HashMap<String, usize>,
            f64s: &mut HashMap<String, usize>,
            ptrs: &mut HashMap<String, usize>,
        ) {
            for s in stmts {
                match s {
                    HirStmt::Let { name, ty, .. } => {
                        if i64s.contains_key(name)
                            || f64s.contains_key(name)
                            || ptrs.contains_key(name)
                        {
                            continue;
                        }
                        if *ty == TyKind::Float64 {
                            let idx = f64s.len();
                            f64s.insert(name.clone(), idx);
                        } else if ty.is_pointer() {
                            let idx = ptrs.len();
                            ptrs.insert(name.clone(), idx);
                        } else {
                            let idx = i64s.len();
                            i64s.insert(name.clone(), idx);
                        }
                    }
                    HirStmt::If {
                        then_body,
                        elif_branches,
                        else_body,
                        ..
                    } => {
                        visit(then_body, i64s, f64s, ptrs);
                        for (_, body) in elif_branches {
                            visit(body, i64s, f64s, ptrs);
                        }
                        visit(else_body, i64s, f64s, ptrs);
                    }
                    HirStmt::While { body, .. } => visit(body, i64s, f64s, ptrs),
                    HirStmt::For { body, .. } | HirStmt::ForRange { body, .. } => {
                        visit(body, i64s, f64s, ptrs)
                    }
                    HirStmt::Try {
                        body,
                        except_body,
                        finally_body,
                        ..
                    } => {
                        visit(body, i64s, f64s, ptrs);
                        visit(except_body, i64s, f64s, ptrs);
                        visit(finally_body, i64s, f64s, ptrs);
                    }
                    _ => {}
                }
            }
        }
        let mut i64s: HashMap<String, usize> = HashMap::new();
        let mut f64s: HashMap<String, usize> = HashMap::new();
        let mut ptrs: HashMap<String, usize> = HashMap::new();
        for p in &f.params {
            if p.ty == TyKind::Float64 {
                let idx = f64s.len();
                f64s.insert(p.name.clone(), idx);
            } else if p.ty.is_pointer() {
                let idx = ptrs.len();
                ptrs.insert(p.name.clone(), idx);
            } else {
                let idx = i64s.len();
                i64s.insert(p.name.clone(), idx);
            }
        }
        visit(&f.body, &mut i64s, &mut f64s, &mut ptrs);
        (i64s, f64s, ptrs)
    }

    /// Lower an `async def f(...) -> T { body }` into a constructor +
    /// `f__resume` state machine (ADR 0003 §1).
    fn lower_async_function(
        f: &HirFunction,
        classes: &HashMap<String, hir::HirClass>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
    ) -> (MirFunction, MirFunction) {
        let (i64_slots, f64_slots, ptr_slots) = Self::plan_async_slots(f);
        let num_i64 = i64_slots.len() as i64;
        let num_f64 = f64_slots.len() as i64;
        let num_ptr = ptr_slots.len() as i64;
        let resume_name = format!("{}__resume", f.name);

        let constructor = Self::build_async_constructor(
            f,
            &resume_name,
            num_i64,
            num_f64,
            num_ptr,
            &i64_slots,
            &f64_slots,
            &ptr_slots,
            classes,
            func_sigs,
        );
        let resume = Self::build_async_resume(
            f,
            &resume_name,
            i64_slots,
            f64_slots,
            ptr_slots,
            classes,
            func_sigs,
        );
        (constructor, resume)
    }

    /// Constructor body:
    ///   t = talqor_task_new(func_addr(f__resume), n_i64, n_f64)
    ///   talqor_task_set_local_i64(t, slot_i, param_i)   -- for each param
    ///   talqor_task_set_local_f64(t, slot_j, param_j)
    ///   return t
    fn build_async_constructor(
        f: &HirFunction,
        resume_name: &str,
        num_i64: i64,
        num_f64: i64,
        num_ptr: i64,
        i64_slots: &HashMap<String, usize>,
        f64_slots: &HashMap<String, usize>,
        ptr_slots: &HashMap<String, usize>,
        classes: &HashMap<String, hir::HirClass>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
    ) -> MirFunction {
        let mut b = MirBuilder::new_with_context(classes.clone(), func_sigs.clone());
        b.current_return_ty = TyKind::Task;
        let entry = b.new_block();
        b.current_block = entry;

        let mut param_locals: Vec<(String, LocalId, TyKind)> = Vec::new();
        for p in &f.params {
            let id = b.new_local(p.name.clone(), p.ty.clone());
            b.named_locals.insert(p.name.clone(), id);
            param_locals.push((p.name.clone(), id, p.ty.clone()));
        }
        b.retain_pointer_params(param_locals.iter().map(|(_, id, _)| *id).collect());

        // The pointer-slot constructor extends the legacy scalar-only ABI.
        let func_addr_tmp = b.new_temp(TyKind::Int64);
        b.emit(MirStmt::Assign(
            func_addr_tmp,
            MirRValue::FuncAddr(resume_name.to_string()),
        ));
        let task_local = b.new_temp(TyKind::Task);
        b.emit(MirStmt::Assign(
            task_local,
            MirRValue::RuntimeCall {
                func: "talqor_task_new_with_ptrs".to_string(),
                args: vec![
                    MirOperand::Local(func_addr_tmp),
                    MirOperand::ConstInt(num_i64),
                    MirOperand::ConstInt(num_f64),
                    MirOperand::ConstInt(num_ptr),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Task,
            },
        ));

        // Spill each param into its slot.
        let dummy = b.new_temp(TyKind::Int64);
        for (name, param_local, ty) in &param_locals {
            if *ty == TyKind::Float64 {
                if let Some(&slot) = f64_slots.get(name) {
                    b.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_f64".to_string(),
                            args: vec![
                                MirOperand::Local(task_local),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::Local(*param_local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else if ty.is_pointer() {
                if let Some(&slot) = ptr_slots.get(name) {
                    b.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_ptr".to_string(),
                            args: vec![
                                MirOperand::Local(task_local),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::ConstInt(ty.tag()),
                                MirOperand::Local(*param_local),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else {
                if let Some(&slot) = i64_slots.get(name) {
                    b.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_i64".to_string(),
                            args: vec![
                                MirOperand::Local(task_local),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::Local(*param_local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            }
        }

        b.set_terminator(
            b.current_block,
            MirTerminator::Return(MirOperand::Local(task_local)),
        );

        MirFunction {
            name: f.name.clone(),
            sig: MirFuncSig {
                params: f.params.iter().map(|p| p.ty.clone()).collect(),
                return_ty: TyKind::Task,
            },
            locals: b.locals,
            blocks: b.blocks,
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: b.moved_locals,
        }
    }

    /// Resume body shape:
    ///
    ///   dispatch:
    ///     state = talqor_task_get_state(self)
    ///     if state == 0 goto body_entry
    ///     if state == 1 goto resume_1
    ///     ...
    ///     (fallthrough: return TASK_ERROR — should be unreachable)
    ///   body_entry:
    ///     <original body>, with returns replaced by set_result_* + return TASK_READY
    ///     and each await site split into a suspend + resume_k pair
    fn build_async_resume(
        f: &HirFunction,
        resume_name: &str,
        i64_slots: HashMap<String, usize>,
        f64_slots: HashMap<String, usize>,
        ptr_slots: HashMap<String, usize>,
        classes: &HashMap<String, hir::HirClass>,
        func_sigs: &HashMap<String, Vec<TyKind>>,
    ) -> MirFunction {
        let mut b = MirBuilder::new_with_context(classes.clone(), func_sigs.clone());
        b.current_return_ty = TyKind::Int64; // resume returns status code
        b.is_async_resume = true;
        b.async_return_ty = f.return_ty.clone();
        b.i64_slot_of = i64_slots;
        b.f64_slot_of = f64_slots;
        b.ptr_slot_of = ptr_slots;

        // Dispatch block is block 0 and holds only the state-dispatch prelude.
        let dispatch_block = b.new_block();
        b.current_block = dispatch_block;

        // local 0 = self-task (the sole parameter)
        let self_task = b.new_local("__self_task".to_string(), TyKind::Task);
        b.self_task_local = Some(self_task);
        b.retain_pointer_params(vec![self_task]);

        // Create body_entry block — we'll fill it after emitting dispatch.
        let body_entry = b.new_block();
        b.body_entry_block = body_entry;

        // --- Lower the body into body_entry ---
        b.current_block = body_entry;

        // Reload all pre-assigned named locals from their task slots, then
        // install them in `named_locals` so subsequent lookups find them.
        // Params first (so they're reloadable on state 0 just like `let`s).
        for p in &f.params {
            let local = b.new_local(p.name.clone(), p.ty.clone());
            b.named_locals.insert(p.name.clone(), local);
            b.emit_reload_named(p.name.clone(), local, p.ty.clone());
        }

        b.lower_stmts(&f.body);

        // Default trailing terminator: publish void result and return READY.
        if !b.block_terminated(b.current_block) {
            b.emit_finish_and_return(None);
        }

        // --- Now fill in the dispatch prelude ---
        // We walk resume_points in order, chaining compare+branch blocks.
        b.fill_dispatch(dispatch_block);

        MirFunction {
            name: resume_name.to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::Task],
                return_ty: TyKind::Int64, // status code
            },
            locals: b.locals,
            blocks: b.blocks,
            is_closure_body: false,
            is_async_resume: true,
            moved_locals: b.moved_locals,
        }
    }

    /// Emit a reload of `name`'s task-slot value into `local`. No-op if
    /// the name has no spill slot (e.g. pointer-typed params).
    fn emit_reload_named(&mut self, name: String, local: LocalId, ty: TyKind) {
        let self_task = match self.self_task_local {
            Some(t) => t,
            None => return,
        };
        if ty == TyKind::Float64 {
            if let Some(&slot) = self.f64_slot_of.get(&name) {
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_f64".to_string(),
                        args: vec![
                            MirOperand::Local(self_task),
                            MirOperand::ConstInt(slot as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
            }
        } else if ty.is_pointer() {
            if let Some(&slot) = self.ptr_slot_of.get(&name) {
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(self_task),
                            MirOperand::ConstInt(slot as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: ty.clone(),
                    },
                ));
                // Frame loads borrow the owning slot. Promote the borrow to a
                // local ownership unit so ordinary ARC cleanup remains valid
                // on READY, PENDING, ERROR, and exceptional exits.
                let retain = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    retain,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![MirOperand::ConstInt(ty.tag()), MirOperand::Local(local)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
        } else {
            if let Some(&slot) = self.i64_slot_of.get(&name) {
                self.emit(MirStmt::Assign(
                    local,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_local_i64".to_string(),
                        args: vec![
                            MirOperand::Local(self_task),
                            MirOperand::ConstInt(slot as i64),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                self.reconstruct_scalar_nullable_tag(local, &ty);
            }
        }
    }

    /// Emit spills for every currently-named local that has a slot.
    fn emit_spill_all(&mut self) {
        let self_task = match self.self_task_local {
            Some(t) => t,
            None => return,
        };
        // Clone out to avoid borrow conflicts while calling `emit`.
        let names: Vec<(String, LocalId, TyKind)> = self
            .named_locals
            .iter()
            .map(|(n, &id)| (n.clone(), id, self.locals[id as usize].ty.clone()))
            .collect();
        let dummy = self.new_temp(TyKind::Int64);
        for (name, local, ty) in names {
            if ty == TyKind::Float64 {
                if let Some(&slot) = self.f64_slot_of.get(&name) {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_f64".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else if ty.is_pointer() {
                if let Some(&slot) = self.ptr_slot_of.get(&name) {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_ptr".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::ConstInt(ty.tag()),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                                TyKind::Int64,
                            ],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            } else {
                if let Some(&slot) = self.i64_slot_of.get(&name) {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_task_set_local_i64".to_string(),
                            args: vec![
                                MirOperand::Local(self_task),
                                MirOperand::ConstInt(slot as i64),
                                MirOperand::Local(local),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            }
        }
    }

    /// Emit reloads for every currently-named local that has a slot.
    fn emit_reload_all(&mut self) {
        let names: Vec<(String, LocalId, TyKind)> = self
            .named_locals
            .iter()
            .map(|(n, &id)| (n.clone(), id, self.locals[id as usize].ty.clone()))
            .collect();
        for (name, local, ty) in names {
            self.emit_reload_named(name, local, ty);
        }
    }

    /// At a `return expr;` inside an async function: publish the final
    /// result into the self-task and return TASK_READY (1).
    /// If `value` is None (return void), publishes a None-tagged zero.
    fn emit_finish_and_return(&mut self, value: Option<(MirOperand, TyKind)>) {
        let self_task = match self.self_task_local {
            Some(t) => t,
            None => {
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_READY)),
                );
                return;
            }
        };
        let dummy = self.new_temp(TyKind::Int64);
        match value {
            Some((op, ty)) if ty == TyKind::Float64 => {
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_result_f64".to_string(),
                        args: vec![MirOperand::Local(self_task), op],
                        arg_types: vec![TyKind::Int64, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            Some((op, ty)) => {
                let tag = MirOperand::ConstInt(ty.tag());
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_result_i64".to_string(),
                        args: vec![MirOperand::Local(self_task), tag, op],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            None => {
                let tag = MirOperand::ConstInt(TyKind::None.tag());
                let payload = if let Some((sentinel, _)) =
                    scalar_nullable_none_sentinel(&self.async_return_ty)
                {
                    MirOperand::ConstInt(sentinel)
                } else {
                    MirOperand::ConstInt(0)
                };
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_set_result_i64".to_string(),
                        args: vec![MirOperand::Local(self_task), tag, payload],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
        }
        self.set_terminator(
            self.current_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_READY)),
        );
    }

    fn emit_finish_and_return_tagged(&mut self, val: MirOperand, tag: MirOperand) {
        if let Some(self_task) = self.self_task_local {
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_task_set_result_i64".to_string(),
                    args: vec![MirOperand::Local(self_task), tag, val],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        self.set_terminator(
            self.current_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_READY)),
        );
    }

    /// Populate `dispatch_block` with the state-dispatch cascade:
    ///
    ///   state = get_state(self)
    ///   if state == 0 goto body_entry
    ///   if state == 1 goto resume_1
    ///   ...
    ///   else return TASK_ERROR
    fn fill_dispatch(&mut self, dispatch_block: BlockId) {
        self.current_block = dispatch_block;
        let self_task = self.self_task_local.expect("resume missing self_task");

        // state = talqor_task_get_state(self)
        let state_tmp = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            state_tmp,
            MirRValue::RuntimeCall {
                func: "talqor_task_get_state".to_string(),
                args: vec![MirOperand::Local(self_task)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        // zero_cmp = (state == 0); branch(zero_cmp, body_entry, next_test_0)
        let zero_cmp = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            zero_cmp,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(state_tmp),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));

        let body_entry = self.body_entry_block;
        let points = self.resume_points.clone();
        let mut next_test = self.new_block();
        self.set_terminator(
            dispatch_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(zero_cmp),
                then_block: body_entry,
                else_block: next_test,
            },
        );

        for (state_id, resume_block) in points.iter() {
            self.current_block = next_test;
            let cmp = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                cmp,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(state_tmp),
                    MirOperand::ConstInt(*state_id),
                    TyKind::Bool,
                ),
            ));
            let after = self.new_block();
            self.set_terminator(
                next_test,
                MirTerminator::Branch {
                    cond: MirOperand::Local(cmp),
                    then_block: *resume_block,
                    else_block: after,
                },
            );
            next_test = after;
        }

        // Final `next_test` is the error trap — unreachable in practice.
        self.current_block = next_test;
        self.set_terminator(
            next_test,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_ERROR)),
        );
    }

    // -- Statement lowering --

    fn lower_stmts(&mut self, stmts: &[HirStmt]) {
        for stmt in stmts {
            if self.block_terminated(self.current_block) {
                break;
            }
            self.lower_stmt(stmt);
        }
    }

    fn lower_scoped_stmts(&mut self, stmts: &[HirStmt]) {
        let saved_locals = self.named_locals.clone();
        self.lower_stmts(stmts);
        self.named_locals = saved_locals;
    }

    fn lower_stmt(&mut self, stmt: &HirStmt) {
        match stmt {
            HirStmt::Let { name, ty, init } => {
                let local = self.new_local(name.clone(), ty.clone());
                let raw_val = self.lower_expr(init);
                if is_scalar_nullable(ty) {
                    let tag_local = self.new_local(format!("{}_tag", name), TyKind::Int64);
                    let (val, tag_op) = self.coerce_scalar_nullable_value(raw_val, init, ty);
                    self.named_locals.insert(name.clone(), local);
                    self.emit(MirStmt::Assign(tag_local, MirRValue::Use(tag_op)));
                    self.tagged_locals.insert(local, tag_local);
                    self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                } else if *ty == TyKind::Any {
                    let tag_op = self.value_tag_operand(&raw_val, init);
                    let val = if self.operand_ty(&raw_val) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(raw_val)
                    } else if self.operand_ty(&raw_val) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw_val)
                    } else {
                        raw_val
                    };
                    let tag_local = self.new_local(format!("{}_tag", name), TyKind::Int64);
                    self.named_locals.insert(name.clone(), local);
                    self.emit(MirStmt::Assign(tag_local, MirRValue::Use(tag_op)));
                    self.tagged_locals.insert(local, tag_local);
                    self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                } else {
                    let val = if *ty == TyKind::Float64
                        && (self.operand_ty(&raw_val) != TyKind::Float64
                            || self.dynamic_tag_for_operand(&raw_val).is_some())
                    {
                        self.ensure_float64(raw_val, init)
                    } else {
                        raw_val
                    };
                    self.named_locals.insert(name.clone(), local);
                    self.prepare_owned_value(&val, ty);
                    self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                }
            }
            HirStmt::Assign { name, value } => {
                let raw_val = self.lower_expr(value);
                if let Some(&local) = self.named_locals.get(name) {
                    let dest_ty = self.locals[local as usize].ty.clone();
                    if is_scalar_nullable(&dest_ty) {
                        let (val, tag_op) =
                            self.coerce_scalar_nullable_value(raw_val, value, &dest_ty);
                        if let Some(&tag_local) = self.tagged_locals.get(&local) {
                            self.emit(MirStmt::Assign(tag_local, MirRValue::Use(tag_op)));
                        }
                        self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                    } else if dest_ty == TyKind::Any {
                        let tag_op = self.value_tag_operand(&raw_val, value);
                        let val = if self.operand_ty(&raw_val) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(raw_val)
                        } else if self.operand_ty(&raw_val) == TyKind::Bool {
                            self.ensure_i64_from_bool(raw_val)
                        } else {
                            raw_val
                        };
                        if let Some(&tag_local) = self.tagged_locals.get(&local) {
                            self.emit(MirStmt::Assign(tag_local, MirRValue::Use(tag_op)));
                        }
                        self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                    } else {
                        let val = if dest_ty == TyKind::Float64
                            && (self.operand_ty(&raw_val) != TyKind::Float64
                                || self.dynamic_tag_for_operand(&raw_val).is_some())
                        {
                            self.ensure_float64(raw_val, value)
                        } else {
                            raw_val
                        };
                        self.prepare_owned_value(&val, &dest_ty);
                        if is_arc_pointer_ty(&dest_ty) {
                            let dummy = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                dummy,
                                MirRValue::RuntimeCall {
                                    func: "talqor_arc_release".to_string(),
                                    args: vec![
                                        MirOperand::ConstInt(dest_ty.tag()),
                                        MirOperand::Local(local),
                                    ],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        }
                        self.emit(MirStmt::Assign(local, MirRValue::Use(val)));
                    }
                }
            }
            HirStmt::FieldAssign {
                object,
                field_idx,
                field_ty,
                value,
            } => {
                let obj = self.lower_expr(object);
                let val = self.lower_expr(value);
                let idx = MirOperand::ConstInt(*field_idx as i64);
                let tmp = self.new_temp(TyKind::Int64);
                if *field_ty == TyKind::Float64 {
                    let fval = self.ensure_float64(val, value);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_f64".to_string(),
                            args: vec![obj.clone(), idx, fval],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if *field_ty.non_null() == TyKind::Float64
                    && !value.ty().is_nullable()
                    && value.ty() != TyKind::Any
                {
                    let fval = self.ensure_float64(val, value);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_f64".to_string(),
                            args: vec![obj.clone(), idx, fval],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".to_string(),
                            args: vec![
                                obj.clone(),
                                MirOperand::ConstInt(*field_idx as i64),
                                MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if is_scalar_nullable(field_ty) {
                    let (packed_val, tag) =
                        self.coerce_scalar_nullable_value(val, value, field_ty);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set".to_string(),
                            args: vec![obj.clone(), idx, packed_val],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".to_string(),
                            args: vec![obj.clone(), MirOperand::ConstInt(*field_idx as i64), tag],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else {
                    let tag = if value.ty() == TyKind::None {
                        MirOperand::ConstInt(crate::runtime::TAG_NONE)
                    } else if *field_ty == TyKind::Any {
                        self.value_tag_operand(&val, value)
                    } else {
                        MirOperand::ConstInt(field_ty.tag())
                    };
                    let packed_val = if self.operand_ty(&val) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(val)
                    } else if self.operand_ty(&val) == TyKind::Bool {
                        self.ensure_i64_from_bool(val)
                    } else {
                        val
                    };
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set".to_string(),
                            args: vec![obj.clone(), idx, packed_val],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    // Set tag
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_set_tag".to_string(),
                            args: vec![obj.clone(), MirOperand::ConstInt(*field_idx as i64), tag],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            }
            HirStmt::IndexAssign {
                object,
                index,
                value,
                obj_ty,
            } => {
                let obj = self.lower_expr(object);
                let idx = self.lower_expr(index);
                let val = self.lower_expr(value);
                let tmp = self.new_temp(TyKind::Int64);
                match obj_ty {
                    TyKind::List(elem_ty) => {
                        if **elem_ty == TyKind::Float64
                            || (**elem_ty == TyKind::Any
                                && value.ty() == TyKind::Float64
                                && self.dynamic_tag_for_operand(&val).is_none()
                                && self.operand_ty(&val) == TyKind::Float64)
                        {
                            let fval = self.ensure_float64(val, value);
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_set_f64".to_string(),
                                    args: vec![obj, idx, fval],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Float64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        } else if is_scalar_nullable(elem_ty) {
                            let (coerced_val, tag) =
                                self.coerce_scalar_nullable_value(val, value, elem_ty);
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_set".to_string(),
                                    args: vec![obj, idx, tag, coerced_val],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        } else {
                            let tag = self.value_tag_operand(&val, value);
                            let packed_val = if self.operand_ty(&val) == TyKind::Float64 {
                                self.pack_float64_to_i64_bits(val)
                            } else {
                                val
                            };
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_set".to_string(),
                                    args: vec![obj, idx, tag, packed_val],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        }
                    }
                    TyKind::Vector => {
                        let fval = self.ensure_float64(val, value);
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_vec_set".to_string(),
                                args: vec![obj, idx, fval],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                    TyKind::Dict => {
                        let key = self.ensure_string_expr(idx, index);
                        if value.ty() == TyKind::Float64
                            && self.dynamic_tag_for_operand(&val).is_none()
                            && self.operand_ty(&val) == TyKind::Float64
                        {
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_set_f64".to_string(),
                                    args: vec![obj, key, val],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Float64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        } else {
                            let tag = self.value_tag_operand(&val, value);
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_set".to_string(),
                                    args: vec![obj, key, tag, val],
                                    arg_types: vec![
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                        TyKind::Int64,
                                    ],
                                    ret_ty: TyKind::Void,
                                },
                            ));
                        }
                    }
                    _ => {}
                }
            }
            HirStmt::If {
                cond,
                then_body,
                elif_branches,
                else_body,
            } => {
                self.lower_if(cond, then_body, elif_branches, else_body);
            }
            HirStmt::While { cond, body } => {
                self.lower_while(cond, body);
            }
            HirStmt::For {
                var,
                var_ty,
                iterable,
                iter_ty,
                body,
            } => {
                self.lower_for(var, var_ty.clone(), iterable, iter_ty.clone(), body);
            }
            HirStmt::ForRange {
                var,
                var_ty,
                start,
                stop,
                step,
                body,
            } => {
                self.lower_for_range(var, var_ty.clone(), start, stop, step, body);
            }
            HirStmt::Return(Some(expr)) => {
                let val = self.lower_expr(expr);
                if self.is_async_resume {
                    if self.async_return_ty == TyKind::Float64
                        && (self.operand_ty(&val) != TyKind::Float64
                            || self.dynamic_tag_for_operand(&val).is_some())
                    {
                        let fval = self.ensure_float64(val, expr);
                        self.emit_finish_and_return(Some((fval, TyKind::Float64)));
                    } else if is_scalar_nullable(&self.async_return_ty) {
                        let ret_ty = self.async_return_ty.clone();
                        let (ret_val, tag_op) =
                            self.coerce_scalar_nullable_value(val, expr, &ret_ty);
                        self.emit_finish_and_return_tagged(ret_val, tag_op);
                    } else if self.async_return_ty == TyKind::Any {
                        let tag_op = self.value_tag_operand(&val, expr);
                        let packed = if self.operand_ty(&val) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(val)
                        } else if self.operand_ty(&val) == TyKind::Bool {
                            self.ensure_i64_from_bool(val)
                        } else {
                            val
                        };
                        self.emit_finish_and_return_tagged(packed, tag_op);
                    } else {
                        let ty = if expr.ty() == TyKind::None {
                            TyKind::None
                        } else {
                            self.operand_ty(&val)
                        };
                        self.emit_finish_and_return(Some((val, ty)));
                    }
                } else {
                    let ret_val = if self.current_return_ty == TyKind::Float64
                        && (self.operand_ty(&val) != TyKind::Float64
                            || self.dynamic_tag_for_operand(&val).is_some())
                    {
                        self.ensure_float64(val, expr)
                    } else if is_scalar_nullable(&self.current_return_ty) {
                        let ret_ty = self.current_return_ty.clone();
                        let (coerced, _tag) =
                            self.coerce_scalar_nullable_value(val, expr, &ret_ty);
                        coerced
                    } else if self.current_return_ty == TyKind::Any
                        && self.operand_ty(&val) == TyKind::Float64
                    {
                        self.pack_float64_to_i64_bits(val)
                    } else if self.current_return_ty == TyKind::Any
                        && self.operand_ty(&val) == TyKind::Bool
                    {
                        self.ensure_i64_from_bool(val)
                    } else {
                        val
                    };
                    self.set_terminator(self.current_block, MirTerminator::Return(ret_val));
                }
            }
            HirStmt::Return(None) => {
                if self.is_async_resume {
                    self.emit_finish_and_return(None);
                } else {
                    self.set_terminator(self.current_block, MirTerminator::ReturnVoid);
                }
            }
            HirStmt::Break => {
                if let Some(&(_, exit_block)) = self.loop_stack.last() {
                    self.set_terminator(self.current_block, MirTerminator::Goto(exit_block));
                }
            }
            HirStmt::Continue => {
                if let Some(&(cond_block, _)) = self.loop_stack.last() {
                    self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));
                }
            }
            HirStmt::Expr(expr) => {
                let _ = self.lower_expr(expr);
            }
            HirStmt::Print { args } => {
                self.lower_print(args);
            }
            HirStmt::Try {
                body,
                except_var,
                except_body,
                finally_body,
            } => {
                self.lower_try(body, except_var, except_body, finally_body);
            }
            HirStmt::Raise { expr } => {
                self.lower_raise(expr);
            }
            HirStmt::Giveup { expr } => {
                let val = self.lower_expr(expr);
                let tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_giveup".to_string(),
                        args: vec![val],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
            HirStmt::Yield { expr, expr_ty } => {
                let val = self.lower_expr(expr);
                let tmp = self.new_temp(TyKind::Int64);
                if *expr_ty == TyKind::Float64
                    && self.dynamic_tag_for_operand(&val).is_none()
                    && self.operand_ty(&val) == TyKind::Float64
                {
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_yield_f64".to_string(),
                            args: vec![val],
                            arg_types: vec![TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else {
                    let tag = self.value_tag_operand(&val, expr);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_yield".to_string(),
                            args: vec![tag, val],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
            }
            HirStmt::CaptureSet { idx, value, ty } => {
                let raw_val = self.lower_expr(value);
                let (val, cap_tag) = if is_scalar_nullable(ty) {
                    self.coerce_scalar_nullable_value(raw_val, value, ty)
                } else {
                    let tag_op = if value.ty() == TyKind::None {
                        MirOperand::ConstInt(crate::runtime::TAG_NONE)
                    } else if let Some(tag_local) = self.dynamic_tag_for_operand(&raw_val) {
                        MirOperand::Local(tag_local)
                    } else {
                        MirOperand::ConstInt(ty.tag())
                    };
                    let packed = if self.operand_ty(&raw_val) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(raw_val)
                    } else if self.operand_ty(&raw_val) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw_val)
                    } else {
                        raw_val
                    };
                    (packed, tag_op)
                };
                let env_local = self.named_locals.get("__env").copied().unwrap_or(0); // __env is the first param in closure bodies
                let tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_set_env".to_string(),
                        args: vec![
                            MirOperand::Local(env_local),
                            MirOperand::ConstInt(*idx as i64),
                            val,
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                // Also set the tag
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_set_env_tag".to_string(),
                        args: vec![
                            MirOperand::Local(env_local),
                            MirOperand::ConstInt(*idx as i64),
                            cap_tag,
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
            }
        }
    }

    // -- Control flow --

    fn lower_if(
        &mut self,
        cond: &HirExpr,
        then_body: &[HirStmt],
        elif_branches: &[(HirExpr, Vec<HirStmt>)],
        else_body: &[HirStmt],
    ) {
        let cond_val = self.lower_expr(cond);
        let then_block = self.new_block();
        let merge_block = self.new_block();

        if elif_branches.is_empty() && else_body.is_empty() {
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: cond_val,
                    then_block,
                    else_block: merge_block,
                },
            );
            self.current_block = then_block;
            self.lower_scoped_stmts(then_body);
            if !self.block_terminated(self.current_block) {
                self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
            }
        } else {
            let else_block = self.new_block();
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: cond_val,
                    then_block,
                    else_block,
                },
            );

            self.current_block = then_block;
            self.lower_scoped_stmts(then_body);
            if !self.block_terminated(self.current_block) {
                self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
            }

            self.current_block = else_block;
            for (elif_cond, elif_body) in elif_branches {
                let elif_then = self.new_block();
                let elif_else = self.new_block();
                let elif_cond_val = self.lower_expr(elif_cond);
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: elif_cond_val,
                        then_block: elif_then,
                        else_block: elif_else,
                    },
                );
                self.current_block = elif_then;
                self.lower_scoped_stmts(elif_body);
                if !self.block_terminated(self.current_block) {
                    self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
                }
                self.current_block = elif_else;
            }
            if !else_body.is_empty() {
                self.lower_scoped_stmts(else_body);
            }
            if !self.block_terminated(self.current_block) {
                self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
            }
        }

        self.current_block = merge_block;
    }

    fn lower_while(&mut self, cond: &HirExpr, body: &[HirStmt]) {
        let cond_block = self.new_block();
        let body_block = self.new_block();
        let exit_block = self.new_block();

        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

        self.current_block = cond_block;
        let cond_val = self.lower_expr(cond);
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: cond_val,
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.current_block = body_block;
        self.loop_stack.push((cond_block, exit_block));
        self.lower_scoped_stmts(body);
        self.loop_stack.pop();
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));
        }

        self.current_block = exit_block;
    }

    fn lower_for(
        &mut self,
        var: &str,
        var_ty: TyKind,
        iterable: &HirExpr,
        iter_ty: TyKind,
        body: &[HirStmt],
    ) {
        // Lower iterable to get an iterator
        let iter_val = self.lower_expr(iterable);
        let saved_locals = self.named_locals.clone();

        // If iterable is a list, wrap it in an iterator
        let iter_local = self.new_local("__iter".to_string(), TyKind::Iterator);
        self.named_locals.insert("__iter".to_string(), iter_local);

        if iter_ty.is_list() {
            self.prepare_owned_value(&iter_val, &iter_ty);
            self.emit(MirStmt::Assign(
                iter_local,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_from_list".to_string(),
                    args: vec![iter_val],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
        } else {
            self.prepare_owned_value(&iter_val, &TyKind::Iterator);
            self.emit(MirStmt::Assign(iter_local, MirRValue::Use(iter_val)));
        }

        let use_dynamic_tag =
            var_ty == TyKind::Any || !iter_ty.is_list() || is_scalar_nullable(&var_ty);
        let local_ty = if var_ty == TyKind::Float64
            || var_ty.is_pointer()
            || (iter_ty.is_list() && var_ty == TyKind::Bool)
            || var_ty == TyKind::Any
            || is_scalar_nullable(&var_ty)
        {
            var_ty.clone()
        } else {
            TyKind::Int64
        };
        let var_local = self.new_local(var.to_string(), local_ty);
        self.named_locals.insert(var.to_string(), var_local);

        let tag_local = if use_dynamic_tag {
            let tl = self.new_local(format!("{}_tag", var), TyKind::Int64);
            self.tagged_locals.insert(var_local, tl);
            Some(tl)
        } else {
            None
        };

        if var_ty.is_pointer() {
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::Use(MirOperand::ConstInt(0)),
            ));
        }

        let cond_block = self.new_block();
        let body_block = self.new_block();
        let exit_block = self.new_block();

        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

        // Condition: iter_has_next
        self.current_block = cond_block;
        let has_next = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            has_next,
            MirRValue::RuntimeCall {
                func: "talqor_iter_has_next".to_string(),
                args: vec![MirOperand::Local(iter_local)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(has_next),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        // Body: advance iterator according to static element type
        self.current_block = body_block;
        if let Some(tl) = tag_local {
            self.emit(MirStmt::Assign(
                tl,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_tag".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            if is_scalar_nullable(&var_ty) {
                let raw = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    raw,
                    MirRValue::RuntimeCall {
                        func: "talqor_iter_next_data".to_string(),
                        args: vec![MirOperand::Local(iter_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let norm = self.normalize_scalar_nullable_from_tag(raw, tl, &var_ty);
                self.emit(MirStmt::Assign(
                    var_local,
                    MirRValue::Use(MirOperand::Local(norm)),
                ));
                self.tagged_locals.insert(var_local, tl);
            } else {
                self.emit(MirStmt::Assign(
                    var_local,
                    MirRValue::RuntimeCall {
                        func: "talqor_iter_next_data".to_string(),
                        args: vec![MirOperand::Local(iter_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
            }
        } else if var_ty == TyKind::Float64 {
            let raw = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                raw,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::RuntimeCall {
                    func: "talqor_float_cast".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                        MirOperand::Local(raw),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Float64,
                },
            ));
        } else if var_ty.is_pointer() {
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(var_ty.tag()),
                        MirOperand::Local(var_local),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
        } else if var_ty == TyKind::Bool {
            let raw = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                raw,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::BinaryOp(
                    BinaryOp::Ne,
                    MirOperand::Local(raw),
                    MirOperand::ConstInt(0),
                    TyKind::Bool,
                ),
            ));
        } else {
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::RuntimeCall {
                    func: "talqor_iter_next_data".to_string(),
                    args: vec![MirOperand::Local(iter_local)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
        }

        self.loop_stack.push((cond_block, exit_block));
        self.lower_stmts(body);
        self.loop_stack.pop();
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));
        }

        self.named_locals = saved_locals;
        self.current_block = exit_block;
        if var_ty.is_pointer() {
            let rel_dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                rel_dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_release".to_string(),
                    args: vec![
                        MirOperand::ConstInt(var_ty.tag()),
                        MirOperand::Local(var_local),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
            self.emit(MirStmt::Assign(
                var_local,
                MirRValue::Use(MirOperand::ConstInt(0)),
            ));
        }
    }

    fn lower_for_range(
        &mut self,
        var: &str,
        var_ty: TyKind,
        start: &HirExpr,
        stop: &HirExpr,
        step: &HirExpr,
        body: &[HirStmt],
    ) {
        if start.ty() != TyKind::Int64 || stop.ty() != TyKind::Int64 || step.ty() != TyKind::Int64 {
            let iterable = HirExpr::RangeCall {
                start: Box::new(start.clone()),
                stop: Box::new(stop.clone()),
                step: Box::new(step.clone()),
            };
            self.lower_for(var, var_ty, &iterable, TyKind::Iterator, body);
            return;
        }

        let start_val = self.lower_expr(start);
        let stop_val = self.lower_expr(stop);
        // Integer literals (including a negated literal) have no evaluation
        // side effects, so their direction can be selected while building the
        // CFG.  Keeping the step as a constant operand also makes the counted
        // loop directly visible to structural induction analysis at O0.
        let constant_step = hir_const_int(step).filter(|step| *step != 0);
        let step_val = constant_step
            .map(MirOperand::ConstInt)
            .unwrap_or_else(|| self.lower_expr(step));

        let saved_locals = self.named_locals.clone();
        let index_local = self.new_local(format!("{}_index", var), TyKind::Int64);
        let stop_local = self.new_local(format!("{}_stop", var), TyKind::Int64);
        let var_local = self.new_local(var.to_string(), TyKind::Int64);
        self.named_locals.insert(var.to_string(), var_local);

        self.emit(MirStmt::Assign(index_local, MirRValue::Use(start_val)));
        self.emit(MirStmt::Assign(stop_local, MirRValue::Use(stop_val)));

        if let Some(step) = constant_step {
            self.lower_constant_step_range(index_local, stop_local, var_local, step, body);
            self.named_locals = saved_locals;
            return;
        }

        let step_local = self.new_local(format!("{}_step", var), TyKind::Int64);
        self.emit(MirStmt::Assign(step_local, MirRValue::Use(step_val)));

        let direction_block = self.new_block();
        let reverse_check_block = self.new_block();
        let forward_cond_block = self.new_block();
        let reverse_cond_block = self.new_block();
        let body_block = self.new_block();
        let latch_block = self.new_block();
        let exit_block = self.new_block();

        self.set_terminator(self.current_block, MirTerminator::Goto(direction_block));

        self.current_block = direction_block;
        let step_positive = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            step_positive,
            MirRValue::BinaryOp(
                BinaryOp::Gt,
                MirOperand::Local(step_local),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(step_positive),
                then_block: forward_cond_block,
                else_block: reverse_check_block,
            },
        );

        self.current_block = reverse_check_block;
        let step_negative = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            step_negative,
            MirRValue::BinaryOp(
                BinaryOp::Lt,
                MirOperand::Local(step_local),
                MirOperand::ConstInt(0),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(step_negative),
                then_block: reverse_cond_block,
                else_block: exit_block,
            },
        );

        self.current_block = forward_cond_block;
        let forward_cond = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            forward_cond,
            MirRValue::BinaryOp(
                BinaryOp::Lt,
                MirOperand::Local(index_local),
                MirOperand::Local(stop_local),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(forward_cond),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.current_block = reverse_cond_block;
        let reverse_cond = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            reverse_cond,
            MirRValue::BinaryOp(
                BinaryOp::Gt,
                MirOperand::Local(index_local),
                MirOperand::Local(stop_local),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(reverse_cond),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.current_block = body_block;
        self.emit(MirStmt::Assign(
            var_local,
            MirRValue::Use(MirOperand::Local(index_local)),
        ));
        self.loop_stack.push((latch_block, exit_block));
        self.lower_stmts(body);
        self.loop_stack.pop();
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(latch_block));
        }

        self.current_block = latch_block;
        let next_index = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            next_index,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(index_local),
                MirOperand::Local(step_local),
                TyKind::Int64,
            ),
        ));
        self.emit(MirStmt::Assign(
            index_local,
            MirRValue::Use(MirOperand::Local(next_index)),
        ));
        self.set_terminator(self.current_block, MirTerminator::Goto(direction_block));

        self.named_locals = saved_locals;
        self.current_block = exit_block;
    }

    /// Lower a range whose non-zero step direction is known without routing
    /// each iteration through the generic positive/negative direction split.
    fn lower_constant_step_range(
        &mut self,
        index_local: LocalId,
        stop_local: LocalId,
        var_local: LocalId,
        step: i64,
        body: &[HirStmt],
    ) {
        debug_assert_ne!(step, 0);

        let cond_block = self.new_block();
        let body_block = self.new_block();
        let latch_block = self.new_block();
        let exit_block = self.new_block();

        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

        self.current_block = cond_block;
        let cond = self.new_temp(TyKind::Bool);
        let compare = if step > 0 { BinaryOp::Lt } else { BinaryOp::Gt };
        self.emit(MirStmt::Assign(
            cond,
            MirRValue::BinaryOp(
                compare,
                MirOperand::Local(index_local),
                MirOperand::Local(stop_local),
                TyKind::Bool,
            ),
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(cond),
                then_block: body_block,
                else_block: exit_block,
            },
        );

        self.current_block = body_block;
        self.emit(MirStmt::Assign(
            var_local,
            MirRValue::Use(MirOperand::Local(index_local)),
        ));
        self.loop_stack.push((latch_block, exit_block));
        self.lower_stmts(body);
        self.loop_stack.pop();
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(latch_block));
        }

        self.current_block = latch_block;
        let next_index = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            next_index,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(index_local),
                MirOperand::ConstInt(step),
                TyKind::Int64,
            ),
        ));
        self.emit(MirStmt::Assign(
            index_local,
            MirRValue::Use(MirOperand::Local(next_index)),
        ));
        self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

        self.current_block = exit_block;
    }

    fn lower_print(&mut self, args: &[HirExpr]) {
        let tmp = self.new_temp(TyKind::Int64);
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_write_space".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Void,
                    },
                ));
            }

            // Special case: IndexGet on untyped/scalar-nullable list, tuple, or dict returns tagged data — use write_tagged
            if let HirExpr::IndexGet {
                object,
                index,
                obj_ty,
                ..
            } = arg
            {
                let use_tagged_print = match obj_ty {
                    TyKind::List(elem) => **elem == TyKind::Any || is_scalar_nullable(elem),
                    TyKind::Tuple | TyKind::Dict => true,
                    _ => false,
                };
                if use_tagged_print {
                    let obj = self.lower_expr(object);
                    let raw_idx = self.lower_expr(index);
                    let idx = if *obj_ty == TyKind::Dict {
                        self.ensure_string_expr(raw_idx, index)
                    } else {
                        raw_idx
                    };
                    let (get_tag_fn, get_data_fn) = match obj_ty {
                        TyKind::List(_) => ("talqor_list_get_tag", "talqor_list_get_data"),
                        TyKind::Tuple => ("talqor_tuple_get_tag", "talqor_tuple_get_data"),
                        TyKind::Dict => ("talqor_dict_get_tag", "talqor_dict_get_data"),
                        _ => unreachable!(),
                    };
                    let tag_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: get_tag_fn.to_string(),
                            args: vec![obj.clone(), idx.clone()],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let data_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        data_tmp,
                        MirRValue::RuntimeCall {
                            func: get_data_fn.to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_tagged".to_string(),
                            args: vec![MirOperand::Local(tag_tmp), MirOperand::Local(data_tmp)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    continue;
                }
            }

            let val = self.lower_expr(arg);
            if let Some(tag_local) = self.dynamic_tag_for_operand(&val) {
                let packed = if self.operand_ty(&val) == TyKind::Float64 {
                    self.pack_float64_to_i64_bits(val)
                } else if self.operand_ty(&val) == TyKind::Bool {
                    self.ensure_i64_from_bool(val)
                } else {
                    val
                };
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_write_tagged".to_string(),
                        args: vec![MirOperand::Local(tag_local), packed],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                continue;
            }
            let arg_ty = arg.ty();
            if arg_ty == TyKind::None {
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_write_tagged".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_NONE),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                continue;
            }
            let write_func = match arg_ty.non_null() {
                TyKind::Int64 => "talqor_write_int",
                TyKind::Float64 if !arg_ty.is_nullable() => "talqor_write_float",
                TyKind::Bool => "talqor_write_bool",
                TyKind::String => "talqor_write_str",
                TyKind::List(_) => "talqor_write_list",
                TyKind::Tuple => "talqor_write_tuple",
                TyKind::Dict => "talqor_write_dict",
                TyKind::Vector => "talqor_write_vec",
                TyKind::Tensor => "talqor_write_tensor",
                TyKind::Object | TyKind::Class(_) => "talqor_write_obj",
                _ => "talqor_write_int",
            };
            let at = match &arg_ty {
                TyKind::Float64 => TyKind::Float64,
                _ => TyKind::Int64,
            };
            self.emit(MirStmt::Assign(
                tmp,
                MirRValue::RuntimeCall {
                    func: write_func.to_string(),
                    args: vec![val],
                    arg_types: vec![at],
                    ret_ty: TyKind::Void,
                },
            ));
        }
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: "talqor_write_newline".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn lower_try(
        &mut self,
        body: &[HirStmt],
        except_var: &Option<String>,
        except_body: &[HirStmt],
        finally_body: &[HirStmt],
    ) {
        let except_block = self.new_block();
        let finally_block = self.new_block();
        let merge_block = self.new_block();

        // Clear any pending exception
        let tmp = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: "talqor_clear_exception".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));

        // Set exception handler for try body
        let old_in_try = self.in_try;
        let old_except = self.except_block;
        self.in_try = true;
        self.except_block = Some(except_block);

        // Lower each statement in the try body, checking for exceptions after each
        let saved_try_locals = self.named_locals.clone();
        for stmt in body {
            self.lower_stmt(stmt);
            // After each statement, check if an exception was raised
            if !self.block_terminated(self.current_block) {
                let has_exc = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    has_exc,
                    MirRValue::RuntimeCall {
                        func: "talqor_has_exception".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let next_block = self.new_block();
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(has_exc),
                        then_block: except_block,
                        else_block: next_block,
                    },
                );
                self.current_block = next_block;
            }
        }
        self.named_locals = saved_try_locals;

        self.in_try = old_in_try;
        self.except_block = old_except;

        // Normal flow: no exception, go to finally
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(finally_block));
        }

        // Except block
        self.current_block = except_block;
        let saved_except_locals = self.named_locals.clone();
        if let Some(var_name) = except_var {
            let exc_local = self.new_local(var_name.clone(), TyKind::String);
            self.named_locals.insert(var_name.clone(), exc_local);
            self.emit(MirStmt::Assign(
                exc_local,
                MirRValue::RuntimeCall {
                    func: "talqor_get_exception".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            ));
        }
        // Clear exception after catching
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: "talqor_clear_exception".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        self.lower_stmts(except_body);
        self.named_locals = saved_except_locals;
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(finally_block));
        }

        // Finally block
        self.current_block = finally_block;
        self.lower_scoped_stmts(finally_body);
        if !self.block_terminated(self.current_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
        }

        self.current_block = merge_block;
    }

    fn lower_raise(&mut self, expr: &HirExpr) {
        let val = self.lower_expr(expr);
        let tmp = self.new_temp(TyKind::Int64);
        // If the expression is a string literal, it's already a heap string from lower_expr
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: "talqor_raise".to_string(),
                args: vec![val],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));

        // After raise, check if we're in a try block
        if let (true, Some(except_block)) = (self.in_try, self.except_block) {
            self.set_terminator(self.current_block, MirTerminator::Goto(except_block));
        } else if self.current_return_ty == TyKind::Void {
            self.set_terminator(self.current_block, MirTerminator::ReturnVoid);
        } else {
            // Outside try: return from function with default value matching exact return type
            let default_val = if let Some((sentinel, _)) =
                scalar_nullable_none_sentinel(&self.current_return_ty)
            {
                MirOperand::ConstInt(sentinel)
            } else {
                match self.current_return_ty.clone() {
                    TyKind::Int64 => MirOperand::ConstInt(0),
                    TyKind::Float64 => MirOperand::ConstFloat(0.0),
                    TyKind::Bool => MirOperand::ConstBool(false),
                    ret_ty => MirOperand::Local(self.new_temp(ret_ty)),
                }
            };
            self.set_terminator(self.current_block, MirTerminator::Return(default_val));
        }
    }

    // -- Expression lowering --

    fn lower_expr(&mut self, expr: &HirExpr) -> MirOperand {
        match expr {
            HirExpr::IntLit(v) => MirOperand::ConstInt(*v),
            HirExpr::FloatLit(v) => MirOperand::ConstFloat(*v),
            HirExpr::BoolLit(v) => MirOperand::ConstBool(*v),
            HirExpr::NoneLit => MirOperand::ConstInt(0),
            HirExpr::StringLit(s) => {
                let tmp = self.new_temp(TyKind::String);
                self.emit(MirStmt::Assign(tmp, MirRValue::StringLit(s.clone())));
                MirOperand::Local(tmp)
            }
            HirExpr::Var { name, ty } => {
                if let Some(&local) = self.named_locals.get(name) {
                    let local_op = MirOperand::Local(local);
                    let stored_ty = self.locals[local as usize].ty.clone();
                    if *ty == TyKind::Float64 && stored_ty != TyKind::Float64 {
                        self.ensure_float64(local_op, expr)
                    } else if *ty == TyKind::Bool && stored_ty != TyKind::Bool {
                        let btmp = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            btmp,
                            MirRValue::BinaryOp(
                                BinaryOp::Ne,
                                local_op,
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));
                        MirOperand::Local(btmp)
                    } else if *ty == TyKind::Int64 && is_scalar_nullable(&stored_ty) {
                        let itmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(itmp, MirRValue::Use(local_op)));
                        MirOperand::Local(itmp)
                    } else {
                        local_op
                    }
                } else {
                    MirOperand::ConstInt(0)
                }
            }
            HirExpr::SelfExpr(_) => {
                if let Some(&local) = self.named_locals.get("self") {
                    MirOperand::Local(local)
                } else {
                    MirOperand::ConstInt(0)
                }
            }
            HirExpr::Binary {
                op,
                left,
                right,
                ty,
            } => {
                // String concatenation
                if *ty == TyKind::String && *op == BinaryOp::Add {
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    // If either side is not a string, convert first
                    let l = self.ensure_string_expr(l, left);
                    let r = self.ensure_string_expr(r, right);
                    let tmp = self.new_temp(TyKind::String);
                    self.emit(MirStmt::Assign(tmp, MirRValue::StrConcat(l, r)));
                    return MirOperand::Local(tmp);
                }
                // Null equality (`x == none` / `x != none`)
                if (*op == BinaryOp::Eq || *op == BinaryOp::Ne)
                    && (left.ty() == TyKind::None || right.ty() == TyKind::None)
                {
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    let tmp = self.new_temp(TyKind::Bool);
                    if right.ty() == TyKind::None {
                        if let Some(tag_local) = self.dynamic_tag_for_operand(&l) {
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::BinaryOp(
                                    *op,
                                    MirOperand::Local(tag_local),
                                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                    TyKind::Bool,
                                ),
                            ));
                            return MirOperand::Local(tmp);
                        }
                    } else if left.ty() == TyKind::None {
                        if let Some(tag_local) = self.dynamic_tag_for_operand(&r) {
                            self.emit(MirStmt::Assign(
                                tmp,
                                MirRValue::BinaryOp(
                                    *op,
                                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                    MirOperand::Local(tag_local),
                                    TyKind::Bool,
                                ),
                            ));
                            return MirOperand::Local(tmp);
                        }
                    }
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::BinaryOp(*op, l, r, TyKind::Bool),
                    ));
                    return MirOperand::Local(tmp);
                }
                // String equality (including `String` compared with `Any` or `str?`)
                if (*op == BinaryOp::Eq || *op == BinaryOp::Ne)
                    && (*left.ty().non_null() == TyKind::String
                        || *right.ty().non_null() == TyKind::String)
                {
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    let l = self.ensure_string_expr(l, left);
                    let r = self.ensure_string_expr(r, right);
                    let tmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_str_eq".to_string(),
                            args: vec![l, r],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    if *op == BinaryOp::Ne {
                        // Negate
                        let neg = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            neg,
                            MirRValue::UnaryOp(UnaryOp::Not, MirOperand::Local(tmp), TyKind::Bool),
                        ));
                        return MirOperand::Local(neg);
                    }
                    return MirOperand::Local(tmp);
                }
                // Scalar-nullable float equality against non-null numeric (`opt_f == 1.5`, `opt_f != 0.0`)
                if (*op == BinaryOp::Eq || *op == BinaryOp::Ne)
                    && ((left.ty() == TyKind::nullable(TyKind::Float64) && right.ty().is_numeric())
                        || (right.ty() == TyKind::nullable(TyKind::Float64)
                            && left.ty().is_numeric()))
                {
                    let raw_l = self.lower_expr(left);
                    let raw_r = self.lower_expr(right);
                    let lf = if left.ty() == TyKind::nullable(TyKind::Float64) {
                        let ftmp = self.new_temp(TyKind::Float64);
                        self.emit(MirStmt::Assign(
                            ftmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_float_cast".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                    raw_l,
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Float64,
                            },
                        ));
                        MirOperand::Local(ftmp)
                    } else {
                        self.ensure_float64(raw_l, left)
                    };
                    let rf = if right.ty() == TyKind::nullable(TyKind::Float64) {
                        let ftmp = self.new_temp(TyKind::Float64);
                        self.emit(MirStmt::Assign(
                            ftmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_float_cast".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                    raw_r,
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Float64,
                            },
                        ));
                        MirOperand::Local(ftmp)
                    } else {
                        self.ensure_float64(raw_r, right)
                    };
                    let tmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::BinaryOp(*op, lf, rf, TyKind::Bool),
                    ));
                    return MirOperand::Local(tmp);
                }
                // Scalar-nullable bool equality against non-null bool (`opt_b == true`, `opt_b != false`)
                if (*op == BinaryOp::Eq || *op == BinaryOp::Ne)
                    && ((left.ty() == TyKind::nullable(TyKind::Bool)
                        && right.ty() == TyKind::Bool)
                        || (right.ty() == TyKind::nullable(TyKind::Bool)
                            && left.ty() == TyKind::Bool))
                {
                    let raw_l = self.lower_expr(left);
                    let raw_r = self.lower_expr(right);
                    let li = if self.operand_ty(&raw_l) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw_l)
                    } else {
                        raw_l
                    };
                    let ri = if self.operand_ty(&raw_r) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw_r)
                    } else {
                        raw_r
                    };
                    let tmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::BinaryOp(*op, li, ri, TyKind::Bool),
                    ));
                    return MirOperand::Local(tmp);
                }
                // Power operator
                if *op == BinaryOp::Pow {
                    let l = self.lower_expr(left);
                    let r = self.lower_expr(right);
                    let tmp = self.new_temp(ty.clone());
                    if *ty == TyKind::Float64 {
                        self.emit(MirStmt::Assign(tmp, MirRValue::PowFloat(l, r)));
                    } else {
                        self.emit(MirStmt::Assign(tmp, MirRValue::PowInt(l, r)));
                    }
                    return MirOperand::Local(tmp);
                }

                // Short-circuit for && / ||
                if *op == BinaryOp::And || *op == BinaryOp::Or {
                    let result = self.new_temp(TyKind::Bool);
                    let l = self.lower_expr(left);
                    self.emit(MirStmt::Assign(result, MirRValue::Use(l)));
                    let rhs_block = self.new_block();
                    let merge_block = self.new_block();
                    if *op == BinaryOp::And {
                        // if l is false, skip rhs
                        self.set_terminator(
                            self.current_block,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(result),
                                then_block: rhs_block,
                                else_block: merge_block,
                            },
                        );
                    } else {
                        // if l is true, skip rhs
                        self.set_terminator(
                            self.current_block,
                            MirTerminator::Branch {
                                cond: MirOperand::Local(result),
                                then_block: merge_block,
                                else_block: rhs_block,
                            },
                        );
                    }
                    self.current_block = rhs_block;
                    let r = self.lower_expr(right);
                    self.emit(MirStmt::Assign(result, MirRValue::Use(r)));
                    self.set_terminator(self.current_block, MirTerminator::Goto(merge_block));
                    self.current_block = merge_block;
                    return MirOperand::Local(result);
                }

                let l = self.lower_expr(left);
                let r = self.lower_expr(right);
                let tmp = self.new_temp(ty.clone());
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::BinaryOp(*op, l, r, ty.clone()),
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::Unary { op, operand, ty } => {
                let val = self.lower_expr(operand);
                let tmp = self.new_temp(ty.clone());
                self.emit(MirStmt::Assign(tmp, MirRValue::UnaryOp(*op, val, ty.clone())));
                MirOperand::Local(tmp)
            }
            HirExpr::Call { func, args, ty } => {
                // Special internal calls
                if func == "__print_multi" {
                    // Multi-arg print
                    self.lower_print_from_args(args);
                    return MirOperand::ConstInt(0);
                }
                if func == "__iter_begin" {
                    let tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_begin".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }
                if func == "__iter_end" {
                    let tmp = self.new_temp(TyKind::Iterator);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_iter_end".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }

                let param_tys = self.func_sigs.get(func).cloned();
                let arg_vals: Vec<MirOperand> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        self.coerce_call_arg(a, param_tys.as_ref().and_then(|p| p.get(i)))
                    })
                    .collect();
                let tmp = self.new_temp(if *ty == TyKind::Void {
                    TyKind::Int64
                } else {
                    ty.clone()
                });
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::Call {
                        func: func.clone(),
                        args: arg_vals,
                        ret_ty: ty.clone(),
                    },
                ));
                self.reconstruct_scalar_nullable_tag(tmp, ty);
                MirOperand::Local(tmp)
            }
            HirExpr::PrintCall { arg, arg_ty } => {
                if let HirExpr::IndexGet {
                    object,
                    index,
                    obj_ty,
                    ..
                } = arg.as_ref()
                {
                    let use_tagged_print = match obj_ty {
                        TyKind::List(elem) => **elem == TyKind::Any || is_scalar_nullable(elem),
                        TyKind::Tuple | TyKind::Dict => true,
                        _ => false,
                    };
                    if use_tagged_print {
                        let obj = self.lower_expr(object);
                        let raw_idx = self.lower_expr(index);
                        let idx = if *obj_ty == TyKind::Dict {
                            self.ensure_string_expr(raw_idx, index)
                        } else {
                            raw_idx
                        };
                        let (get_tag_fn, get_data_fn) = match obj_ty {
                            TyKind::List(_) => ("talqor_list_get_tag", "talqor_list_get_data"),
                            TyKind::Tuple => ("talqor_tuple_get_tag", "talqor_tuple_get_data"),
                            TyKind::Dict => ("talqor_dict_get_tag", "talqor_dict_get_data"),
                            _ => unreachable!(),
                        };
                        let tag_tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            tag_tmp,
                            MirRValue::RuntimeCall {
                                func: get_tag_fn.to_string(),
                                args: vec![obj.clone(), idx.clone()],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        let data_tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            data_tmp,
                            MirRValue::RuntimeCall {
                                func: get_data_fn.to_string(),
                                args: vec![obj, idx],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        let tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_write_tagged".to_string(),
                                args: vec![
                                    MirOperand::Local(tag_tmp),
                                    MirOperand::Local(data_tmp),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_write_newline".to_string(),
                                args: vec![],
                                arg_types: vec![],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        return MirOperand::Local(tmp);
                    }
                }

                let val = self.lower_expr(arg);
                if let Some(tag_local) = self.dynamic_tag_for_operand(&val) {
                    let packed = if self.operand_ty(&val) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(val)
                    } else if self.operand_ty(&val) == TyKind::Bool {
                        self.ensure_i64_from_bool(val)
                    } else {
                        val
                    };
                    let tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_tagged".to_string(),
                            args: vec![MirOperand::Local(tag_local), packed],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_newline".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }
                if *arg_ty == TyKind::None {
                    let tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_tagged".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_NONE),
                                MirOperand::ConstInt(0),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_write_newline".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    return MirOperand::Local(tmp);
                }

                let tmp = self.new_temp(TyKind::Int64);
                let rvalue = match arg_ty.non_null() {
                    TyKind::Int64 => MirRValue::PrintInt(val),
                    TyKind::Float64 if !arg_ty.is_nullable() => MirRValue::PrintFloat(val),
                    TyKind::Bool => MirRValue::PrintBool(val),
                    TyKind::String => MirRValue::PrintStr(val),
                    TyKind::List(_)
                    | TyKind::Tuple
                    | TyKind::Dict
                    | TyKind::Vector
                    | TyKind::Tensor
                    | TyKind::Object
                    | TyKind::Class(_) => {
                        let write_func = match arg_ty.non_null() {
                            TyKind::List(_) => "talqor_write_list",
                            TyKind::Tuple => "talqor_write_tuple",
                            TyKind::Dict => "talqor_write_dict",
                            TyKind::Vector => "talqor_write_vec",
                            TyKind::Tensor => "talqor_write_tensor",
                            TyKind::Object | TyKind::Class(_) => "talqor_write_obj",
                            _ => unreachable!(),
                        };
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: write_func.to_string(),
                                args: vec![val],
                                arg_types: vec![TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                        MirRValue::RuntimeCall {
                            func: "talqor_write_newline".to_string(),
                            args: vec![],
                            arg_types: vec![],
                            ret_ty: TyKind::Void,
                        }
                    }
                    _ => MirRValue::PrintInt(val),
                };
                self.emit(MirStmt::Assign(tmp, rvalue));
                MirOperand::Local(tmp)
            }
            HirExpr::StrCall { arg, arg_ty } => {
                let val = self.lower_expr(arg);
                if self.dynamic_tag_for_operand(&val).is_some() {
                    return self.ensure_string_expr(val, arg);
                }
                let tmp = self.new_temp(TyKind::String);
                if *arg_ty == TyKind::String {
                    let dummy = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_arc_retain".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                val.clone(),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                let rvalue = match arg_ty {
                    TyKind::Int64 => MirRValue::StrFromInt(val),
                    TyKind::Float64 => MirRValue::StrFromFloat(val),
                    TyKind::String => MirRValue::Use(val),
                    _ => MirRValue::StrFromInt(val),
                };
                self.emit(MirStmt::Assign(tmp, rvalue));
                MirOperand::Local(tmp)
            }
            HirExpr::StrFromBoolCall { arg } => {
                let val = self.lower_expr(arg);
                let tmp = self.new_temp(TyKind::String);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_from_bool".to_string(),
                        args: vec![val],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            // -- Phase 2 expressions --
            HirExpr::NewObject {
                class_name,
                class_id,
                is_structure,
                num_fields,
                args,
                has_init,
            } => self.lower_new_object(
                class_name,
                *class_id,
                *is_structure,
                *num_fields,
                args,
                *has_init,
            ),
            HirExpr::FieldGet {
                object,
                field_idx,
                field_ty,
            } => {
                let obj = self.lower_expr(object);
                let idx = MirOperand::ConstInt(*field_idx as i64);
                if *field_ty == TyKind::Float64 {
                    let tmp = self.new_temp(TyKind::Float64);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get_f64".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ));
                    MirOperand::Local(tmp)
                } else if is_scalar_nullable(field_ty) {
                    let tag_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get_tag".to_string(),
                            args: vec![obj.clone(), idx.clone()],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let raw_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let dst = self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, field_ty);
                    MirOperand::Local(dst)
                } else if *field_ty == TyKind::Any {
                    let tag_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        tag_tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get_tag".to_string(),
                            args: vec![obj.clone(), idx.clone()],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let tmp = self.new_temp(TyKind::Any);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.tagged_locals.insert(tmp, tag_tmp);
                    MirOperand::Local(tmp)
                } else {
                    let tmp = self.new_temp(field_ty.clone());
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_obj_get".to_string(),
                            args: vec![obj, idx],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    MirOperand::Local(tmp)
                }
            }
            HirExpr::MethodCall {
                object,
                method_name,
                args,
                ty,
            } => {
                let obj = self.lower_expr(object);
                let param_tys = self.func_sigs.get(method_name).cloned();
                let mut all_args = vec![obj];
                for (i, a) in args.iter().enumerate() {
                    all_args.push(
                        self.coerce_call_arg(a, param_tys.as_ref().and_then(|p| p.get(i + 1))),
                    );
                }
                let tmp = self.new_temp(if *ty == TyKind::Void {
                    TyKind::Int64
                } else {
                    ty.clone()
                });
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::Call {
                        func: method_name.clone(),
                        args: all_args,
                        ret_ty: ty.clone(),
                    },
                ));
                self.reconstruct_scalar_nullable_tag(tmp, ty);
                MirOperand::Local(tmp)
            }
            HirExpr::StaticCall {
                method_name,
                args,
                ty,
            } => {
                let param_tys = self.func_sigs.get(method_name).cloned();
                let arg_vals: Vec<MirOperand> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        self.coerce_call_arg(a, param_tys.as_ref().and_then(|p| p.get(i)))
                    })
                    .collect();
                let tmp = self.new_temp(if *ty == TyKind::Void {
                    TyKind::Int64
                } else {
                    ty.clone()
                });
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::Call {
                        func: method_name.clone(),
                        args: arg_vals,
                        ret_ty: ty.clone(),
                    },
                ));
                self.reconstruct_scalar_nullable_tag(tmp, ty);
                MirOperand::Local(tmp)
            }
            HirExpr::ListLit { elements, elem_ty } => {
                let tmp = self.new_temp(TyKind::list_of(elem_ty.clone()));
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_with_capacity".to_string(),
                        args: vec![MirOperand::ConstInt(elements.len() as i64)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                for elem in elements {
                    let item_ty = elem.ty();
                    let val = self.lower_expr(elem);
                    if *elem_ty == TyKind::Float64 {
                        let fval = self.ensure_float64(val, elem);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_push_f64".to_string(),
                                args: vec![MirOperand::Local(tmp), fval],
                                arg_types: vec![TyKind::Int64, TyKind::Float64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else if is_scalar_nullable(elem_ty) {
                        let (coerced_val, tag) =
                            self.coerce_scalar_nullable_value(val, elem, elem_ty);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_push".to_string(),
                                args: vec![MirOperand::Local(tmp), tag, coerced_val],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else if item_ty == TyKind::Float64
                        && self.dynamic_tag_for_operand(&val).is_none()
                        && self.operand_ty(&val) == TyKind::Float64
                    {
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_push_f64".to_string(),
                                args: vec![MirOperand::Local(tmp), val],
                                arg_types: vec![TyKind::Int64, TyKind::Float64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let tag = self.value_tag_operand(&val, elem);
                        let packed_val = if self.operand_ty(&val) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(val)
                        } else {
                            val
                        };
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_push".to_string(),
                                args: vec![MirOperand::Local(tmp), tag, packed_val],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                }
                MirOperand::Local(tmp)
            }
            HirExpr::ListFill {
                value,
                count,
                elem_ty,
            } => {
                // Evaluate `value` and `count` strictly ONCE before the fill loop.
                // Per ADR 0012 §4 and semantics.md §12.2.2, `count < 0` at runtime
                // raises an invalid negative list length exception rather than
                // silently returning an empty list.
                // Note on ARC ownership: `val_op` is lowered via `lower_expr` (NOT
                // `prepare_owned_value` / moved), while `runtime::talqor_list_push`
                // (`runtime.rs:673`) calls `talqor_arc_retain(tag, data)` on every
                // pushed slot. Thus a fresh temp `val_op` starts at refcount 1, gains
                // `n` retains across `n` iterations, and is released once by function-
                // exit ARC cleanup (`1 + n - 1 = n`, or `1 + 0 - 1 = 0` when `n == 0`,
                // or released once on the exception path when `n < 0`).
                let val_ty = value.ty();
                let raw_val_op = self.lower_expr(value);
                let push_as_f64 = *elem_ty == TyKind::Float64
                    || (*elem_ty == TyKind::Any
                        && val_ty == TyKind::Float64
                        && self.dynamic_tag_for_operand(&raw_val_op).is_none()
                        && self.operand_ty(&raw_val_op) == TyKind::Float64);
                let (val_op, precomputed_tag) = if push_as_f64 {
                    (self.ensure_float64(raw_val_op, value), None)
                } else if is_scalar_nullable(elem_ty) {
                    let (coerced, tag) =
                        self.coerce_scalar_nullable_value(raw_val_op, value, elem_ty);
                    (coerced, Some(tag))
                } else {
                    let tag = self.value_tag_operand(&raw_val_op, value);
                    let packed = if self.operand_ty(&raw_val_op) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(raw_val_op)
                    } else {
                        raw_val_op
                    };
                    (packed, Some(tag))
                };
                let count_op = self.lower_expr(count);

                let stop_local = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(stop_local, MirRValue::Use(count_op)));

                let is_neg = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    is_neg,
                    MirRValue::BinaryOp(
                        BinaryOp::Lt,
                        MirOperand::Local(stop_local),
                        MirOperand::ConstInt(0),
                        TyKind::Bool,
                    ),
                ));

                let neg_err_block = self.new_block();
                let alloc_block = self.new_block();
                let cond_block = self.new_block();
                let body_block = self.new_block();
                let exit_block = self.new_block();
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(is_neg),
                        then_block: neg_err_block,
                        else_block: alloc_block,
                    },
                );

                self.current_block = neg_err_block;
                self.lower_raise(&HirExpr::StringLit(
                    "list repeat count cannot be negative".to_string(),
                ));

                self.current_block = alloc_block;
                let list_tmp = self.new_temp(TyKind::list_of(elem_ty.clone()));
                self.emit(MirStmt::Assign(
                    list_tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_with_capacity".to_string(),
                        args: vec![MirOperand::Local(stop_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));

                let idx_local = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    idx_local,
                    MirRValue::Use(MirOperand::ConstInt(0)),
                ));
                self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

                self.current_block = cond_block;
                let cmp = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    cmp,
                    MirRValue::BinaryOp(
                        BinaryOp::Lt,
                        MirOperand::Local(idx_local),
                        MirOperand::Local(stop_local),
                        TyKind::Bool,
                    ),
                ));
                self.set_terminator(
                    self.current_block,
                    MirTerminator::Branch {
                        cond: MirOperand::Local(cmp),
                        then_block: body_block,
                        else_block: exit_block,
                    },
                );

                self.current_block = body_block;
                let dummy = self.new_temp(TyKind::Int64);
                if push_as_f64 {
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_list_push_f64".to_string(),
                            args: vec![MirOperand::Local(list_tmp), val_op],
                            arg_types: vec![TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else {
                    let tag = precomputed_tag
                        .unwrap_or_else(|| self.value_tag_operand(&val_op, value));
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_list_push".to_string(),
                            args: vec![MirOperand::Local(list_tmp), tag, val_op],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                let next_idx = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    next_idx,
                    MirRValue::BinaryOp(
                        BinaryOp::Add,
                        MirOperand::Local(idx_local),
                        MirOperand::ConstInt(1),
                        TyKind::Int64,
                    ),
                ));
                self.emit(MirStmt::Assign(
                    idx_local,
                    MirRValue::Use(MirOperand::Local(next_idx)),
                ));
                self.set_terminator(self.current_block, MirTerminator::Goto(cond_block));

                self.current_block = exit_block;
                MirOperand::Local(list_tmp)
            }
            HirExpr::TupleLit { elements } => {
                let size = elements.len() as i64;
                let tmp = self.new_temp(TyKind::Tuple);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_tuple_new".to_string(),
                        args: vec![MirOperand::ConstInt(size)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                for (i, elem) in elements.iter().enumerate() {
                    let elem_ty = elem.ty();
                    let val = self.lower_expr(elem);
                    if elem_ty == TyKind::Float64
                        && self.dynamic_tag_for_operand(&val).is_none()
                        && self.operand_ty(&val) == TyKind::Float64
                    {
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_tuple_set_f64".to_string(),
                                args: vec![
                                    MirOperand::Local(tmp),
                                    MirOperand::ConstInt(i as i64),
                                    val,
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let tag = self.value_tag_operand(&val, elem);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_tuple_set".to_string(),
                                args: vec![
                                    MirOperand::Local(tmp),
                                    MirOperand::ConstInt(i as i64),
                                    tag,
                                    val,
                                ],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                }
                MirOperand::Local(tmp)
            }
            HirExpr::DictLit { keys, values } => {
                let tmp = self.new_temp(TyKind::Dict);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_dict_new".to_string(),
                        args: vec![],
                        arg_types: vec![],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                for (key, value) in keys.iter().zip(values.iter()) {
                    let raw_k = self.lower_expr(key);
                    let k = self.ensure_string_expr(raw_k, key);
                    let v_ty = value.ty();
                    let v = self.lower_expr(value);
                    if v_ty == TyKind::Float64
                        && self.dynamic_tag_for_operand(&v).is_none()
                        && self.operand_ty(&v) == TyKind::Float64
                    {
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_dict_set_f64".to_string(),
                                args: vec![MirOperand::Local(tmp), k, v],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let tag = self.value_tag_operand(&v, value);
                        self.emit(MirStmt::Assign(
                            dummy,
                            MirRValue::RuntimeCall {
                                func: "talqor_dict_set".to_string(),
                                args: vec![MirOperand::Local(tmp), k, tag, v],
                                arg_types: vec![
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                    TyKind::Int64,
                                ],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                }
                MirOperand::Local(tmp)
            }
            HirExpr::VectorLit { elements } => {
                let tmp = self.new_temp(TyKind::Vector);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_vec_with_capacity".to_string(),
                        args: vec![MirOperand::ConstInt(elements.len() as i64)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                for elem in elements {
                    let raw_val = self.lower_expr(elem);
                    let val = self.ensure_float64(raw_val, elem);
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_vec_push".to_string(),
                            args: vec![MirOperand::Local(tmp), val],
                            arg_types: vec![TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                MirOperand::Local(tmp)
            }
            HirExpr::IndexGet {
                object,
                index,
                obj_ty,
                ret_ty,
            } => {
                let obj = self.lower_expr(object);
                let idx = self.lower_expr(index);
                match obj_ty {
                    TyKind::List(elem_ty) => {
                        if **elem_ty == TyKind::Float64 || *ret_ty == TyKind::Float64 {
                            let dst = self.new_temp(TyKind::Float64);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data_f64".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else if is_scalar_nullable(ret_ty) {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_tag".to_string(),
                                    args: vec![obj.clone(), idx.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let raw_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                raw_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst =
                                self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, ret_ty);
                            MirOperand::Local(dst)
                        } else if *ret_ty == TyKind::Any {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_tag".to_string(),
                                    args: vec![obj.clone(), idx.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst = self.new_temp(TyKind::Any);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            self.tagged_locals.insert(dst, tag_tmp);
                            MirOperand::Local(dst)
                        } else {
                            let dst = self.new_temp(ret_ty.clone());
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_list_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        }
                    }
                    TyKind::Tuple => {
                        if *ret_ty == TyKind::Float64 {
                            let dst = self.new_temp(TyKind::Float64);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data_f64".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else if is_scalar_nullable(ret_ty) {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_tag".to_string(),
                                    args: vec![obj.clone(), idx.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let raw_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                raw_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst =
                                self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, ret_ty);
                            MirOperand::Local(dst)
                        } else if *ret_ty == TyKind::Any {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_tag".to_string(),
                                    args: vec![obj.clone(), idx.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst = self.new_temp(TyKind::Any);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            self.tagged_locals.insert(dst, tag_tmp);
                            MirOperand::Local(dst)
                        } else {
                            let dst = self.new_temp(ret_ty.clone());
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_tuple_get_data".to_string(),
                                    args: vec![obj, idx],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        }
                    }
                    TyKind::Dict => {
                        let key = self.ensure_string_expr(idx, index);
                        if *ret_ty == TyKind::Float64 {
                            let dst = self.new_temp(TyKind::Float64);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data_f64".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Float64,
                                },
                            ));
                            MirOperand::Local(dst)
                        } else if is_scalar_nullable(ret_ty) {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_tag".to_string(),
                                    args: vec![obj.clone(), key.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let raw_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                raw_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst =
                                self.normalize_scalar_nullable_from_tag(raw_tmp, tag_tmp, ret_ty);
                            MirOperand::Local(dst)
                        } else if *ret_ty == TyKind::Any {
                            let tag_tmp = self.new_temp(TyKind::Int64);
                            self.emit(MirStmt::Assign(
                                tag_tmp,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_tag".to_string(),
                                    args: vec![obj.clone(), key.clone()],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            let dst = self.new_temp(TyKind::Any);
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            self.tagged_locals.insert(dst, tag_tmp);
                            MirOperand::Local(dst)
                        } else {
                            let dst = self.new_temp(ret_ty.clone());
                            self.emit(MirStmt::Assign(
                                dst,
                                MirRValue::RuntimeCall {
                                    func: "talqor_dict_get_data".to_string(),
                                    args: vec![obj, key],
                                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                                    ret_ty: TyKind::Int64,
                                },
                            ));
                            MirOperand::Local(dst)
                        }
                    }
                    TyKind::Vector => {
                        let ftmp = self.new_temp(TyKind::Float64);
                        self.emit(MirStmt::Assign(
                            ftmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_vec_get".to_string(),
                                args: vec![obj, idx],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Float64,
                            },
                        ));
                        MirOperand::Local(ftmp)
                    }
                    _ => {
                        let dst = self.new_temp(ret_ty.clone());
                        self.emit(MirStmt::Assign(
                            dst,
                            MirRValue::RuntimeCall {
                                func: "talqor_list_get_data".to_string(),
                                args: vec![obj, idx],
                                arg_types: vec![TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Int64,
                            },
                        ));
                        MirOperand::Local(dst)
                    }
                }
            }
            HirExpr::SliceGet {
                object,
                start,
                end,
                obj_ty,
            } => {
                let obj = self.lower_expr(object);
                let s = self.lower_expr(start);
                let e = self.lower_expr(end);
                let res_ty = if obj_ty.is_list() {
                    obj_ty.clone()
                } else {
                    TyKind::untyped_list()
                };
                let tmp = self.new_temp(res_ty);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_slice".to_string(),
                        args: vec![obj, s, e],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::ClosureCreate {
                func_name,
                captures,
            } => {
                let tmp = self.new_temp(TyKind::Closure);
                let func_addr = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    func_addr,
                    MirRValue::FuncAddr(func_name.clone()),
                ));
                let num_caps = captures.len() as i64;
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_closure_new".to_string(),
                        args: vec![MirOperand::Local(func_addr), MirOperand::ConstInt(num_caps)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                // Set captured values (with ARC tags so heap captures are properly retained/released)
                let dummy = self.new_temp(TyKind::Int64);
                for (i, (cap_name, cap_ty)) in captures.iter().enumerate() {
                    let raw_cap_val = if let Some(&local) = self.named_locals.get(cap_name) {
                        MirOperand::Local(local)
                    } else {
                        MirOperand::ConstInt(0)
                    };
                    let cap_tag =
                        if let Some(tag_local) = self.dynamic_tag_for_operand(&raw_cap_val) {
                            MirOperand::Local(tag_local)
                        } else {
                            MirOperand::ConstInt(cap_ty.tag())
                        };
                    let cap_val = if self.operand_ty(&raw_cap_val) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(raw_cap_val)
                    } else if self.operand_ty(&raw_cap_val) == TyKind::Bool {
                        self.ensure_i64_from_bool(raw_cap_val)
                    } else {
                        raw_cap_val
                    };
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env".to_string(),
                            args: vec![
                                MirOperand::Local(tmp),
                                MirOperand::ConstInt(i as i64),
                                cap_val,
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                    self.emit(MirStmt::Assign(
                        dummy,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_set_env_tag".to_string(),
                            args: vec![
                                MirOperand::Local(tmp),
                                MirOperand::ConstInt(i as i64),
                                cap_tag,
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                MirOperand::Local(tmp)
            }
            HirExpr::ClosureCall {
                closure,
                args,
                ret_ty,
            } => {
                let cls = self.lower_expr(closure);
                let arg_vals: Vec<MirOperand> = args.iter().map(|a| self.lower_expr(a)).collect();
                let arg_types: Vec<TyKind> = args.iter().map(|a| a.ty()).collect();
                let tmp = self.new_temp(if *ret_ty == TyKind::Void {
                    TyKind::Int64
                } else {
                    ret_ty.clone()
                });
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::ClosureCall {
                        closure: cls,
                        args: arg_vals,
                        arg_types,
                        ret_ty: ret_ty.clone(),
                    },
                ));
                self.reconstruct_scalar_nullable_tag(tmp, ret_ty);
                MirOperand::Local(tmp)
            }
            HirExpr::CaptureGet { idx, ty } => {
                // __env is the first param (local 0 in closure body)
                let env = if let Some(&local) = self.named_locals.get("__env") {
                    MirOperand::Local(local)
                } else {
                    MirOperand::ConstInt(0)
                };
                if *ty == TyKind::Float64 {
                    let raw = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_get_env".to_string(),
                            args: vec![env, MirOperand::ConstInt(*idx as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let ftmp = self.new_temp(TyKind::Float64);
                    self.emit(MirStmt::Assign(
                        ftmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_float_cast".to_string(),
                            args: vec![
                                MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                                MirOperand::Local(raw),
                            ],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Float64,
                        },
                    ));
                    MirOperand::Local(ftmp)
                } else if *ty == TyKind::Bool {
                    let raw = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(
                        raw,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_get_env".to_string(),
                            args: vec![env, MirOperand::ConstInt(*idx as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    let btmp = self.new_temp(TyKind::Bool);
                    self.emit(MirStmt::Assign(
                        btmp,
                        MirRValue::BinaryOp(
                            BinaryOp::Ne,
                            MirOperand::Local(raw),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        ),
                    ));
                    MirOperand::Local(btmp)
                } else {
                    let tmp = self.new_temp(ty.clone());
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_closure_get_env".to_string(),
                            args: vec![env, MirOperand::ConstInt(*idx as i64)],
                            arg_types: vec![TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Int64,
                        },
                    ));
                    self.reconstruct_scalar_nullable_tag(tmp, ty);
                    MirOperand::Local(tmp)
                }
            }
            HirExpr::LenCall { arg, arg_ty } => {
                let val = self.lower_expr(arg);
                let tag = MirOperand::ConstInt(arg_ty.tag());
                let tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_len".to_string(),
                        args: vec![tag, val],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::RangeCall { start, stop, step } => {
                let s = self.lower_expr(start);
                let e = self.lower_expr(stop);
                let st = self.lower_expr(step);
                let tmp = self.new_temp(TyKind::Iterator);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_range".to_string(),
                        args: vec![s, e, st],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::TypeOfCall { arg, arg_ty } => {
                let val = self.lower_expr(arg);
                let tag = if let Some(tag_local) = self.dynamic_tag_for_operand(&val) {
                    MirOperand::Local(tag_local)
                } else {
                    MirOperand::ConstInt(arg_ty.tag())
                };
                let tmp = self.new_temp(TyKind::String);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_type_of".to_string(),
                        args: vec![tag],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::IntCastCall { arg, arg_ty } => {
                let raw_val = self.lower_expr(arg);
                let tag = if let Some(tag_local) = self.dynamic_tag_for_operand(&raw_val) {
                    MirOperand::Local(tag_local)
                } else {
                    MirOperand::ConstInt(arg_ty.tag())
                };
                let val = if self.operand_ty(&raw_val) == TyKind::Float64 {
                    self.pack_float64_to_i64_bits(raw_val)
                } else {
                    raw_val
                };
                let tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_int_cast".to_string(),
                        args: vec![tag, val],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::FloatCastCall { arg, arg_ty } => {
                let raw_val = self.lower_expr(arg);
                if self.dynamic_tag_for_operand(&raw_val).is_none()
                    && self.operand_ty(&raw_val) == TyKind::Float64
                {
                    return raw_val;
                }
                let tag = if let Some(tag_local) = self.dynamic_tag_for_operand(&raw_val) {
                    MirOperand::Local(tag_local)
                } else {
                    MirOperand::ConstInt(arg_ty.tag())
                };
                let tmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_float_cast".to_string(),
                        args: vec![tag, raw_val],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            HirExpr::BitCast { expr: inner, ty } => {
                let inner_op = self.lower_expr(inner);
                if ty.is_float() {
                    if self.dynamic_tag_for_operand(&inner_op).is_none()
                        && self.operand_ty(&inner_op) == TyKind::Float64
                    {
                        inner_op
                    } else {
                        self.ensure_float64(inner_op, inner)
                    }
                } else if *ty == TyKind::Bool {
                    if self.operand_ty(&inner_op) == TyKind::Bool {
                        inner_op
                    } else {
                        let dst = self.new_temp(TyKind::Bool);
                        self.emit(MirStmt::Assign(
                            dst,
                            MirRValue::BinaryOp(
                                BinaryOp::Ne,
                                inner_op,
                                MirOperand::ConstInt(0),
                                TyKind::Bool,
                            ),
                        ));
                        MirOperand::Local(dst)
                    }
                } else if is_scalar_nullable(ty) {
                    let (coerced, tag_op) =
                        self.coerce_scalar_nullable_value(inner_op, inner, ty);
                    let dst = self.new_temp(ty.clone());
                    let tag_tmp = self.new_temp(TyKind::Int64);
                    self.emit(MirStmt::Assign(tag_tmp, MirRValue::Use(tag_op)));
                    self.tagged_locals.insert(dst, tag_tmp);
                    self.emit(MirStmt::Assign(dst, MirRValue::Use(coerced)));
                    MirOperand::Local(dst)
                } else if *ty == self.operand_ty(&inner_op) && *ty != TyKind::Any {
                    inner_op
                } else {
                    let tag_for_any = if *ty == TyKind::Any {
                        Some(self.value_tag_operand(&inner_op, inner))
                    } else {
                        None
                    };
                    let coerced = if self.operand_ty(&inner_op) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(inner_op)
                    } else if self.operand_ty(&inner_op) == TyKind::Bool {
                        self.ensure_i64_from_bool(inner_op)
                    } else {
                        inner_op
                    };
                    self.prepare_owned_value(&coerced, ty);
                    let dst = self.new_temp(ty.clone());
                    if let Some(tag_op) = tag_for_any {
                        let tag_tmp = self.new_temp(TyKind::Int64);
                        self.emit(MirStmt::Assign(tag_tmp, MirRValue::Use(tag_op)));
                        self.tagged_locals.insert(dst, tag_tmp);
                    }
                    self.emit(MirStmt::Assign(dst, MirRValue::Use(coerced)));
                    MirOperand::Local(dst)
                }
            }
            HirExpr::AppendCall {
                list,
                item,
                item_ty,
            } => {
                let list_val = self.lower_expr(list);
                let item_val = self.lower_expr(item);
                let tmp = self.new_temp(TyKind::Int64);
                let list_ty = list.ty();
                let is_float_list = matches!(
                    list_ty,
                    TyKind::List(ref elem_ty) if **elem_ty == TyKind::Float64
                );
                let is_any_list = matches!(
                    list_ty,
                    TyKind::List(ref elem_ty) if **elem_ty == TyKind::Any
                );
                if is_float_list
                    || (is_any_list
                        && *item_ty == TyKind::Float64
                        && self.dynamic_tag_for_operand(&item_val).is_none()
                        && self.operand_ty(&item_val) == TyKind::Float64)
                {
                    let fval = self.ensure_float64(item_val, item);
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_list_push_f64".to_string(),
                            args: vec![list_val, fval],
                            arg_types: vec![TyKind::Int64, TyKind::Float64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                } else if let TyKind::List(ref elem_ty) = list_ty {
                    if is_scalar_nullable(elem_ty) {
                        let (coerced_val, tag) =
                            self.coerce_scalar_nullable_value(item_val, item, elem_ty);
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_append".to_string(),
                                args: vec![list_val, tag, coerced_val],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    } else {
                        let tag = self.value_tag_operand(&item_val, item);
                        let packed = if self.operand_ty(&item_val) == TyKind::Float64 {
                            self.pack_float64_to_i64_bits(item_val)
                        } else {
                            item_val
                        };
                        self.emit(MirStmt::Assign(
                            tmp,
                            MirRValue::RuntimeCall {
                                func: "talqor_append".to_string(),
                                args: vec![list_val, tag, packed],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                                ret_ty: TyKind::Void,
                            },
                        ));
                    }
                } else {
                    let tag = self.value_tag_operand(&item_val, item);
                    let packed = if self.operand_ty(&item_val) == TyKind::Float64 {
                        self.pack_float64_to_i64_bits(item_val)
                    } else {
                        item_val
                    };
                    self.emit(MirStmt::Assign(
                        tmp,
                        MirRValue::RuntimeCall {
                            func: "talqor_append".to_string(),
                            args: vec![list_val, tag, packed],
                            arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                            ret_ty: TyKind::Void,
                        },
                    ));
                }
                MirOperand::Local(tmp)
            }
            HirExpr::RuntimeIntrinsic {
                func,
                args,
                arg_types,
                ret_ty,
            } => {
                let arg_vals: Vec<MirOperand> = args.iter().map(|a| self.lower_expr(a)).collect();
                let tmp = self.new_temp(if *ret_ty == TyKind::Void {
                    TyKind::Int64
                } else {
                    ret_ty.clone()
                });
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: func.clone(),
                        args: arg_vals,
                        arg_types: arg_types.clone(),
                        ret_ty: ret_ty.clone(),
                    },
                ));
                self.reconstruct_scalar_nullable_tag(tmp, ret_ty);
                MirOperand::Local(tmp)
            }
            HirExpr::Await { task, ret_ty } => self.lower_await(task, ret_ty.clone()),
            HirExpr::RunTask { task, ret_ty } => self.lower_run_task(task, ret_ty.clone()),
        }
    }

    /// Lower `run_task(task_expr)` from sync code (ADR 0003 §8): drive
    /// the task via the scheduler, then pull out its typed inner result.
    /// Emits:
    ///
    ///   t = <task_expr>
    ///   _ = talqor_task_run(t)                 // blocking drive
    ///   result = talqor_task_get_result_i64|_f64(t)
    ///
    /// The task temp lives as a normal MirLocal of TyKind::Task, so the
    /// function-exit ARC cleanup releases it.
    fn lower_run_task(&mut self, task_expr: &HirExpr, ret_ty: TyKind) -> MirOperand {
        let task_val = self.lower_expr(task_expr);
        // Copy into a named local so ARC cleanup sees it.
        let task_local = self.new_temp(TyKind::Task);
        self.emit(MirStmt::Assign(task_local, MirRValue::Use(task_val)));

        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_run".to_string(),
                args: vec![MirOperand::Local(task_local)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        match ret_ty {
            TyKind::Float64 => {
                let tmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_result_f64".to_string(),
                        args: vec![MirOperand::Local(task_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            TyKind::None | TyKind::Void => MirOperand::ConstInt(0),
            _ => {
                let tmp = self.new_temp(ret_ty.clone());
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_result_i64".to_string(),
                        args: vec![MirOperand::Local(task_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                self.reconstruct_scalar_nullable_tag(tmp, &ret_ty);
                MirOperand::Local(tmp)
            }
        }
    }

    /// Lower a statement-position `await expr` inside `f__resume` (ADR 0003
    /// §4). Emits the suspend + resume dance:
    ///
    ///   suspend:
    ///     child = <expr>
    ///     talqor_task_set_awaiting(self, child)
    ///     <spill all named locals>
    ///     talqor_task_set_state(self, S)
    ///     return TASK_PENDING
    ///   resume_S:          // target of state-dispatch when state == S
    ///     child = talqor_task_get_awaiting(self)
    ///     status = talqor_task_poll(child)
    ///     if status == PENDING goto pending_ret
    ///     if status == ERROR   goto error_ret
    ///     result = talqor_task_get_result_i64|_f64(child)
    ///     talqor_task_set_awaiting(self, 0)
    ///     <reload all named locals>
    ///     (fall through into the surrounding code with `result`)
    ///   pending_ret:
    ///     return TASK_PENDING
    ///   error_ret:
    ///     talqor_task_propagate_error(self)
    ///     return TASK_ERROR
    fn lower_await(&mut self, task_expr: &HirExpr, ret_ty: TyKind) -> MirOperand {
        if !self.is_async_resume {
            // HIR already emitted a diagnostic; just emit a zero as a
            // safe dummy value and evaluate the child for side effects.
            let _ = self.lower_expr(task_expr);
            return MirOperand::ConstInt(0);
        }
        let self_task = self
            .self_task_local
            .expect("async resume missing self_task");

        // 1. Evaluate the child task expression in the current block.
        //    Ownership of the resulting task is transferred to `self.awaiting`
        //    (set_awaiting does not retain), so mark the holding temp as moved
        //    to keep cleanup from double-releasing it on the PENDING return.
        let child_op = self.lower_expr(task_expr);
        self.mark_moved_if_pointer_temp(&child_op, &TyKind::Task);
        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_set_awaiting".to_string(),
                args: vec![MirOperand::Local(self_task), child_op],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));

        // 2. Spill every named local into task slots.
        self.emit_spill_all();

        // 3. Allocate a state ID and remember the resume block for the
        //    dispatch prelude.
        let state_id = self.next_await_state;
        self.next_await_state += 1;
        let resume_block = self.new_block();
        self.resume_points.push((state_id, resume_block));

        // 4. set_state(self, state_id); return TASK_PENDING
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_set_state".to_string(),
                args: vec![MirOperand::Local(self_task), MirOperand::ConstInt(state_id)],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        self.set_terminator(
            self.current_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_PENDING)),
        );

        // 5. Resume block: re-enter with state == state_id.
        self.current_block = resume_block;

        // Re-fetch the child task from task->awaiting. The child is owned by
        // `self.awaiting` and released via `set_awaiting(0)` once ready — this
        // local only borrows, so skip it in cleanup (no retain/release).
        let child_local = self.new_temp(TyKind::Task);
        self.moved_locals.insert(child_local);
        self.emit(MirStmt::Assign(
            child_local,
            MirRValue::RuntimeCall {
                func: "talqor_task_get_awaiting".to_string(),
                args: vec![MirOperand::Local(self_task)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Task,
            },
        ));

        // status = talqor_task_poll(child)
        let status_local = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            status_local,
            MirRValue::RuntimeCall {
                func: "talqor_task_poll".to_string(),
                args: vec![MirOperand::Local(child_local)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        // cmp_pending = (status == TASK_PENDING)
        let cmp_pending = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            cmp_pending,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(status_local),
                MirOperand::ConstInt(crate::runtime::TASK_PENDING),
                TyKind::Bool,
            ),
        ));

        let pending_block = self.new_block();
        let not_pending_block = self.new_block();
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(cmp_pending),
                then_block: pending_block,
                else_block: not_pending_block,
            },
        );

        // pending_block: return TASK_PENDING (state stays at S, re-enter next poll)
        self.current_block = pending_block;
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_note_await_pending".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        self.set_terminator(
            pending_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_PENDING)),
        );

        // not_pending_block: check for error vs ready
        self.current_block = not_pending_block;
        let cmp_error = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            cmp_error,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(status_local),
                MirOperand::ConstInt(crate::runtime::TASK_ERROR),
                TyKind::Bool,
            ),
        ));
        let error_block = self.new_block();
        let ready_block = self.new_block();
        self.set_terminator(
            self.current_block,
            MirTerminator::Branch {
                cond: MirOperand::Local(cmp_error),
                then_block: error_block,
                else_block: ready_block,
            },
        );

        // error_block: propagate and return TASK_ERROR
        self.current_block = error_block;
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_note_await_error".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_propagate_error".to_string(),
                args: vec![MirOperand::Local(self_task)],
                arg_types: vec![TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        self.set_terminator(
            error_block,
            MirTerminator::Return(MirOperand::ConstInt(crate::runtime::TASK_ERROR)),
        );

        // ready_block: fetch result, clear awaiting, reload locals, fall through.
        self.current_block = ready_block;
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_note_await_ready".to_string(),
                args: vec![],
                arg_types: vec![],
                ret_ty: TyKind::Void,
            },
        ));
        let result_local = match ret_ty {
            TyKind::Float64 => {
                let tmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_result_f64".to_string(),
                        args: vec![MirOperand::Local(child_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                tmp
            }
            TyKind::None | TyKind::Void => {
                // no-value await (e.g. timer_sleep)
                self.new_temp(TyKind::Int64)
            }
            _ => {
                let tmp = self.new_temp(ret_ty.clone());
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_task_get_result_i64".to_string(),
                        args: vec![MirOperand::Local(child_local)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                self.reconstruct_scalar_nullable_tag(tmp, &ret_ty);
                tmp
            }
        };

        // Clear awaiting (this releases the child via ARC).
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_task_set_awaiting".to_string(),
                args: vec![MirOperand::Local(self_task), MirOperand::ConstInt(0)],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));

        // Reload every named local.
        self.emit_reload_all();

        MirOperand::Local(result_local)
    }

    fn emit_set_object_field(
        &mut self,
        obj_local: LocalId,
        field_idx: usize,
        target_ty: TyKind,
        val_expr: &HirExpr,
    ) {
        let dummy = self.new_temp(TyKind::Int64);
        let raw_val = self.lower_expr(val_expr);
        if target_ty == TyKind::Float64
            || (*target_ty.non_null() == TyKind::Float64
                && !val_expr.ty().is_nullable()
                && val_expr.ty() != TyKind::Any)
        {
            let fval = self.ensure_float64(raw_val, val_expr);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_obj_set_f64".to_string(),
                    args: vec![
                        MirOperand::Local(obj_local),
                        MirOperand::ConstInt(field_idx as i64),
                        fval,
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Float64],
                    ret_ty: TyKind::Void,
                },
            ));
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_obj_set_tag".to_string(),
                    args: vec![
                        MirOperand::Local(obj_local),
                        MirOperand::ConstInt(field_idx as i64),
                        MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
            return;
        }

        let (packed, tag) = if is_scalar_nullable(&target_ty) {
            self.coerce_scalar_nullable_value(raw_val, val_expr, &target_ty)
        } else {
            let tag = if val_expr.ty() == TyKind::None {
                MirOperand::ConstInt(crate::runtime::TAG_NONE)
            } else if target_ty == TyKind::Any {
                self.value_tag_operand(&raw_val, val_expr)
            } else {
                MirOperand::ConstInt(target_ty.tag())
            };
            let packed = if self.operand_ty(&raw_val) == TyKind::Float64 {
                self.pack_float64_to_i64_bits(raw_val)
            } else if self.operand_ty(&raw_val) == TyKind::Bool {
                self.ensure_i64_from_bool(raw_val)
            } else {
                raw_val
            };
            (packed, tag)
        };
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_obj_set".to_string(),
                args: vec![
                    MirOperand::Local(obj_local),
                    MirOperand::ConstInt(field_idx as i64),
                    packed,
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
        // Set tag (`talqor_obj_set_tag` retains heap values via `talqor_arc_retain`).
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_obj_set_tag".to_string(),
                args: vec![
                    MirOperand::Local(obj_local),
                    MirOperand::ConstInt(field_idx as i64),
                    tag,
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn lower_new_object(
        &mut self,
        class_name: &str,
        class_id: i64,
        is_structure: bool,
        num_fields: usize,
        args: &[HirExpr],
        has_init: bool,
    ) -> MirOperand {
        let tmp = self.new_temp(TyKind::Class(class_name.to_string()));
        let create_func = if is_structure {
            "talqor_struct_new"
        } else {
            "talqor_obj_new"
        };
        self.emit(MirStmt::Assign(
            tmp,
            MirRValue::RuntimeCall {
                func: create_func.to_string(),
                args: vec![
                    MirOperand::ConstInt(class_id),
                    MirOperand::ConstInt(num_fields as i64),
                ],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Int64,
            },
        ));

        let class_def = self.classes.get(class_name).cloned();

        if has_init {
            // Initialize any declared field defaults before running `_init(self, args...)`.
            if let Some(ref cls) = class_def {
                for field in &cls.fields {
                    if let Some(ref default_expr) = field.default {
                        self.emit_set_object_field(
                            tmp,
                            field.index,
                            field.ty.clone(),
                            default_expr,
                        );
                    }
                }
            }
            // Call _init(self, args...)
            let init_name = format!("{}__init", class_name);
            let init_sig = self.func_sigs.get(&init_name).cloned();
            let mut call_args = vec![MirOperand::Local(tmp)];
            for (i, a) in args.iter().enumerate() {
                call_args.push(
                    self.coerce_call_arg(a, init_sig.as_ref().and_then(|s| s.get(i + 1))),
                );
            }
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::Call {
                    func: init_name,
                    args: call_args,
                    ret_ty: TyKind::Void,
                },
            ));
        } else {
            // Set fields from positional/struct-literal args, or fall back to declared defaults.
            for i in 0..num_fields {
                let declared_ty = class_def
                    .as_ref()
                    .and_then(|c| c.fields.get(i))
                    .map(|f| f.ty.clone());
                if let Some(arg) = args.get(i) {
                    let target_ty = declared_ty.unwrap_or_else(|| arg.ty());
                    self.emit_set_object_field(tmp, i, target_ty, arg);
                } else if let Some(default_expr) = class_def
                    .as_ref()
                    .and_then(|c| c.fields.get(i))
                    .and_then(|f| f.default.as_ref())
                {
                    let target_ty = declared_ty.unwrap_or_else(|| default_expr.ty());
                    self.emit_set_object_field(tmp, i, target_ty, default_expr);
                }
            }
        }

        MirOperand::Local(tmp)
    }

    fn lower_print_from_args(&mut self, args: &[HirExpr]) {
        self.lower_print(args);
    }

    fn dynamic_tag_for_operand(&self, op: &MirOperand) -> Option<LocalId> {
        match op {
            MirOperand::Local(id) => self.tagged_locals.get(id).copied(),
            _ => None,
        }
    }

    fn value_tag_operand(&self, op: &MirOperand, expr: &HirExpr) -> MirOperand {
        if let Some(tag_local) = self.dynamic_tag_for_operand(op) {
            return MirOperand::Local(tag_local);
        }
        MirOperand::ConstInt(expr.ty().tag())
    }

    /// Ensure an operand passed to a `Float64` vector slot (`talqor_vec_set` /
    /// `talqor_vec_push`) is an actual `Float64` value rather than an `Int64`
    /// that backends would bitwise-bitcast (or `LowVerifier` would reject).
    fn ensure_float64(&mut self, op: MirOperand, expr: &HirExpr) -> MirOperand {
        if self.dynamic_tag_for_operand(&op).is_none() && self.operand_ty(&op) == TyKind::Float64 {
            return op;
        }
        match op {
            MirOperand::ConstFloat(_) => op,
            MirOperand::ConstInt(n) => MirOperand::ConstFloat(n as f64),
            MirOperand::ConstBool(b) => MirOperand::ConstFloat(if b { 1.0 } else { 0.0 }),
            other => {
                let tag = self.value_tag_operand(&other, expr);
                let ftmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    ftmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_float_cast".to_string(),
                        args: vec![tag, other],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                MirOperand::Local(ftmp)
            }
        }
    }

    /// Convert an operand to a heap `TalqorString`, dispatching on its runtime
    /// companion tag when `op` is a dynamically-tagged `for`-loop variable.
    fn ensure_string_expr(&mut self, op: MirOperand, expr: &HirExpr) -> MirOperand {
        if let Some(tag_local) = self.dynamic_tag_for_operand(&op) {
            let res = self.new_temp(TyKind::String);
            let str_block = self.new_block();
            let check_float_block = self.new_block();
            let float_block = self.new_block();
            let check_bool_block = self.new_block();
            let bool_block = self.new_block();
            let check_none_block = self.new_block();
            let none_block = self.new_block();
            let int_block = self.new_block();
            let done_block = self.new_block();

            let is_str = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_str,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tag_local),
                    MirOperand::ConstInt(crate::runtime::TAG_STRING),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                self.current_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_str),
                    then_block: str_block,
                    else_block: check_float_block,
                },
            );

            self.current_block = str_block;
            self.emit(MirStmt::Assign(
                res,
                MirRValue::RuntimeCall {
                    func: "talqor_str_concat".to_string(),
                    args: vec![op.clone(), MirOperand::ConstInt(0)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.set_terminator(str_block, MirTerminator::Goto(done_block));

            self.current_block = check_float_block;
            let is_float = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_float,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tag_local),
                    MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                check_float_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_float),
                    then_block: float_block,
                    else_block: check_bool_block,
                },
            );

            self.current_block = float_block;
            let fval = self.new_temp(TyKind::Float64);
            self.emit(MirStmt::Assign(
                fval,
                MirRValue::RuntimeCall {
                    func: "talqor_float_cast".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_FLOAT),
                        op.clone(),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Float64,
                },
            ));
            self.emit(MirStmt::Assign(
                res,
                MirRValue::StrFromFloat(MirOperand::Local(fval)),
            ));
            self.set_terminator(float_block, MirTerminator::Goto(done_block));

            self.current_block = check_bool_block;
            let is_bool = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_bool,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tag_local),
                    MirOperand::ConstInt(crate::runtime::TAG_BOOL),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                check_bool_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_bool),
                    then_block: bool_block,
                    else_block: check_none_block,
                },
            );

            self.current_block = bool_block;
            self.emit(MirStmt::Assign(
                res,
                MirRValue::RuntimeCall {
                    func: "talqor_str_from_bool".to_string(),
                    args: vec![op.clone()],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            ));
            self.set_terminator(bool_block, MirTerminator::Goto(done_block));

            self.current_block = check_none_block;
            let is_none = self.new_temp(TyKind::Bool);
            self.emit(MirStmt::Assign(
                is_none,
                MirRValue::BinaryOp(
                    BinaryOp::Eq,
                    MirOperand::Local(tag_local),
                    MirOperand::ConstInt(crate::runtime::TAG_NONE),
                    TyKind::Bool,
                ),
            ));
            self.set_terminator(
                check_none_block,
                MirTerminator::Branch {
                    cond: MirOperand::Local(is_none),
                    then_block: none_block,
                    else_block: int_block,
                },
            );

            self.current_block = none_block;
            self.emit(MirStmt::Assign(
                res,
                MirRValue::StringLit("none".to_string()),
            ));
            self.set_terminator(none_block, MirTerminator::Goto(done_block));

            self.current_block = int_block;
            self.emit(MirStmt::Assign(res, MirRValue::StrFromInt(op)));
            self.set_terminator(int_block, MirTerminator::Goto(done_block));

            self.current_block = done_block;
            return MirOperand::Local(res);
        }
        self.ensure_string(op, expr.ty())
    }

    /// Reconstruct a companion runtime tag local (`TAG_NONE` vs `TAG_INT`/`TAG_FLOAT`/`TAG_BOOL`)
    /// from a scalar-nullable `i64` local's sentinel encoding across untagged boundaries
    /// (function params, function/method/closure returns, capture loads, async task slots/results).
    fn reconstruct_scalar_nullable_tag(
        &mut self,
        val_local: LocalId,
        ty: &TyKind,
    ) -> Option<LocalId> {
        let (sentinel, val_tag) = scalar_nullable_none_sentinel(ty)?;
        let is_none = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            is_none,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(val_local),
                MirOperand::ConstInt(sentinel),
                TyKind::Bool,
            ),
        ));
        let is_none_i64 = self.ensure_i64_from_bool(MirOperand::Local(is_none));
        let delta = crate::runtime::TAG_NONE - val_tag;
        let scaled = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            scaled,
            MirRValue::BinaryOp(
                BinaryOp::Mul,
                is_none_i64,
                MirOperand::ConstInt(delta),
                TyKind::Int64,
            ),
        ));
        let tag_local = if let Some(&existing) = self.tagged_locals.get(&val_local) {
            existing
        } else {
            let tl = self.new_temp(TyKind::Int64);
            self.tagged_locals.insert(val_local, tl);
            tl
        };
        self.emit(MirStmt::Assign(
            tag_local,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::ConstInt(val_tag),
                MirOperand::Local(scaled),
                TyKind::Int64,
            ),
        ));
        Some(tag_local)
    }

    /// Normalize a `(raw_data_local, tag_local)` pair loaded from a runtime container
    /// (`TalqorObject`, `TalqorList`, `TalqorTuple`, `TalqorDict`, `TalqorIterator`) so that
    /// `TAG_NONE` always carries `ty`'s single-word sentinel in the `i64` data word while
    /// preserving non-null 64-bit integer and IEEE-754 float payloads bit-for-bit.
    fn normalize_scalar_nullable_from_tag(
        &mut self,
        raw_data_local: LocalId,
        tag_local: LocalId,
        ty: &TyKind,
    ) -> LocalId {
        let Some((sentinel, _)) = scalar_nullable_none_sentinel(ty) else {
            let dst = self.new_temp(ty.clone());
            self.emit(MirStmt::Assign(
                dst,
                MirRValue::Use(MirOperand::Local(raw_data_local)),
            ));
            self.tagged_locals.insert(dst, tag_local);
            return dst;
        };
        let is_none = self.new_temp(TyKind::Bool);
        self.emit(MirStmt::Assign(
            is_none,
            MirRValue::BinaryOp(
                BinaryOp::Eq,
                MirOperand::Local(tag_local),
                MirOperand::ConstInt(crate::runtime::TAG_NONE),
                TyKind::Bool,
            ),
        ));
        let is_none_i64 = self.ensure_i64_from_bool(MirOperand::Local(is_none));
        let keep = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            keep,
            MirRValue::BinaryOp(
                BinaryOp::Sub,
                MirOperand::ConstInt(1),
                is_none_i64.clone(),
                TyKind::Int64,
            ),
        ));
        let kept_data = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            kept_data,
            MirRValue::BinaryOp(
                BinaryOp::Mul,
                MirOperand::Local(raw_data_local),
                MirOperand::Local(keep),
                TyKind::Int64,
            ),
        ));
        let none_part = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            none_part,
            MirRValue::BinaryOp(
                BinaryOp::Mul,
                is_none_i64,
                MirOperand::ConstInt(sentinel),
                TyKind::Int64,
            ),
        ));
        let norm_i64 = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            norm_i64,
            MirRValue::BinaryOp(
                BinaryOp::Add,
                MirOperand::Local(kept_data),
                MirOperand::Local(none_part),
                TyKind::Int64,
            ),
        ));
        let dst = self.new_temp(ty.clone());
        self.emit(MirStmt::Assign(
            dst,
            MirRValue::Use(MirOperand::Local(norm_i64)),
        ));
        self.tagged_locals.insert(dst, tag_local);
        dst
    }

    /// Coerce an expression value into the `(data_i64_operand, runtime_tag_operand)` pair
    /// required by a scalar-nullable target type (`int?`, `float?`, `bool?`), guaranteeing
    /// that `none` is encoded with `target_ty`'s single-word sentinel in `data_i64`.
    fn coerce_scalar_nullable_value(
        &mut self,
        raw_val: MirOperand,
        val_expr: &HirExpr,
        target_ty: &TyKind,
    ) -> (MirOperand, MirOperand) {
        let Some((sentinel, val_tag)) = scalar_nullable_none_sentinel(target_ty) else {
            let tag = self.value_tag_operand(&raw_val, val_expr);
            return (raw_val, tag);
        };
        if val_expr.ty() == TyKind::None {
            return (
                MirOperand::ConstInt(sentinel),
                MirOperand::ConstInt(crate::runtime::TAG_NONE),
            );
        }
        if let Some(src_tag) = self.dynamic_tag_for_operand(&raw_val) {
            if self.operand_ty(&raw_val) == *target_ty {
                return (raw_val, MirOperand::Local(src_tag));
            }
            if val_tag == crate::runtime::TAG_FLOAT {
                let ftmp = self.new_temp(TyKind::Float64);
                self.emit(MirStmt::Assign(
                    ftmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_float_cast".to_string(),
                        args: vec![MirOperand::Local(src_tag), raw_val],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ));
                let packed = self.pack_float64_to_i64_bits(MirOperand::Local(ftmp));
                let raw_i64 = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(raw_i64, MirRValue::Use(packed)));
                let is_none = self.new_temp(TyKind::Bool);
                self.emit(MirStmt::Assign(
                    is_none,
                    MirRValue::BinaryOp(
                        BinaryOp::Eq,
                        MirOperand::Local(src_tag),
                        MirOperand::ConstInt(crate::runtime::TAG_NONE),
                        TyKind::Bool,
                    ),
                ));
                let is_none_i64 = self.ensure_i64_from_bool(MirOperand::Local(is_none));
                let delta = crate::runtime::TAG_NONE - val_tag;
                let scaled = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    scaled,
                    MirRValue::BinaryOp(
                        BinaryOp::Mul,
                        is_none_i64,
                        MirOperand::ConstInt(delta),
                        TyKind::Int64,
                    ),
                ));
                let out_tag = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    out_tag,
                    MirRValue::BinaryOp(
                        BinaryOp::Add,
                        MirOperand::ConstInt(val_tag),
                        MirOperand::Local(scaled),
                        TyKind::Int64,
                    ),
                ));
                let norm = self.normalize_scalar_nullable_from_tag(raw_i64, out_tag, target_ty);
                return (MirOperand::Local(norm), MirOperand::Local(out_tag));
            }
            let raw_i64 = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(raw_i64, MirRValue::Use(raw_val)));
            let norm = self.normalize_scalar_nullable_from_tag(raw_i64, src_tag, target_ty);
            return (MirOperand::Local(norm), MirOperand::Local(src_tag));
        }
        if val_tag == crate::runtime::TAG_FLOAT {
            let fval = self.ensure_float64(raw_val, val_expr);
            let bits = self.pack_float64_to_i64_bits(fval);
            (bits, MirOperand::ConstInt(crate::runtime::TAG_FLOAT))
        } else if val_tag == crate::runtime::TAG_BOOL {
            let bval = self.ensure_i64_from_bool(raw_val);
            (bval, MirOperand::ConstInt(crate::runtime::TAG_BOOL))
        } else {
            let ival = if self.operand_ty(&raw_val) == TyKind::Float64 {
                let bits = self.pack_float64_to_i64_bits(raw_val);
                let casted = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    casted,
                    MirRValue::RuntimeCall {
                        func: "talqor_int_cast".to_string(),
                        args: vec![MirOperand::ConstInt(crate::runtime::TAG_FLOAT), bits],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(casted)
            } else if self.operand_ty(&raw_val) == TyKind::Bool {
                self.ensure_i64_from_bool(raw_val)
            } else {
                raw_val
            };
            (ival, MirOperand::ConstInt(crate::runtime::TAG_INT))
        }
    }

    fn coerce_call_arg(&mut self, arg_expr: &HirExpr, param_ty: Option<&TyKind>) -> MirOperand {
        let raw_val = self.lower_expr(arg_expr);
        let Some(pty) = param_ty else {
            return raw_val;
        };
        if *pty == TyKind::Float64
            && (self.operand_ty(&raw_val) != TyKind::Float64
                || self.dynamic_tag_for_operand(&raw_val).is_some())
        {
            self.ensure_float64(raw_val, arg_expr)
        } else if is_scalar_nullable(pty) {
            let (coerced, tag_op) = self.coerce_scalar_nullable_value(raw_val, arg_expr, pty);
            if self.operand_ty(&coerced) == *pty {
                coerced
            } else {
                let dst = self.new_temp(pty.clone());
                let tag_tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(tag_tmp, MirRValue::Use(tag_op)));
                self.tagged_locals.insert(dst, tag_tmp);
                self.emit(MirStmt::Assign(dst, MirRValue::Use(coerced)));
                MirOperand::Local(dst)
            }
        } else if *pty == TyKind::Any && self.operand_ty(&raw_val) == TyKind::Float64 {
            self.pack_float64_to_i64_bits(raw_val)
        } else if *pty == TyKind::Any && self.operand_ty(&raw_val) == TyKind::Bool {
            self.ensure_i64_from_bool(raw_val)
        } else {
            raw_val
        }
    }

    // Helper: ensure operand is a string, converting if needed
    fn ensure_string(&mut self, op: MirOperand, from_ty: TyKind) -> MirOperand {
        match from_ty {
            TyKind::String => op,
            TyKind::Int64 => {
                let tmp = self.new_temp(TyKind::String);
                self.emit(MirStmt::Assign(tmp, MirRValue::StrFromInt(op)));
                MirOperand::Local(tmp)
            }
            TyKind::Float64 => {
                let tmp = self.new_temp(TyKind::String);
                self.emit(MirStmt::Assign(tmp, MirRValue::StrFromFloat(op)));
                MirOperand::Local(tmp)
            }
            TyKind::Bool => {
                let tmp = self.new_temp(TyKind::String);
                self.emit(MirStmt::Assign(
                    tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_str_from_bool".to_string(),
                        args: vec![op],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(tmp)
            }
            _ => op,
        }
    }

    /// Pack a `Float64` operand into IEEE-754 `i64` bits for `Nullable(Float64)` or `Any` storage
    /// while remaining strictly well-typed across MidMIR, LowMIR, Cranelift, and LLVM.
    fn pack_float64_to_i64_bits(&mut self, op: MirOperand) -> MirOperand {
        match op {
            MirOperand::ConstFloat(f) => MirOperand::ConstInt(f.to_bits() as i64),
            MirOperand::ConstInt(n) => MirOperand::ConstInt((n as f64).to_bits() as i64),
            MirOperand::ConstBool(b) => {
                MirOperand::ConstInt((if b { 1.0_f64 } else { 0.0_f64 }).to_bits() as i64)
            }
            other => {
                let box_tmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    box_tmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_with_capacity".to_string(),
                        args: vec![MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                let dummy = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_push_f64".to_string(),
                        args: vec![MirOperand::Local(box_tmp), other],
                        arg_types: vec![TyKind::Int64, TyKind::Float64],
                        ret_ty: TyKind::Void,
                    },
                ));
                let bits = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    bits,
                    MirRValue::RuntimeCall {
                        func: "talqor_list_get_data".to_string(),
                        args: vec![MirOperand::Local(box_tmp), MirOperand::ConstInt(0)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                self.emit(MirStmt::Assign(
                    dummy,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![
                            MirOperand::ConstInt(crate::runtime::TAG_LIST),
                            MirOperand::Local(box_tmp),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ));
                MirOperand::Local(bits)
            }
        }
    }

    /// Widen a `Bool` operand to an `Int64` `0`/`1` value for `bool?` or `any` storage.
    fn ensure_i64_from_bool(&mut self, op: MirOperand) -> MirOperand {
        match op {
            MirOperand::ConstBool(b) => MirOperand::ConstInt(if b { 1 } else { 0 }),
            MirOperand::ConstInt(_) => op,
            other => {
                let itmp = self.new_temp(TyKind::Int64);
                self.emit(MirStmt::Assign(
                    itmp,
                    MirRValue::RuntimeCall {
                        func: "talqor_int_cast".to_string(),
                        args: vec![MirOperand::ConstInt(crate::runtime::TAG_BOOL), other],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ));
                MirOperand::Local(itmp)
            }
        }
    }

    fn operand_ty(&self, op: &MirOperand) -> TyKind {
        match op {
            MirOperand::ConstInt(_) => TyKind::Int64,
            MirOperand::ConstFloat(_) => TyKind::Float64,
            MirOperand::ConstBool(_) => TyKind::Bool,
            MirOperand::Local(id) => self
                .locals
                .get(*id as usize)
                .map(|l| l.ty.clone())
                .unwrap_or(TyKind::Int64),
        }
    }

    // -- Infrastructure --

    /// If `op` is a fresh temp (name begins with `_t`) and `dest_ty` is an
    /// ARC pointer type, mark the temp as moved-out so cleanup only releases
    /// the receiving named local (avoids double-release — ADR 0003 §5).
    fn mark_moved_if_pointer_temp(&mut self, op: &MirOperand, dest_ty: &TyKind) {
        if !is_arc_pointer_ty(dest_ty) {
            return;
        }
        if let MirOperand::Local(id) = op {
            let idx = *id as usize;
            if idx < self.locals.len() && self.locals[idx].name.starts_with("_t") {
                self.moved_locals.insert(*id);
            }
        }
    }

    /// Produce one owned reference for a local assignment. Fresh temporaries
    /// are moved; aliases of named locals are copied and therefore retained.
    fn prepare_owned_value(&mut self, op: &MirOperand, dest_ty: &TyKind) {
        if !is_arc_pointer_ty(dest_ty) {
            return;
        }
        let MirOperand::Local(id) = op else {
            return;
        };
        let is_fresh_temp = self
            .locals
            .get(*id as usize)
            .is_some_and(|local| local.name.starts_with("_t"));
        if is_fresh_temp {
            self.mark_moved_if_pointer_temp(op, dest_ty);
            return;
        }

        let dummy = self.new_temp(TyKind::Int64);
        self.emit(MirStmt::Assign(
            dummy,
            MirRValue::RuntimeCall {
                func: "talqor_arc_retain".to_string(),
                args: vec![MirOperand::ConstInt(dest_ty.tag()), op.clone()],
                arg_types: vec![TyKind::Int64, TyKind::Int64],
                ret_ty: TyKind::Void,
            },
        ));
    }

    fn retain_pointer_params(&mut self, params: Vec<LocalId>) {
        for local in params {
            let ty = self.locals[local as usize].ty.clone();
            if !is_arc_pointer_ty(&ty) {
                continue;
            }
            let dummy = self.new_temp(TyKind::Int64);
            self.emit(MirStmt::Assign(
                dummy,
                MirRValue::RuntimeCall {
                    func: "talqor_arc_retain".to_string(),
                    args: vec![MirOperand::ConstInt(ty.tag()), MirOperand::Local(local)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            ));
        }
    }

    fn new_local(&mut self, name: String, ty: TyKind) -> LocalId {
        let id = self.next_local;
        self.next_local += 1;
        self.locals.push(MirLocal { id, name, ty });
        id
    }

    fn new_temp(&mut self, ty: TyKind) -> LocalId {
        let name = format!("_t{}", self.next_local);
        self.new_local(name, ty)
    }

    fn new_block(&mut self) -> BlockId {
        let id = self.next_block;
        self.next_block += 1;
        self.blocks.push(MirBlock {
            id,
            stmts: Vec::new(),
            terminator: None,
        });
        id
    }

    fn emit(&mut self, stmt: MirStmt) {
        let idx = self.current_block as usize;
        if idx < self.blocks.len() {
            self.blocks[idx].stmts.push(stmt);
        }
    }

    fn set_terminator(&mut self, block: BlockId, term: MirTerminator) {
        let idx = block as usize;
        if idx < self.blocks.len() {
            self.blocks[idx].terminator = Some(term);
        }
    }

    fn block_terminated(&self, block: BlockId) -> bool {
        let idx = block as usize;
        idx < self.blocks.len() && self.blocks[idx].terminator.is_some()
    }
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::{HirClass, HirField, HirParam};
    use crate::mir::opt::{
        analyze_control_flow, analyze_induction_variables, analyze_loops, optimize_module,
        DominatorTree, InductionUpdateOp, OptLevel, OptimizeOptions,
    };

    /// Helper: parse Talqor source, lower to HIR, then to MIR.
    fn source_to_mir(src: &str) -> MirModule {
        let (program, diag) = crate::parser::parse(src);
        assert!(
            !diag.has_errors(),
            "parse errors: {}",
            diag.format(src, "<test>")
        );
        let hir = crate::hir::HirLowering::new_with_module_context(None)
            .lower(&program)
            .unwrap_or_else(|d| panic!("HIR errors: {}", d.format(src, "<test>")));
        MirBuilder::lower_module(&hir)
    }

    fn collect_runtime_calls(func: &MirFunction) -> Vec<&str> {
        func.blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter_map(|stmt| match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect()
    }

    fn optimize_src(src: &str, level: OptLevel) -> MirModule {
        let mut mir = source_to_mir(src);
        optimize_module(&mut mir, OptimizeOptions::new(level))
            .expect("optimization should succeed");
        mir
    }

    fn main_function(module: &MirModule) -> &MirFunction {
        module
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main")
    }

    #[test]
    fn test_async_emits_two_functions() {
        let mir = source_to_mir("async def func f() -> Number.int32 { return 1; }");
        // Should contain both the constructor `f` and the resume `f__resume`.
        let names: Vec<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
        assert!(
            names.contains(&"f"),
            "missing constructor 'f' in {:?}",
            names
        );
        assert!(
            names.contains(&"f__resume"),
            "missing 'f__resume' in {:?}",
            names
        );

        // Constructor returns Task.
        let ctor = mir.functions.iter().find(|f| f.name == "f").unwrap();
        assert_eq!(ctor.sig.return_ty, TyKind::Task);

        // Resume takes one Task param and returns Int64 (status code).
        let resume = mir
            .functions
            .iter()
            .find(|f| f.name == "f__resume")
            .unwrap();
        assert_eq!(resume.sig.params, vec![TyKind::Task]);
        assert_eq!(resume.sig.return_ty, TyKind::Int64);
        assert!(resume.is_async_resume);
    }

    #[test]
    fn test_async_resume_has_dispatch() {
        let mir =
            source_to_mir("async def func g(x: Number.int32) -> Number.int32 { return x * 2; }");
        let resume = mir
            .functions
            .iter()
            .find(|f| f.name == "g__resume")
            .unwrap();

        // Block 0 is the dispatch block — it must contain a RuntimeCall to
        // talqor_task_get_state (the state-dispatch prelude).
        let b0 = &resume.blocks[0];
        let has_get_state = b0.stmts.iter().any(|s| match s {
            MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => {
                func == "talqor_task_get_state"
            }
            _ => false,
        });
        assert!(
            has_get_state,
            "dispatch block must call talqor_task_get_state"
        );
    }

    #[test]
    fn range_for_direct_lowering_removes_iterator_runtime_calls() {
        let mir = source_to_mir(
            r#"
            for i in range(1, 10, 2) run {
                print(i);
            }
            "#,
        );
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        let calls = collect_runtime_calls(main);
        assert!(
            !calls
                .iter()
                .any(|func| *func == "talqor_range" || func.starts_with("talqor_iter_")),
            "counting loop should not lower through range/iterator runtime calls: {:?}",
            calls
        );
    }

    #[test]
    fn positive_literal_range_is_a_canonical_counted_loop() {
        let mir = source_to_mir(
            r#"
            for unrelated_name in range(0, 10) run {
                print(unrelated_name);
            }
            "#,
        );
        let mut main = main_function(&mir).clone();

        // Structural loop analysis must remain valid even if local display
        // names are discarded by a later MIR stage.
        for local in &mut main.locals {
            local.name = format!("opaque_{}", local.id);
        }
        let cfg = analyze_control_flow(&main);
        let dom = DominatorTree::compute(&main, &cfg);
        let loops = analyze_loops(&main, &cfg, &dom);
        let induction = analyze_induction_variables(&main, &loops);

        assert_eq!(loops.len(), 1, "expected one canonical natural loop");
        assert_eq!(induction.len(), 1, "expected one induction variable");
        assert_eq!(induction[0].loop_header, loops[0].header);
        assert_eq!(induction[0].step, MirOperand::ConstInt(1));
        assert_eq!(induction[0].update_op, InductionUpdateOp::Add);
        assert!(main.blocks[loops[0].header as usize]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::BinaryOp(BinaryOp::Lt, _, _, TyKind::Bool))
            )));
    }

    #[test]
    fn negative_literal_range_is_a_canonical_reverse_counted_loop() {
        let mir = source_to_mir(
            r#"
            for cursor in range(9, -1, -2) run {
                print(cursor);
            }
            "#,
        );
        let main = main_function(&mir);
        let cfg = analyze_control_flow(main);
        let dom = DominatorTree::compute(main, &cfg);
        let loops = analyze_loops(main, &cfg, &dom);
        let induction = analyze_induction_variables(main, &loops);

        assert_eq!(loops.len(), 1, "expected one canonical natural loop");
        assert_eq!(induction.len(), 1, "expected one induction variable");
        assert_eq!(induction[0].step, MirOperand::ConstInt(-2));
        assert_eq!(induction[0].update_op, InductionUpdateOp::Add);
        assert!(main.blocks[loops[0].header as usize]
            .stmts
            .iter()
            .any(|stmt| matches!(
                stmt,
                MirStmt::Assign(_, MirRValue::BinaryOp(BinaryOp::Gt, _, _, TyKind::Bool))
            )));
    }

    #[test]
    fn dynamic_range_step_keeps_direction_dispatch() {
        let mir = source_to_mir(
            r#"
            let stride = 2;
            for cursor in range(0, 10, stride) run {
                print(cursor);
            }
            "#,
        );
        let main = main_function(&mir);
        let cfg = analyze_control_flow(main);
        let dom = DominatorTree::compute(main, &cfg);
        let loops = analyze_loops(main, &cfg, &dom);
        let induction = analyze_induction_variables(main, &loops);

        assert_eq!(loops.len(), 1);
        assert!(induction
            .iter()
            .any(|info| matches!(info.step, MirOperand::Local(_))));

        let direction_checks = main
            .blocks
            .iter()
            .flat_map(|block| &block.stmts)
            .filter(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::BinaryOp(
                            BinaryOp::Gt | BinaryOp::Lt,
                            MirOperand::Local(_),
                            MirOperand::ConstInt(0),
                            TyKind::Bool,
                        )
                    )
                )
            })
            .count();
        assert_eq!(direction_checks, 2, "dynamic step lost generic dispatch");
    }

    #[test]
    fn range_for_falls_back_when_bounds_are_not_int64() {
        let mir = source_to_mir(
            r#"
            let stop = 4.0;
            for i in range(stop) run {
                print(i);
            }
            "#,
        );
        let main = mir
            .functions
            .iter()
            .find(|func| func.name == "__talqor_main")
            .expect("missing __talqor_main");
        let calls = collect_runtime_calls(main);
        assert!(calls.contains(&"talqor_range"));
        assert!(calls.iter().any(|func| func.starts_with("talqor_iter_")));
    }

    #[test]
    fn range_for_stays_specialized_across_opt_levels() {
        let src = r#"
            let start = 8;
            let stop = -8;
            let step = -2;
            for i in range(start, stop, step) run {
                if (i == 0) {
                    continue;
                }
                print(i);
            }
        "#;

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let mir = optimize_src(src, level);
            let main = main_function(&mir);
            let calls = collect_runtime_calls(main);
            assert!(
                !calls
                    .iter()
                    .any(|func| *func == "talqor_range" || func.starts_with("talqor_iter_")),
                "optimized counting loop at {} should stay specialized: {:?}",
                level.as_str(),
                calls
            );
        }
    }

    #[test]
    fn vector_literal_preallocates_capacity_in_mir() {
        let mir = source_to_mir("let xs = vector[1.0, 2.0, 3.0];");
        let main = main_function(&mir);
        let has_prealloc = main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            args,
                            arg_types,
                            ..
                        }
                    ) if func == "talqor_vec_with_capacity"
                        && args.as_slice() == [MirOperand::ConstInt(3)]
                        && arg_types.as_slice() == [TyKind::Int64]
                )
            })
        });

        assert!(
            has_prealloc,
            "vector literal did not lower to vec_with_capacity"
        );
    }

    #[test]
    fn list_literal_preallocates_capacity_in_mir() {
        let mir = source_to_mir("let xs = [1, 2, 3];");
        let main = main_function(&mir);
        let has_prealloc = main.blocks.iter().any(|block| {
            block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(
                        _,
                        MirRValue::RuntimeCall {
                            func,
                            args,
                            arg_types,
                            ..
                        }
                    ) if func == "talqor_list_with_capacity"
                        && args.as_slice() == [MirOperand::ConstInt(3)]
                        && arg_types.as_slice() == [TyKind::Int64]
                )
            })
        });

        assert!(
            has_prealloc,
            "list literal did not lower to list_with_capacity"
        );
    }

    #[test]
    fn vector_index_assign_and_int_elements_convert_to_f64_and_verify_mid_low() {
        let mir = source_to_mir(
            r#"
            let v = vector[1, 2, 3];
            let i = 1;
            let k = 9;
            v[0] = 3.5;
            v[i] = 7;
            v[2] = k;
            "#,
        );
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        assert_eq!(
            calls.iter().filter(|&&f| f == "talqor_vec_set").count(),
            3,
            "expected three talqor_vec_set calls, got {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_float_cast"),
            "dynamic Int64 element assignment should emit talqor_float_cast: {:?}",
            calls
        );

        let mut vec_set_values = Vec::new();
        for block in &main.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func,
                        args,
                        arg_types,
                        ret_ty,
                    },
                ) = stmt
                {
                    if func == "talqor_vec_push" {
                        assert_eq!(arg_types.as_slice(), &[TyKind::Int64, TyKind::Float64]);
                        assert!(
                            matches!(args[1], MirOperand::ConstFloat(_)),
                            "int literal in vector[...] must convert to ConstFloat, got {:?}",
                            args[1]
                        );
                    }
                    if func == "talqor_vec_set" {
                        assert_eq!(
                            arg_types.as_slice(),
                            &[TyKind::Int64, TyKind::Int64, TyKind::Float64]
                        );
                        assert_eq!(*ret_ty, TyKind::Void);
                        vec_set_values.push(args[2].clone());
                    }
                }
            }
        }

        assert_eq!(vec_set_values.len(), 3);
        assert_eq!(vec_set_values[0], MirOperand::ConstFloat(3.5));
        assert_eq!(vec_set_values[1], MirOperand::ConstFloat(7.0));
        match vec_set_values[2] {
            MirOperand::Local(id) => {
                assert_eq!(main.locals[id as usize].ty, TyKind::Float64);
            }
            ref other => panic!("expected Float64 temp local, got {:?}", other),
        }

        let mid = crate::mir::mid::MidFunction::from_mir(main)
            .expect("MidFunction::from_mir should succeed for vector IndexAssign");
        let low = crate::mir::low::LowFunction::from_mid(&mid)
            .expect("LowFunction::from_mid should verify Float64 ABI for vector IndexAssign");
        low.verify().expect("LowFunction::verify should pass");
    }

    #[test]
    fn dict_index_assign_get_and_print_lower_and_verify_mid_low() {
        let mir = source_to_mir(
            r#"
            let d = {"seed": 1};
            d["a"] = 42;
            d["b"] = 2.5;
            d["c"] = "ok";
            d[99] = true;
            let x = d["a"];
            print(d["c"]);
            print("b:", d["b"]);
            "#,
        );
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        assert!(
            calls.contains(&"talqor_dict_set"),
            "expected talqor_dict_set in {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_dict_set_f64"),
            "expected talqor_dict_set_f64 in {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_dict_get_data"),
            "expected talqor_dict_get_data in {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_dict_get_tag"),
            "expected talqor_dict_get_tag for print(d[...]) in {:?}",
            calls
        );
        assert!(
            calls.contains(&"talqor_write_tagged"),
            "expected talqor_write_tagged for print(d[...]) in {:?}",
            calls
        );
        assert!(
            !calls.contains(&"talqor_list_get_data"),
            "dict IndexGet must NOT fall back to talqor_list_get_data: {:?}",
            calls
        );

        let has_str_from_int_key = main
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|s| matches!(s, MirStmt::Assign(_, MirRValue::StrFromInt(MirOperand::ConstInt(99)))));
        assert!(
            has_str_from_int_key,
            "non-string dict key should convert via ensure_string (StrFromInt)"
        );

        let mid = crate::mir::mid::MidFunction::from_mir(main)
            .expect("MidFunction::from_mir should succeed for dict IndexAssign/IndexGet");
        let low = crate::mir::low::LowFunction::from_mid(&mid)
            .expect("LowFunction::from_mid should verify for dict IndexAssign/IndexGet");
        low.verify().expect("LowFunction::verify should pass");
    }

    #[test]
    fn list_index_assign_preserves_none_and_dynamic_loop_tags() {
        let mir = source_to_mir(
            r#"
            let xs: Dataset.list = [1, 2];
            xs[0] = none;
            for item in xs run {
                xs[1] = item;
            }
            "#,
        );
        let main = main_function(&mir);

        let mut list_set_tags = Vec::new();
        for block in &main.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(
                    _,
                    MirRValue::RuntimeCall {
                        func,
                        args,
                        ..
                    },
                ) = stmt
                {
                    if func == "talqor_list_set" {
                        list_set_tags.push(args[2].clone());
                    }
                }
            }
        }

        assert_eq!(list_set_tags.len(), 2);
        assert_eq!(
            list_set_tags[0],
            MirOperand::ConstInt(crate::runtime::TAG_NONE),
            "assigning none must preserve TAG_NONE rather than TAG_INT"
        );
        match list_set_tags[1] {
            MirOperand::Local(tag_id) => {
                assert_eq!(main.locals[tag_id as usize].name, "item_tag");
            }
            ref other => panic!("expected dynamic loop tag local, got {:?}", other),
        }

        let mid = crate::mir::mid::MidFunction::from_mir(main)
            .expect("MidFunction::from_mir should succeed for list IndexAssign");
        let low = crate::mir::low::LowFunction::from_mid(&mid)
            .expect("LowFunction::from_mid should verify for list IndexAssign");
        low.verify().expect("LowFunction::verify should pass");
    }

    #[test]
    fn for_loop_tagged_local_does_not_leak_or_clobber_shadowed_locals() {
        // Case 1: rebinding `x` after `for x in ["hello"]` must use the new Float64 LocalId,
        // NOT the loop's dynamic tag local.
        let rebind_mir = source_to_mir(
            r#"
            let d = {"seed": 1};
            for x in ["hello"] run {
                print(x);
            }
            let x = 2.5;
            d["b"] = x;
            print(x);
            "#,
        );
        let rebind_main = main_function(&rebind_mir);
        let rebind_calls = collect_runtime_calls(rebind_main);
        assert!(
            rebind_calls.contains(&"talqor_dict_set_f64"),
            "rebinding `let x = 2.5` after `for x` must emit talqor_dict_set_f64, got {:?}",
            rebind_calls
        );
        let has_print_float = rebind_main
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|s| matches!(s, MirStmt::Assign(_, MirRValue::PrintFloat(_))));
        assert!(
            has_print_float,
            "print(x) on rebound Float64 `x` must emit PrintFloat rather than write_tagged"
        );
        let rebind_mid = crate::mir::mid::MidFunction::from_mir(rebind_main)
            .expect("MidFunction::from_mir should pass after rebinding loop variable name");
        let rebind_low = crate::mir::low::LowFunction::from_mid(&rebind_mid)
            .expect("LowFunction::from_mid should verify after rebinding loop variable name");
        rebind_low
            .verify()
            .expect("LowFunction::verify should pass");

        // Case 2: shadowing outer `let x = 2.5` with `for x in [1, 2]` must restore outer `x`
        // after the loop exits while keeping mutations to outer variables intact.
        let shadow_mir = source_to_mir(
            r#"
            let x = 2.5;
            let v = vector[0.0];
            for x in [1, 2] run {
                print(x);
            }
            v[0] = x;
            "#,
        );
        let shadow_main = main_function(&shadow_mir);
        let shadow_calls = collect_runtime_calls(shadow_main);
        assert!(
            !shadow_calls.contains(&"talqor_float_cast"),
            "outer `x: Float64` restored after shadowing `for x` must pass Float64 directly without float_cast: {:?}",
            shadow_calls
        );
        let shadow_mid = crate::mir::mid::MidFunction::from_mir(shadow_main)
            .expect("MidFunction::from_mir should pass after shadowed loop variable");
        let shadow_low = crate::mir::low::LowFunction::from_mid(&shadow_mid)
            .expect("LowFunction::from_mid should verify after shadowed loop variable");
        shadow_low
            .verify()
            .expect("LowFunction::verify should pass");
    }

    #[test]
    fn dict_key_from_dynamically_tagged_for_loop_dispatches_by_runtime_tag() {
        let mir = source_to_mir(
            r#"
            let d = {"seed": 0};
            let keys: Dataset.list = ["a", "b"];
            for k in keys run {
                d[k] = 10;
                let v = d[k];
                print(d[k]);
                print("val:", d[k]);
            }
            "#,
        );
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        let k_local = main
            .locals
            .iter()
            .find(|l| l.name == "k")
            .expect("missing loop local `k`")
            .id;

        // Every `StrFromInt(Local(k))` must live ONLY inside the fallback int branch of
        // `ensure_string_expr` (guarded by `TAG_STRING` / `TAG_FLOAT` / `TAG_BOOL` checks),
        // never in the loop body entry block where `talqor_iter_next_data` defines `k`.
        for block in &main.blocks {
            let defines_k = block.stmts.iter().any(|stmt| {
                matches!(
                    stmt,
                    MirStmt::Assign(dst, MirRValue::RuntimeCall { func, .. })
                        if *dst == k_local && func == "talqor_iter_next_data"
                )
            });
            if defines_k {
                let unconditional_str_from_int = block.stmts.iter().any(|stmt| {
                    matches!(
                        stmt,
                        MirStmt::Assign(_, MirRValue::StrFromInt(MirOperand::Local(id)))
                            if *id == k_local
                    )
                });
                assert!(
                    !unconditional_str_from_int,
                    "loop body entry block must not unconditionally emit StrFromInt(k)"
                );
            }
        }

        // Four dict key conversions (`d[k] = 10`, `d[k]`, `print(d[k])`, `print("val:", d[k])`)
        // must each emit a TAG_STRING branch using `talqor_str_concat`.
        assert_eq!(
            calls.iter().filter(|&&f| f == "talqor_str_concat").count(),
            4,
            "expected TAG_STRING branch at all dict key sites, got {:?}",
            calls
        );

        let mid = crate::mir::mid::MidFunction::from_mir(main)
            .expect("MidFunction::from_mir should succeed for dynamic-tag dict key dispatch");
        let low = crate::mir::low::LowFunction::from_mid(&mid)
            .expect("LowFunction::from_mid should verify for dynamic-tag dict key dispatch");
        low.verify().expect("LowFunction::verify should pass");
    }

    #[test]
    fn list_fill_evaluates_value_and_count_once_and_verifies_mid_low() {
        let src = r#"
            fn make_val() -> str {
                return "seed"
            }
            fn make_count() -> int {
                return 3
            }
            let ints = [0; 4]
            let floats = [2.5; 2]
            let strs = [make_val(); make_count()]
            let empty_zero = ["unused"; 0]
        "#;
        let mir = source_to_mir(src);
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        assert!(calls.contains(&"talqor_list_with_capacity"));
        assert!(calls.contains(&"talqor_list_push"));
        assert!(calls.contains(&"talqor_list_push_f64"));
        assert!(calls.contains(&"talqor_raise"));

        // `make_val()` and `make_count()` must each appear strictly once in MIR
        // (evaluated in the preheader block, never inside the fill loop body).
        let direct_calls: Vec<&str> = main
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter_map(|s| match s {
                MirStmt::Assign(_, MirRValue::Call { func, .. }) => Some(func.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(
            direct_calls.iter().filter(|&&f| f == "make_val").count(),
            1,
            "ListFill value expression must be evaluated once: {:?}",
            direct_calls
        );
        assert_eq!(
            direct_calls.iter().filter(|&&f| f == "make_count").count(),
            1,
            "ListFill count expression must be evaluated once: {:?}",
            direct_calls
        );

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let _ = optimize_src(src, level);
        }
    }

    #[test]
    fn list_fill_negative_count_raises_inside_and_outside_try_and_verifies() {
        let src = r#"
            fn make_filled(n: int) {
                return [1; n]
            }
            try {
                let bad = [1; -2]
                print(len(bad))
            } except (str e) {
                print(e)
            }
            try {
                let bad2 = make_filled(-1)
                print(len(bad2))
            } except (str e) {
                print(e)
            }
        "#;
        let mir = source_to_mir(src);
        let main = main_function(&mir);
        assert!(collect_runtime_calls(main).contains(&"talqor_raise"));
        let make_filled = mir
            .functions
            .iter()
            .find(|f| f.name == "make_filled")
            .expect("missing make_filled");
        assert_eq!(make_filled.sig.return_ty, TyKind::list_of(TyKind::Int64));
        assert!(collect_runtime_calls(make_filled).contains(&"talqor_raise"));

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let opt_mir = optimize_src(src, level);
            let opt_main = main_function(&opt_mir);
            assert!(
                collect_runtime_calls(opt_main).contains(&"talqor_raise"),
                "[1; -2] inside try at {} must fold to talqor_raise",
                level.as_str()
            );
        }
    }

    #[test]
    fn class_field_defaults_initialize_in_mir_with_and_without_init() {
        let src = r#"
            class Counter {
                count = 7
                label = "ok"
                opt_ratio: float? = none
            }
            class Stepper {
                count = 10
                step = 1
                opt_scale: float? = none
                fn _init(step: int) {
                    self.step = step
                }
            }
            let a = Counter()
            let b = Stepper(5)
            print(a.count, a.label, b.count, b.step)
        "#;
        let mir = source_to_mir(src);
        let main = main_function(&mir);

        // `float? = none` defaults must NOT coerce `none` through `talqor_obj_set_f64`.
        assert!(
            !collect_runtime_calls(main).contains(&"talqor_obj_set_f64"),
            "nullable float? = none default must store TAG_NONE, not f64"
        );

        // Verify `Counter()` (no `_init`) and `Stepper(5)` (with `_init`) both emit
        // `talqor_obj_set` + `talqor_obj_set_tag` for their declared field defaults,
        // and that `Stepper__init` is invoked AFTER `Stepper`'s defaults are stored.
        let mut events: Vec<String> = Vec::new();
        for block in &main.blocks {
            for stmt in &block.stmts {
                match stmt {
                    MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. })
                        if func == "talqor_obj_new"
                            || func == "talqor_obj_set"
                            || func == "talqor_obj_set_tag" =>
                    {
                        events.push(func.clone());
                    }
                    MirStmt::Assign(_, MirRValue::Call { func, .. }) => {
                        events.push(func.clone());
                    }
                    _ => {}
                }
            }
        }

        let init_pos = events
            .iter()
            .position(|e| e == "Stepper__init")
            .expect("missing Stepper__init call");
        let second_new_pos = events
            .iter()
            .rposition(|e| e == "talqor_obj_new")
            .expect("missing second talqor_obj_new");
        assert!(second_new_pos < init_pos);
        let sets_before_init = events[second_new_pos..init_pos]
            .iter()
            .filter(|e| e.as_str() == "talqor_obj_set")
            .count();
        assert_eq!(
            sets_before_init, 3,
            "Stepper field defaults must be initialized before Stepper__init: {:?}",
            events
        );

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }
    }

    #[test]
    fn inferred_float_return_coerces_int_return_branches_in_sync_and_async_mir() {
        let src = r#"
            fn clamp(x: float) {
                if x < 0.0 {
                    return 0
                }
                return x
            }
            fn clamp_var(x: float, lo: int) {
                if x < 0.0 {
                    return lo
                }
                return x
            }
            async fn async_clamp(x: float) {
                if x < 0.0 {
                    return 0
                }
                return x
            }
            print(clamp(-1.5), clamp_var(-2.0, 0))
        "#;
        let mir = source_to_mir(src);

        let clamp = mir
            .functions
            .iter()
            .find(|f| f.name == "clamp")
            .expect("missing clamp");
        assert_eq!(clamp.sig.return_ty, TyKind::Float64);
        assert!(
            clamp
                .blocks
                .iter()
                .any(|b| b.terminator == Some(MirTerminator::Return(MirOperand::ConstFloat(0.0)))),
            "return 0 in float-inferred clamp must coerce to ConstFloat(0.0): {:?}",
            clamp.blocks
        );

        let clamp_var = mir
            .functions
            .iter()
            .find(|f| f.name == "clamp_var")
            .expect("missing clamp_var");
        assert_eq!(clamp_var.sig.return_ty, TyKind::Float64);
        assert!(collect_runtime_calls(clamp_var).contains(&"talqor_float_cast"));

        let async_resume = mir
            .functions
            .iter()
            .find(|f| f.name == "async_clamp__resume")
            .expect("missing async_clamp__resume");
        assert!(
            !collect_runtime_calls(async_resume).contains(&"talqor_task_set_result_i64"),
            "async float-inferred function must publish f64 results on all value returns"
        );
        assert!(collect_runtime_calls(async_resume).contains(&"talqor_task_set_result_f64"));

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            let _ = optimize_src(src, level);
        }
    }

    #[test]
    fn half_open_range_and_compound_assign_are_canonical_in_mir() {
        let src = r#"
            enum Op { Add = 1, Sub = 2 }
            fn idx() {
                return 0
            }
            let arr = [0; 4]
            for i in 0..4 {
                arr[i] += Op.Add
            }
            arr[idx()] += Op.Sub
        "#;
        let mir = source_to_mir(src);
        let main = main_function(&mir);
        let calls = collect_runtime_calls(main);

        assert!(
            !calls
                .iter()
                .any(|f| *f == "talqor_range" || f.starts_with("talqor_iter_")),
            "0..4 loop must not emit talqor_range or iterator calls: {:?}",
            calls
        );

        let idx_calls = main
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter(|s| matches!(s, MirStmt::Assign(_, MirRValue::Call { func, .. }) if func == "idx"))
            .count();
        assert_eq!(idx_calls, 1, "arr[idx()] += ... must call idx() once");

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }
    }

    #[test]
    fn milestone_1b_typed_lists_classes_nullable_bitcast_and_any_str_eq_verify_mid_low() {
        use std::collections::HashMap;

        let node_ty = TyKind::Class("Node".to_string());
        let opt_node_ty = TyKind::nullable(node_ty.clone());
        let float_list_ty = TyKind::list_of(TyKind::Float64);
        let node_list_ty = TyKind::list_of(node_ty.clone());
        let any_list_ty = TyKind::untyped_list();

        let hir = HirModule {
            classes: vec![HirClass {
                name: "Node".to_string(),
                class_id: 1,
                is_structure: false,
                fields: vec![HirField {
                    name: "weight".to_string(),
                    ty: TyKind::nullable(TyKind::Float64),
                    index: 0,
                    default: Some(HirExpr::NoneLit),
                    is_private: false,
                    is_const: false,
                }],
                methods: vec![],
                static_methods: vec![],
                init_method: None,
                private_methods: vec![],
            }],
            functions: vec![HirFunction {
                name: "cast_and_check".to_string(),
                params: vec![
                    HirParam {
                        name: "p".to_string(),
                        ty: opt_node_ty.clone(),
                    },
                    HirParam {
                        name: "raw".to_string(),
                        ty: any_list_ty.clone(),
                    },
                ],
                return_ty: node_ty.clone(),
                is_closure_body: false,
                captures: vec![],
                is_async: false,
                body: vec![
                    // `let act: any = raw[0]; if act == "relu" { ... }`
                    HirStmt::Let {
                        name: "act".to_string(),
                        ty: TyKind::Any,
                        init: HirExpr::IndexGet {
                            object: Box::new(HirExpr::Var {
                                name: "raw".to_string(),
                                ty: any_list_ty.clone(),
                            }),
                            index: Box::new(HirExpr::IntLit(0)),
                            obj_ty: any_list_ty.clone(),
                            ret_ty: TyKind::Any,
                        },
                    },
                    HirStmt::If {
                        cond: HirExpr::Binary {
                            op: BinaryOp::Eq,
                            left: Box::new(HirExpr::Var {
                                name: "act".to_string(),
                                ty: TyKind::Any,
                            }),
                            right: Box::new(HirExpr::StringLit("relu".to_string())),
                            ty: TyKind::Bool,
                        },
                        then_body: vec![HirStmt::If {
                            cond: HirExpr::Binary {
                                op: BinaryOp::Ne,
                                left: Box::new(HirExpr::Var {
                                    name: "p".to_string(),
                                    ty: opt_node_ty.clone(),
                                }),
                                right: Box::new(HirExpr::NoneLit),
                                ty: TyKind::Bool,
                            },
                            then_body: vec![HirStmt::Return(Some(HirExpr::BitCast {
                                expr: Box::new(HirExpr::Var {
                                    name: "p".to_string(),
                                    ty: opt_node_ty,
                                }),
                                ty: node_ty.clone(),
                            }))],
                            elif_branches: vec![],
                            else_body: vec![],
                        }],
                        elif_branches: vec![],
                        else_body: vec![],
                    },
                    HirStmt::Return(Some(HirExpr::BitCast {
                        expr: Box::new(HirExpr::IndexGet {
                            object: Box::new(HirExpr::Var {
                                name: "raw".to_string(),
                                ty: any_list_ty.clone(),
                            }),
                            index: Box::new(HirExpr::IntLit(1)),
                            obj_ty: any_list_ty,
                            ret_ty: TyKind::Any,
                        }),
                        ty: node_ty.clone(),
                    })),
                ],
            }],
            main_body: vec![
                HirStmt::Let {
                    name: "xs".to_string(),
                    ty: float_list_ty.clone(),
                    init: HirExpr::ListLit {
                        elements: vec![HirExpr::IntLit(1), HirExpr::FloatLit(2.5)],
                        elem_ty: TyKind::Float64,
                    },
                },
                HirStmt::Let {
                    name: "ys".to_string(),
                    ty: float_list_ty.clone(),
                    init: HirExpr::ListFill {
                        value: Box::new(HirExpr::IntLit(3)),
                        count: Box::new(HirExpr::IntLit(2)),
                        elem_ty: TyKind::Float64,
                    },
                },
                HirStmt::IndexAssign {
                    object: HirExpr::Var {
                        name: "xs".to_string(),
                        ty: float_list_ty.clone(),
                    },
                    index: HirExpr::IntLit(0),
                    value: HirExpr::FloatLit(4.5),
                    obj_ty: float_list_ty.clone(),
                },
                HirStmt::Expr(HirExpr::AppendCall {
                    list: Box::new(HirExpr::Var {
                        name: "xs".to_string(),
                        ty: float_list_ty.clone(),
                    }),
                    item: Box::new(HirExpr::IntLit(5)),
                    item_ty: TyKind::Int64,
                }),
                HirStmt::Print {
                    args: vec![HirExpr::IndexGet {
                        object: Box::new(HirExpr::Var {
                            name: "xs".to_string(),
                            ty: float_list_ty.clone(),
                        }),
                        index: Box::new(HirExpr::IntLit(0)),
                        obj_ty: float_list_ty.clone(),
                        ret_ty: TyKind::Float64,
                    }],
                },
                HirStmt::For {
                    var: "v".to_string(),
                    var_ty: TyKind::Float64,
                    iterable: HirExpr::Var {
                        name: "ys".to_string(),
                        ty: float_list_ty,
                    },
                    iter_ty: TyKind::list_of(TyKind::Float64),
                    body: vec![HirStmt::Print {
                        args: vec![HirExpr::Var {
                            name: "v".to_string(),
                            ty: TyKind::Float64,
                        }],
                    }],
                },
                HirStmt::Let {
                    name: "nodes".to_string(),
                    ty: node_list_ty.clone(),
                    init: HirExpr::ListLit {
                        elements: vec![HirExpr::NewObject {
                            class_name: "Node".to_string(),
                            class_id: 1,
                            is_structure: false,
                            num_fields: 1,
                            args: vec![],
                            has_init: false,
                        }],
                        elem_ty: node_ty.clone(),
                    },
                },
                HirStmt::For {
                    var: "n".to_string(),
                    var_ty: node_ty.clone(),
                    iterable: HirExpr::Var {
                        name: "nodes".to_string(),
                        ty: node_list_ty,
                    },
                    iter_ty: TyKind::list_of(node_ty),
                    body: vec![HirStmt::Print {
                        args: vec![HirExpr::Var {
                            name: "n".to_string(),
                            ty: TyKind::Class("Node".to_string()),
                        }],
                    }],
                },
                HirStmt::Let {
                    name: "opt_i".to_string(),
                    ty: TyKind::nullable(TyKind::Int64),
                    init: HirExpr::IntLit(0),
                },
                HirStmt::If {
                    cond: HirExpr::Binary {
                        op: BinaryOp::Ne,
                        left: Box::new(HirExpr::Var {
                            name: "opt_i".to_string(),
                            ty: TyKind::nullable(TyKind::Int64),
                        }),
                        right: Box::new(HirExpr::NoneLit),
                        ty: TyKind::Bool,
                    },
                    then_body: vec![HirStmt::Print {
                        args: vec![HirExpr::Var {
                            name: "opt_i".to_string(),
                            ty: TyKind::Int64,
                        }],
                    }],
                    elif_branches: vec![],
                    else_body: vec![],
                },
            ],
            externs: vec![],
            enums: HashMap::new(),
        };

        let mir = MirBuilder::lower_module(&hir);
        let cast_fn = mir
            .functions
            .iter()
            .find(|f| f.name == "cast_and_check")
            .expect("missing cast_and_check");
        let cast_calls = collect_runtime_calls(cast_fn);
        assert!(
            cast_calls.contains(&"talqor_str_eq"),
            "Any == String must emit talqor_str_eq: {:?}",
            cast_calls
        );
        // 2 param retains (`p` and `raw`) + 1 retain when BitCasting borrowed `p` (`(Node)(p)`),
        // and NO extra retain when BitCasting fresh temp `raw[1]`.
        assert_eq!(
            cast_calls
                .iter()
                .filter(|&&c| c == "talqor_arc_retain")
                .count(),
            3,
            "expected exact ARC retains in cast_and_check: {:?}",
            cast_calls
        );

        let main = main_function(&mir);
        let main_calls = collect_runtime_calls(main);
        assert!(main_calls.contains(&"talqor_list_push_f64"));
        assert!(main_calls.contains(&"talqor_list_set_f64"));
        assert!(main_calls.contains(&"talqor_list_get_data_f64"));
        assert!(main_calls.contains(&"talqor_write_float"));
        assert!(main_calls.contains(&"talqor_write_obj"));
        assert!(
            !main_calls.contains(&"talqor_list_get_tag"),
            "statically typed list[float] print(xs[0]) must not call talqor_list_get_tag: {:?}",
            main_calls
        );

        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func)
                .unwrap_or_else(|e| panic!("MidFunction::from_mir failed on {}: {}", func.name, e));
            let low = crate::mir::low::LowFunction::from_mid(&mid)
                .unwrap_or_else(|e| panic!("LowFunction::from_mid failed on {}: {}", func.name, e));
            low.verify()
                .unwrap_or_else(|e| panic!("LowFunction::verify failed on {}: {}", func.name, e));
        }
    }

    /// Optimize `mir` at `level`, verify every function through MidMIR + LowMIR,
    /// and execute `__talqor_main` via Cranelift `JitCompiler`, asserting that no
    /// runtime exception (`raise "..."`) was triggered.
    fn run_mir_via_jit(mut mir: MirModule, level: OptLevel) {
        optimize_module(&mut mir, OptimizeOptions::new(level))
            .unwrap_or_else(|e| panic!("optimize_module ({}) failed: {}", level.as_str(), e));
        for func in &mir.functions {
            let mid = crate::mir::mid::MidFunction::from_mir(func).unwrap_or_else(|e| {
                panic!(
                    "MidFunction::from_mir ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
            let low = crate::mir::low::LowFunction::from_mid(&mid).unwrap_or_else(|e| {
                panic!(
                    "LowFunction::from_mid ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
            low.verify().unwrap_or_else(|e| {
                panic!(
                    "LowFunction::verify ({}) failed on {}: {}",
                    level.as_str(),
                    func.name,
                    e
                )
            });
        }
        crate::runtime::talqor_clear_exception();
        let mut jit = crate::codegen::JitCompiler::new().expect("JitCompiler::new should succeed");
        jit.compile_and_run(&mir).unwrap_or_else(|e| {
            panic!("JIT compile_and_run ({}) failed: {}", level.as_str(), e)
        });
        if crate::runtime::talqor_has_exception() != 0 {
            let exc_ptr = crate::runtime::talqor_get_exception();
            let msg = if exc_ptr == 0 {
                "<null exception>".to_string()
            } else {
                unsafe { (&*(exc_ptr as *const crate::runtime::TalqorString)).value.clone() }
            };
            crate::runtime::talqor_arc_release(crate::runtime::TAG_STRING, exc_ptr);
            crate::runtime::talqor_clear_exception();
            panic!(
                "JIT execution ({}) raised exception: {}",
                level.as_str(),
                msg
            );
        }
    }

    #[test]
    fn closure_capturing_typed_class_and_list_retains_env_and_executes_jit_without_uaf() {
        let src = r#"
            class Node {
                val: int = 0
                fn _init(v: int) {
                    self.val = v
                }
            }
            fn run_closure_arc() -> int {
                let n = Node(42)
                let xs = [10, 20]
                let f = fn (delta: int) -> int {
                    return n.val + xs[0] + xs[1] + delta
                }
                let r1 = f(1)
                let r2 = f(2)
                let r3 = f(3)
                return r1 + r2 + r3 + n.val + len(xs)
            }
            let total = run_closure_arc()
            if total != 266 {
                raise "closure ARC UAF/mismatch: " + str(total)
            }
        "#;

        let base_mir = source_to_mir(src);
        let host_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "run_closure_arc")
            .expect("missing run_closure_arc");
        let host_calls = collect_runtime_calls(host_fn);
        assert!(
            host_calls.contains(&"talqor_closure_set_env_tag"),
            "ClosureCreate must emit talqor_closure_set_env_tag to retain heap captures: {:?}",
            host_calls
        );

        let mut env_tags = Vec::new();
        for block in &host_fn.blocks {
            for stmt in &block.stmts {
                if let MirStmt::Assign(_, MirRValue::RuntimeCall { func, args, .. }) = stmt {
                    if func == "talqor_closure_set_env_tag" {
                        env_tags.push(args[2].clone());
                    }
                }
            }
        }
        assert!(
            env_tags.contains(&MirOperand::ConstInt(crate::runtime::TAG_OBJECT)),
            "captured Class('Node') must register TAG_OBJECT in closure env: {:?}",
            env_tags
        );
        assert!(
            env_tags.contains(&MirOperand::ConstInt(crate::runtime::TAG_LIST)),
            "captured list[int] must register TAG_LIST in closure env: {:?}",
            env_tags
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn for_loop_over_list_retains_source_list_for_post_loop_use_across_opt_levels() {
        let src = r#"
            fn sum_and_reuse() -> int {
                let xs = [10, 20, 30]
                let s = 0
                for x in xs {
                    s = s + x
                }
                return s + len(xs) + xs[0] + xs[2]
            }
            let ans = sum_and_reuse()
            if ans != 103 {
                raise "for-loop list reuse failed: " + str(ans)
            }
        "#;

        let base_mir = source_to_mir(src);
        let sum_fn = base_mir
            .functions
            .iter()
            .find(|f| f.name == "sum_and_reuse")
            .expect("missing sum_and_reuse");
        let calls = collect_runtime_calls(sum_fn);
        let retain_pos = calls
            .iter()
            .position(|&c| c == "talqor_arc_retain")
            .expect("expected talqor_arc_retain before talqor_iter_from_list");
        let iter_pos = calls
            .iter()
            .position(|&c| c == "talqor_iter_from_list")
            .expect("expected talqor_iter_from_list");
        assert!(
            retain_pos < iter_pos,
            "lower_for must retain borrowed list before talqor_iter_from_list: {:?}",
            calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }

    #[test]
    fn scalar_nullable_tags_and_sentinels_preserve_across_fields_lists_params_returns_and_print() {
        let src = r#"
            class Box {
                val: int? = none
                weight: float? = none
                fn _init(val: int?, weight: float?) {
                    self.val = val
                    self.weight = weight
                }
            }

            class PlainBox {
                val: int? = none
                weight: float? = none
            }

            fn is_missing(x: int?) -> bool {
                return x == none
            }

            fn accept_opt(x: float?) -> str {
                if x == none {
                    return "missing"
                }
                return str(x)
            }

            fn echo_opt_float(x: float?) -> float? {
                return x
            }

            fn echo_opt_int(x: int?) -> int? {
                return x
            }

            let b = Box(0, 0.0)
            if b.val == none {
                raise "b.val (0) wrongly equaled none"
            }
            if b.weight == none {
                raise "b.weight (0.0) wrongly equaled none"
            }
            if str(b.weight) != "0.0" {
                raise "str(b.weight) expected 0.0, got " + str(b.weight)
            }

            let b_none = Box(none, none)
            if b_none.val != none {
                raise "b_none.val expected none"
            }
            if b_none.weight != none {
                raise "b_none.weight expected none"
            }
            if str(b_none.weight) != "none" {
                raise "str(b_none.weight) expected none, got " + str(b_none.weight)
            }

            let pb = PlainBox()
            if pb.val != none || pb.weight != none {
                raise "PlainBox defaults expected none"
            }
            pb.val = 0
            pb.weight = 1.5
            if pb.val == none || pb.weight == none {
                raise "PlainBox assigned (0, 1.5) wrongly equaled none"
            }
            if str(pb.weight) != "1.5" {
                raise "str(pb.weight) expected 1.5, got " + str(pb.weight)
            }
            print(pb.weight)

            let xs: list[int?] = [0, none]
            let y0 = xs[0]
            let y1 = xs[1]
            if y0 == none {
                raise "xs[0] (0) wrongly equaled none"
            }
            if y1 != none {
                raise "xs[1] (none) failed to equal none"
            }

            if is_missing(0) {
                raise "is_missing(0) wrongly returned true"
            }
            if !is_missing(none) {
                raise "is_missing(none) wrongly returned false"
            }
            if is_missing(b.val) {
                raise "is_missing(b.val) wrongly returned true"
            }
            if !is_missing(b_none.val) {
                raise "is_missing(b_none.val) wrongly returned false"
            }
            if is_missing(y0) || !is_missing(y1) {
                raise "is_missing on list[int?] elements failed"
            }

            if accept_opt(1.5) != "1.5" {
                raise "accept_opt(1.5) failed: " + accept_opt(1.5)
            }
            if accept_opt(2) != "2.0" {
                raise "accept_opt(2) failed: " + accept_opt(2)
            }
            if accept_opt(0.0) != "0.0" {
                raise "accept_opt(0.0) failed: " + accept_opt(0.0)
            }
            if accept_opt(none) != "missing" {
                raise "accept_opt(none) failed: " + accept_opt(none)
            }

            if echo_opt_float(0.0) == none || echo_opt_float(none) != none {
                raise "echo_opt_float sentinel roundtrip failed"
            }
            if echo_opt_int(0) == none || echo_opt_int(none) != none {
                raise "echo_opt_int sentinel roundtrip failed"
            }
        "#;

        let base_mir = source_to_mir(src);
        let main = main_function(&base_mir);
        let main_calls = collect_runtime_calls(main);
        assert!(
            main_calls.contains(&"talqor_obj_get_tag"),
            "FieldGet on scalar-nullable fields must emit talqor_obj_get_tag: {:?}",
            main_calls
        );
        assert!(
            main_calls.contains(&"talqor_list_get_tag"),
            "IndexGet on list[int?] must emit talqor_list_get_tag: {:?}",
            main_calls
        );
        assert!(
            main_calls.contains(&"talqor_write_tagged"),
            "print(pb.weight) on float? must emit talqor_write_tagged: {:?}",
            main_calls
        );

        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
            run_mir_via_jit(source_to_mir(src), level);
        }
    }
}
