//! Conservative interprocedural-call facts for future optimizer consumers.
//!
//! This module is analysis-only. It does not change MIR, select a backend
//! lowering, or authorize an optimization. Unknown calls stay at the
//! conservative top of the lattice until a later phase has a separately
//! qualified Foreign ABI and interprocedural contract.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::hir::TyKind;
use crate::mir::low::{
    ArgumentAccess, FunctionCallAbiSummary, ModuleCallAbiMap, ParamOwnership, ReturnOwnership,
};
use crate::mir::{
    LocalId, MirFunction, MirModule, MirOperand, MirRValue, MirStmt, MirTerminator, MirTypeLayout,
};
use crate::runtime::{
    ARC_STORE_FLAG_RETAIN_NEW, ARC_STORE_FLAG_SKIP_RELEASE_OLD, TAG_BOOL, TAG_FLOAT, TAG_INT,
    TAG_NONE,
};

use super::type_scc::TypeSccGraph;

/// The set of formal argument indices affected by a call or return.
///
/// `Unknown` is intentionally distinct from an empty set: it means the
/// analysis cannot prove which arguments are affected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArgSet {
    Known(BTreeSet<usize>),
    Unknown,
}

impl ArgSet {
    pub fn empty() -> Self {
        Self::Known(BTreeSet::new())
    }

    pub fn single(index: usize) -> Self {
        let mut indices = BTreeSet::new();
        indices.insert(index);
        Self::Known(indices)
    }

    pub const fn unknown() -> Self {
        Self::Unknown
    }

    pub const fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown)
    }

    fn is_known_empty(&self) -> bool {
        matches!(self, Self::Known(indices) if indices.is_empty())
    }

    fn union(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Known(left), Self::Known(right)) => {
                let mut merged = left.clone();
                merged.extend(right);
                Self::Known(merged)
            }
        }
    }
}

impl Default for ArgSet {
    fn default() -> Self {
        Self::empty()
    }
}

/// A single direct return-alias fact.
///
/// This is deliberately separate from [`ArgSet`]. A function can return one
/// formal parameter, no formal parameter, or an unknown value; it cannot
/// return a set of alternative aliases while remaining a precise single-value
/// fact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReturnAlias {
    Known(Option<usize>),
    Unknown,
}

impl ReturnAlias {
    pub const fn known_none() -> Self {
        Self::Known(None)
    }

    pub const fn known_parameter(index: usize) -> Self {
        Self::Known(Some(index))
    }

    pub const fn unknown() -> Self {
        Self::Unknown
    }

    pub const fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown)
    }

    fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Known(left), Self::Known(right)) if left == right => {
                Self::Known(*left)
            }
            _ => Self::Unknown,
        }
    }
}

/// Conservative effects visible at a call boundary.
///
/// `writes` tracks logical payload or escaped-state mutation rather than
/// incidental refcount traffic on read-only accessors. Explicit
/// `talqor_arc_retain` and `talqor_arc_release` calls conservatively set
/// `writes: true` to block reordering across explicit ARC barriers, whereas
/// container element loads (`talqor_*_get_data`) set `reads: true`,
/// `retains: true`, and `writes: false` because retaining the loaded element
/// does not mutate logical container state.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EffectSummary {
    pub reads: bool,
    pub writes: bool,
    pub allocates: bool,
    pub retains: bool,
    pub releases: bool,
    pub may_raise: bool,
    pub may_suspend: bool,
    pub may_capture: bool,
}

impl EffectSummary {
    pub const fn pure() -> Self {
        Self {
            reads: false,
            writes: false,
            allocates: false,
            retains: false,
            releases: false,
            may_raise: false,
            may_suspend: false,
            may_capture: false,
        }
    }

    pub const fn conservative_top() -> Self {
        Self {
            reads: true,
            writes: true,
            allocates: true,
            retains: true,
            releases: true,
            may_raise: true,
            may_suspend: true,
            may_capture: true,
        }
    }

    fn union_assign(&mut self, other: Self) {
        self.reads |= other.reads;
        self.writes |= other.writes;
        self.allocates |= other.allocates;
        self.retains |= other.retains;
        self.releases |= other.releases;
        self.may_raise |= other.may_raise;
        self.may_suspend |= other.may_suspend;
        self.may_capture |= other.may_capture;
    }
}

/// Facts inferred for a Talqor function or a runtime call surface.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallSummary {
    pub effects: EffectSummary,
    pub returns_fresh: bool,
    pub returns_alias_of: ReturnAlias,
    pub escapes_args: ArgSet,
}

impl CallSummary {
    pub fn pure() -> Self {
        Self {
            effects: EffectSummary::default(),
            returns_fresh: false,
            returns_alias_of: ReturnAlias::known_none(),
            escapes_args: ArgSet::empty(),
        }
    }

    pub fn conservative_top() -> Self {
        Self {
            effects: EffectSummary::conservative_top(),
            returns_fresh: false,
            returns_alias_of: ReturnAlias::unknown(),
            escapes_args: ArgSet::unknown(),
        }
    }

    fn add_call_effects(&mut self, effects: EffectSummary, escapes_args: ArgSet) {
        self.effects.union_assign(effects);
        self.escapes_args = self.escapes_args.union(&escapes_args);
    }
}

/// The default is conservative top so an uninitialized or future summary
/// cannot accidentally authorize an optimization.
impl Default for CallSummary {
    fn default() -> Self {
        Self::conservative_top()
    }
}

/// Analyze a module without changing it using a bottom-up call-graph SCC fixed point.
///
/// Direct calls to functions defined in `module` (and not declared in `module.externs`)
/// propagate monotone `(EffectSummary, escapes_args)` facts, plus `returns_fresh` and
/// `returns_alias_of` across acyclic SCCs. External/unknown direct calls, `ClosureCall`s,
/// and non-converging recursive SCCs remain `CallSummary::conservative_top()`.
pub fn analyze_module_summaries(module: &MirModule) -> BTreeMap<String, CallSummary> {
    let n = module.functions.len();
    if n == 0 {
        return BTreeMap::new();
    }
    let extern_names: HashSet<&str> = module.externs.iter().map(|e| e.name.as_str()).collect();
    let mut name_to_idx: HashMap<&str, usize> = HashMap::with_capacity(n);
    for (idx, func) in module.functions.iter().enumerate() {
        if !extern_names.contains(func.name.as_str()) {
            name_to_idx.entry(func.name.as_str()).or_insert(idx);
        }
    }

    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for (idx, func) in module.functions.iter().enumerate() {
        for block in &func.blocks {
            for MirStmt::Assign(_, rvalue) in &block.stmts {
                if let MirRValue::Call { func: callee, .. } = rvalue {
                    if let Some(&target) = name_to_idx.get(callee.as_str()) {
                        adj[idx].insert(target);
                    }
                }
            }
        }
    }
    let has_self_loop: Vec<bool> = (0..n).map(|i| adj[i].contains(&i)).collect();
    let adj_vec: Vec<Vec<usize>> = adj.into_iter().map(|s| s.into_iter().collect()).collect();
    let sccs = call_graph_tarjan_sccs(n, &adj_vec);

    // Seed every function at the bottom of `(EffectSummary, escapes_args)` with
    // conservative return facts (`fresh = false`, `alias = unknown`).
    let mut summaries: BTreeMap<String, CallSummary> = module
        .functions
        .iter()
        .map(|f| {
            (
                f.name.clone(),
                CallSummary {
                    effects: EffectSummary::pure(),
                    returns_fresh: false,
                    returns_alias_of: ReturnAlias::unknown(),
                    escapes_args: ArgSet::empty(),
                },
            )
        })
        .collect();

    // Tarjan emits SCCs in reverse topological order (callees before callers).
    for comp in sccs {
        let is_recursive = comp.len() >= 2 || (comp.len() == 1 && has_self_loop[comp[0]]);
        if !is_recursive {
            let func = &module.functions[comp[0]];
            let next =
                analyze_function_summary_with_callees(func, &summaries, &extern_names, true);
            summaries.insert(func.name.clone(), next);
            continue;
        }
        let max_iters = comp.len().saturating_mul(16).saturating_add(16);
        let mut converged = false;
        for _ in 0..max_iters {
            let mut changed = false;
            for &idx in &comp {
                let func = &module.functions[idx];
                let next =
                    analyze_function_summary_with_callees(func, &summaries, &extern_names, false);
                if summaries.get(&func.name) != Some(&next) {
                    summaries.insert(func.name.clone(), next);
                    changed = true;
                }
            }
            if !changed {
                converged = true;
                break;
            }
        }
        if !converged {
            for &idx in &comp {
                summaries.insert(
                    module.functions[idx].name.clone(),
                    CallSummary::conservative_top(),
                );
            }
        }
    }

    summaries
}

fn call_graph_tarjan_sccs(n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNVISITED: usize = usize::MAX;
    let mut index = vec![UNVISITED; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::with_capacity(n);
    let mut frames: Vec<(usize, usize)> = Vec::with_capacity(n);
    let mut next_index = 0usize;
    let mut out = Vec::new();

    for start in 0..n {
        if index[start] != UNVISITED {
            continue;
        }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        stack.push(start);
        on_stack[start] = true;
        frames.push((start, 0));

        while let Some((v, ei)) = frames.last_mut() {
            let v = *v;
            if *ei < adj[v].len() {
                let w = adj[v][*ei];
                *ei += 1;
                if index[w] == UNVISITED {
                    index[w] = next_index;
                    lowlink[w] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(index[w]);
                }
            } else {
                frames.pop();
                if let Some(&(parent, _)) = frames.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
                if lowlink[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(comp);
                }
            }
        }
    }
    out
}

/// Analyze a single function without changing it (direct calls remain conservative).
pub fn analyze_function_summary(function: &MirFunction) -> CallSummary {
    let empty_summaries = BTreeMap::new();
    let empty_externs = HashSet::new();
    analyze_function_summary_with_callees(function, &empty_summaries, &empty_externs, true)
}

fn analyze_function_summary_with_callees(
    function: &MirFunction,
    callee_summaries: &BTreeMap<String, CallSummary>,
    extern_names: &HashSet<&str>,
    allow_precise_returns: bool,
) -> CallSummary {
    let mut summary = CallSummary::pure();
    let mut has_conservative_top_boundary = false;
    let parameter_locals = validated_parameter_locals(function);

    for block in &function.blocks {
        for statement in &block.stmts {
            let MirStmt::Assign(_, rvalue) = statement;
            let (effects, escapes_args) = rvalue_effects_with_callees(
                function,
                parameter_locals.as_deref(),
                rvalue,
                callee_summaries,
                extern_names,
            );
            has_conservative_top_boundary |=
                effects == EffectSummary::conservative_top() && escapes_args.is_unknown();
            summary.add_call_effects(effects, escapes_args);
        }
    }

    if has_conservative_top_boundary {
        return CallSummary::conservative_top();
    }

    let return_summary = analyze_returns_with_callees(function, callee_summaries, extern_names);
    if allow_precise_returns {
        summary.returns_fresh = return_summary.returns_fresh;
        summary.returns_alias_of = return_summary.returns_alias_of;
    } else {
        summary.returns_fresh = false;
        summary.returns_alias_of = if is_pointer_or_any(&function.sig.return_ty) {
            ReturnAlias::unknown()
        } else {
            ReturnAlias::known_none()
        };
    }
    summary.escapes_args = summary.escapes_args.union(&return_summary.escapes_args);
    if !summary.escapes_args.is_known_empty() {
        summary.effects.may_capture = true;
    }
    summary
}

fn rvalue_effects_with_callees(
    enclosing_fn: &MirFunction,
    parameter_locals: Option<&[LocalId]>,
    rvalue: &MirRValue,
    callee_summaries: &BTreeMap<String, CallSummary>,
    extern_names: &HashSet<&str>,
) -> (EffectSummary, ArgSet) {
    match rvalue {
        MirRValue::Call { func, args, .. } => {
            if extern_names.contains(func.as_str()) {
                return (EffectSummary::conservative_top(), ArgSet::unknown());
            }
            let Some(callee) = callee_summaries.get(func) else {
                return (EffectSummary::conservative_top(), ArgSet::unknown());
            };
            let mapped_escapes = match &callee.escapes_args {
                ArgSet::Unknown => ArgSet::unknown(),
                ArgSet::Known(indices) => {
                    let mut acc = ArgSet::empty();
                    for &idx in indices {
                        let Some(arg) = args.get(idx) else {
                            acc = ArgSet::unknown();
                            break;
                        };
                        acc = acc.union(&operand_escape_arg_set(enclosing_fn, parameter_locals, arg));
                        if acc.is_unknown() {
                            break;
                        }
                    }
                    acc
                }
            };
            (callee.effects, mapped_escapes)
        }
        MirRValue::ClosureCall { .. } => (EffectSummary::conservative_top(), ArgSet::unknown()),
        MirRValue::RuntimeCall {
            func, args, ret_ty, ..
        } => runtime_call_effects(enclosing_fn, parameter_locals, func, args, ret_ty),
        MirRValue::PrintInt(_)
        | MirRValue::PrintFloat(_)
        | MirRValue::PrintBool(_)
        | MirRValue::PrintStr(_)
        | MirRValue::PowInt(_, _)
        | MirRValue::PowFloat(_, _) => (EffectSummary::conservative_top(), ArgSet::unknown()),
        MirRValue::StringBuilderAppendLiteral { .. } => (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        ),
        MirRValue::StrConcat(_, _) => (
            EffectSummary {
                reads: true,
                allocates: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        ),
        MirRValue::StrFromInt(_)
        | MirRValue::StrFromFloat(_)
        | MirRValue::StringLit(_)
        | MirRValue::ImmortalStringLit(_) => (
            EffectSummary {
                allocates: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        ),
        MirRValue::Use(_)
        | MirRValue::BinaryOp(_, _, _, _)
        | MirRValue::UnaryOp(_, _, _)
        | MirRValue::FuncAddr(_) => (EffectSummary::default(), ArgSet::empty()),
    }
}

fn runtime_call_effects(
    enclosing_fn: &MirFunction,
    parameter_locals: Option<&[LocalId]>,
    func: &str,
    args: &[MirOperand],
    ret_ty: &TyKind,
) -> (EffectSummary, ArgSet) {
    // Keep explicit pointer effects ahead of the coarse historical classifier.
    // In particular, `talqor_str_eq` is classified as Pure even though it
    // dereferences both string arguments, and ARC operations read before they
    // update their reference counts.
    if func == "talqor_str_eq"
        && args.len() == 2
        && matches!(ret_ty, TyKind::Bool | TyKind::Int64)
    {
        return (
            EffectSummary {
                reads: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if matches!(func, "talqor_arc_retain" | "talqor_arc_release")
        && args.len() == 2
        && *ret_ty == TyKind::Void
    {
        return (
            EffectSummary {
                reads: true,
                writes: true,
                retains: func == "talqor_arc_retain",
                releases: func == "talqor_arc_release",
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if matches!(
        func,
        "talqor_list_get_data" | "talqor_tuple_get_data" | "talqor_dict_get_data"
    ) && args.len() == 2
        && !matches!(ret_ty, TyKind::Void | TyKind::None | TyKind::Float64)
    {
        return (
            EffectSummary {
                reads: true,
                retains: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if let Some(kind) = classify_string_builder_runtime(func, args, ret_ty) {
        let writes = kind == StringBuilderOpKind::MutatingCow;
        return (
            EffectSummary {
                reads: true,
                writes,
                allocates: writes,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_ptr_offset"
        && args.len() == 2
        && *ret_ty == TyKind::Int64
    {
        return (EffectSummary::pure(), ArgSet::empty());
    }

    if func == "talqor_intrinsic_mem_load_i64"
        && args.len() == 3
        && matches!(ret_ty, TyKind::Int64 | TyKind::Bool)
    {
        return (
            EffectSummary {
                reads: true,
                may_raise: !matches!(args.get(2), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_mem_load_f64"
        && args.len() == 3
        && *ret_ty == TyKind::Float64
    {
        return (
            EffectSummary {
                reads: true,
                may_raise: !matches!(args.get(2), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_obj_load_ptr"
        && args.len() == 4
        && !matches!(ret_ty, TyKind::Void | TyKind::None | TyKind::Float64)
    {
        return (
            EffectSummary {
                reads: true,
                retains: true,
                may_raise: !matches!(args.get(3), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_mem_store_i64"
        && args.len() == 4
        && *ret_ty == TyKind::Void
    {
        return (
            EffectSummary {
                writes: true,
                may_raise: !matches!(args.get(3), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_mem_store_f64"
        && args.len() == 4
        && *ret_ty == TyKind::Void
    {
        return (
            EffectSummary {
                writes: true,
                may_raise: !matches!(args.get(3), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_obj_store_ptr"
        && args.len() == 6
        && *ret_ty == TyKind::Void
    {
        let escapes = args.get(3).map_or(ArgSet::unknown(), |op| {
            operand_escape_arg_set(enclosing_fn, parameter_locals, op)
        });
        let retains = !matches!(
            args.get(4),
            Some(MirOperand::ConstInt(f)) if (*f & ARC_STORE_FLAG_RETAIN_NEW) == 0
        );
        // Skipping old-value release still permits a moved-value drop when `base_ptr == 0`
        // (bit 0 == 0), so `releases` is only false when both bit 0 and bit 1 are set.
        let releases = !matches!(
            args.get(4),
            Some(MirOperand::ConstInt(f))
                if (*f & ARC_STORE_FLAG_RETAIN_NEW) != 0
                    && (*f & ARC_STORE_FLAG_SKIP_RELEASE_OLD) != 0
        );
        return (
            EffectSummary {
                writes: true,
                retains,
                releases,
                may_raise: !matches!(args.get(5), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_intrinsic_obj_store_any"
        && args.len() == 6
        && *ret_ty == TyKind::Void
    {
        // ABI: `(base_ptr, byte_offset, new_val, new_tag, store_flags, check_null)`.
        let is_non_arc_tag = matches!(
            args.get(3),
            Some(MirOperand::ConstInt(t)) if matches!(*t, TAG_INT | TAG_FLOAT | TAG_BOOL | TAG_NONE)
        );
        // `operand_escape_arg_set` conservatively tracks `TyKind::Int64` (erased pointers like
        // `__sret` / `ptr_offset`), so a scalar `new_val` paired with a compile-time non-ARC tag
        // does not escape, matching `talqor_intrinsic_mem_store_i64`.
        let is_scalar_val = args.get(2).is_some_and(|op| match op {
            MirOperand::Local(id) => enclosing_fn.locals.iter().any(|l| {
                l.id == *id
                    && matches!(
                        l.ty,
                        TyKind::Int64 | TyKind::Float64 | TyKind::Bool | TyKind::Void | TyKind::None
                    )
            }),
            _ => true,
        });
        let escapes = if is_non_arc_tag && is_scalar_val {
            ArgSet::empty()
        } else {
            args.get(2).map_or(ArgSet::unknown(), |op| {
                operand_escape_arg_set(enclosing_fn, parameter_locals, op)
            })
        };
        let retains = !is_non_arc_tag
            && !matches!(
                args.get(4),
                Some(MirOperand::ConstInt(f)) if (*f & ARC_STORE_FLAG_RETAIN_NEW) == 0
            );
        // Skipping old-value release still permits a moved-value drop when `base_ptr == 0`
        // (bit 0 == 0), so `releases` is only false when both bit 0 and bit 1 are set.
        let releases = !matches!(
            args.get(4),
            Some(MirOperand::ConstInt(f))
                if (*f & ARC_STORE_FLAG_RETAIN_NEW) != 0
                    && (*f & ARC_STORE_FLAG_SKIP_RELEASE_OLD) != 0
        );
        return (
            EffectSummary {
                reads: true,
                writes: true,
                retains,
                releases,
                may_raise: !matches!(args.get(5), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_intrinsic_struct_box"
        && args.len() == 2
        && *ret_ty == TyKind::Int64
    {
        let escapes = args.first().map_or(ArgSet::unknown(), |op| {
            operand_escape_arg_set(enclosing_fn, parameter_locals, op)
        });
        return (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains: true,
                may_raise: true,
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_intrinsic_struct_unbox"
        && args.len() == 3
        && *ret_ty == TyKind::Void
    {
        let escapes = match args.first() {
            Some(dst_op)
                if is_non_param_stack_buffer_operand(enclosing_fn, parameter_locals, dst_op) =>
            {
                ArgSet::empty()
            }
            _ => args.get(1).map_or(ArgSet::unknown(), |op| {
                operand_escape_arg_set(enclosing_fn, parameter_locals, op)
            }),
        };
        return (
            EffectSummary {
                reads: true,
                writes: true,
                retains: true,
                releases: true,
                may_raise: true,
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if ((func == "talqor_intrinsic_obj_alloc_fixed" && args.len() == 2)
        || (func == "talqor_intrinsic_struct_stack_alloc" && args.len() == 3))
        && matches!(ret_ty, TyKind::Int64 | TyKind::Object | TyKind::Class(_))
    {
        return (
            EffectSummary {
                writes: true,
                allocates: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_list_len_known"
        && args.len() == 1
        && *ret_ty == TyKind::Int64
    {
        return (
            EffectSummary {
                reads: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_typed_list_load_i64"
        && args.len() == 3
        && matches!(ret_ty, TyKind::Int64 | TyKind::Bool)
    {
        return (
            EffectSummary {
                reads: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_typed_list_load_f64"
        && args.len() == 3
        && *ret_ty == TyKind::Float64
    {
        return (
            EffectSummary {
                reads: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_typed_list_load_ptr"
        && args.len() == 4
        && !matches!(ret_ty, TyKind::Void | TyKind::None | TyKind::Float64)
    {
        return (
            EffectSummary {
                reads: true,
                retains: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if (func == "talqor_intrinsic_typed_list_store_i64"
        || func == "talqor_intrinsic_typed_list_store_f64")
        && args.len() == 4
        && *ret_ty == TyKind::Void
    {
        return (
            EffectSummary {
                reads: true,
                writes: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_intrinsic_typed_list_store_ptr"
        && args.len() == 6
        && *ret_ty == TyKind::Void
    {
        let escapes = args.get(3).map_or(ArgSet::unknown(), |op| {
            operand_escape_arg_set(enclosing_fn, parameter_locals, op)
        });
        let retains = !matches!(
            args.get(4),
            Some(MirOperand::ConstInt(f)) if (*f & ARC_STORE_FLAG_RETAIN_NEW) == 0
        );
        let releases = !matches!(
            args.get(4),
            Some(MirOperand::ConstInt(f))
                if (*f & ARC_STORE_FLAG_RETAIN_NEW) != 0
                    && (*f & ARC_STORE_FLAG_SKIP_RELEASE_OLD) != 0
        );
        return (
            EffectSummary {
                reads: true,
                writes: true,
                retains,
                releases,
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_typed_list_with_capacity"
        && args.len() == 2
        && (ret_ty.is_list() || *ret_ty == TyKind::Int64)
    {
        return (
            EffectSummary {
                writes: true,
                allocates: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    if (func == "talqor_typed_list_fill_i64" || func == "talqor_list_fill_dynamic")
        && args.len() == 3
        && (ret_ty.is_list() || *ret_ty == TyKind::Int64)
    {
        let is_non_arc_const_tag = matches!(
            args.first(),
            Some(MirOperand::ConstInt(tag)) if !crate::runtime::is_arc_tag(*tag)
        );
        let may_raise = !matches!(args.get(2), Some(MirOperand::ConstInt(count)) if *count >= 0);
        let escapes = if is_non_arc_const_tag {
            ArgSet::empty()
        } else {
            args.get(1).map_or(ArgSet::unknown(), |op| {
                operand_escape_arg_set(enclosing_fn, parameter_locals, op)
            })
        };
        return (
            EffectSummary {
                reads: !is_non_arc_const_tag,
                writes: true,
                allocates: true,
                retains: !is_non_arc_const_tag,
                may_raise,
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_typed_list_fill_f64"
        && args.len() == 2
        && (ret_ty.is_list() || *ret_ty == TyKind::Int64)
    {
        let may_raise = !matches!(args.get(1), Some(MirOperand::ConstInt(count)) if *count >= 0);
        return (
            EffectSummary {
                writes: true,
                allocates: true,
                may_raise,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if (func == "talqor_typed_list_push_i64" || func == "talqor_typed_list_push_f64")
        && args.len() == 2
        && *ret_ty == TyKind::Void
    {
        return (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_typed_list_push_ptr"
        && matches!(args.len(), 3 | 4)
        && *ret_ty == TyKind::Void
    {
        let escapes = args.get(2).map_or(ArgSet::unknown(), |op| {
            operand_escape_arg_set(enclosing_fn, parameter_locals, op)
        });
        let retains = !matches!(
            args.get(3),
            Some(MirOperand::ConstInt(f)) if (*f & ARC_STORE_FLAG_RETAIN_NEW) == 0
        );
        let releases = !matches!(
            args.get(3),
            Some(MirOperand::ConstInt(f)) if (*f & ARC_STORE_FLAG_RETAIN_NEW) != 0
        );
        return (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains,
                releases,
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_list_clone_to_dynamic"
        && args.len() == 1
        && (ret_ty.is_list() || *ret_ty == TyKind::Int64)
    {
        return (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_list_clone_to_typed"
        && args.len() == 2
        && (ret_ty.is_list() || *ret_ty == TyKind::Int64)
    {
        let is_non_arc_const_tag = matches!(
            args.get(1),
            Some(MirOperand::ConstInt(tag)) if *tag >= 0 && !crate::runtime::is_arc_tag(*tag)
        );
        return (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains: !is_non_arc_const_tag,
                may_raise: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_list_cast_from_tagged"
        && args.len() == 3
        && (ret_ty.is_list() || *ret_ty == TyKind::Int64)
    {
        let is_non_arc_const_tag = matches!(
            args.get(2),
            Some(MirOperand::ConstInt(tag)) if *tag >= 0 && !crate::runtime::is_arc_tag(*tag)
        );
        return (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains: !is_non_arc_const_tag,
                may_raise: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_str_byte_len"
        && args.len() == 1
        && *ret_ty == TyKind::Int64
    {
        return (
            EffectSummary {
                reads: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_str_byte_at"
        && args.len() == 2
        && *ret_ty == TyKind::Int64
    {
        return (
            EffectSummary {
                reads: true,
                may_raise: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if is_fresh_string_slice_or_char_runtime(func, args, ret_ty) {
        return (
            EffectSummary {
                reads: true,
                allocates: true,
                may_raise: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if ((func == "talqor_set_any_arg_tag" && args.len() == 2)
        || (func == "talqor_set_any_ret_tag" && args.len() == 1))
        && *ret_ty == TyKind::Void
    {
        return (
            EffectSummary {
                writes: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if ((func == "talqor_take_any_arg_tag" && args.len() == 1)
        || (func == "talqor_take_any_ret_tag" && args.is_empty()))
        && *ret_ty == TyKind::Int64
    {
        return (
            EffectSummary {
                reads: true,
                writes: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_module_const_set"
        && args.len() == 3
        && *ret_ty == TyKind::Void
    {
        let is_non_arc_const_tag = matches!(
            args.get(1),
            Some(MirOperand::ConstInt(tag)) if !crate::runtime::is_arc_tag(*tag)
        );
        let escapes = if is_non_arc_const_tag {
            ArgSet::empty()
        } else {
            args.get(2).map_or(ArgSet::unknown(), |op| {
                operand_escape_arg_set(enclosing_fn, parameter_locals, op)
            })
        };
        return (
            EffectSummary {
                writes: true,
                retains: !is_non_arc_const_tag,
                releases: true,
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_module_const_get"
        && args.len() == 1
        && !matches!(ret_ty, TyKind::Void | TyKind::None | TyKind::Float64)
    {
        return (
            EffectSummary {
                reads: true,
                retains: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_module_const_get_tag"
        && args.len() == 1
        && *ret_ty == TyKind::Int64
    {
        return (
            EffectSummary {
                reads: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_weak_downgrade"
        && args.len() == 1
        && !matches!(
            ret_ty,
            TyKind::Void | TyKind::None | TyKind::Float64 | TyKind::Bool
        )
    {
        let is_null_target = matches!(args.first(), Some(MirOperand::ConstInt(0)));
        let escapes = if is_null_target {
            ArgSet::empty()
        } else {
            args.first().map_or(ArgSet::unknown(), |op| {
                operand_escape_arg_set(enclosing_fn, parameter_locals, op)
            })
        };
        return (
            EffectSummary {
                reads: !is_null_target,
                writes: !is_null_target,
                allocates: !is_null_target,
                retains: !is_null_target,
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_weak_load"
        && args.len() == 1
        && !matches!(
            ret_ty,
            TyKind::Void | TyKind::None | TyKind::Float64 | TyKind::Bool
        )
    {
        return (
            EffectSummary {
                reads: true,
                retains: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_obj_load_weak"
        && args.len() == 3
        && !matches!(
            ret_ty,
            TyKind::Void | TyKind::None | TyKind::Float64 | TyKind::Bool
        )
    {
        return (
            EffectSummary {
                reads: true,
                retains: true,
                may_raise: !matches!(args.get(2), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_obj_store_weak"
        && args.len() == 4
        && *ret_ty == TyKind::Void
    {
        let is_null_target = matches!(args.get(2), Some(MirOperand::ConstInt(0)));
        let escapes = if is_null_target {
            ArgSet::empty()
        } else {
            args.get(2).map_or(ArgSet::unknown(), |op| {
                operand_escape_arg_set(enclosing_fn, parameter_locals, op)
            })
        };
        return (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: !is_null_target,
                retains: !is_null_target,
                releases: true,
                may_raise: !matches!(args.get(3), Some(MirOperand::ConstInt(0))),
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if (func == "talqor_task_get_local_ptr" && args.len() == 2)
        || (func == "talqor_task_get_awaiting" && args.len() == 1)
    {
        return (
            EffectSummary {
                reads: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if func == "talqor_weak_store" && args.len() >= 2 && *ret_ty == TyKind::Void {
        let mut escapes = ArgSet::empty();
        for op in &args[1..] {
            escapes = escapes.union(&operand_escape_arg_set(enclosing_fn, parameter_locals, op));
        }
        return (
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains: true,
                releases: true,
                ..EffectSummary::pure()
            },
            escapes,
        );
    }

    if func == "talqor_gc_collect"
        && args.is_empty()
        && *ret_ty == TyKind::Int64
    {
        return (
            EffectSummary {
                reads: true,
                writes: true,
                releases: true,
                ..EffectSummary::pure()
            },
            ArgSet::empty(),
        );
    }

    if is_zero_arg_allocation_constructor(func, args, ret_ty) {
        return (
            EffectSummary {
                writes: true,
                allocates: true,
                ..EffectSummary::default()
            },
            ArgSet::empty(),
        );
    }

    // Historical RuntimeEffect categories are intentionally not a contract for
    // CallSummary. Every unlisted or ABI-mismatched runtime symbol remains
    // conservative until it receives an explicit audited entry above.
    (EffectSummary::conservative_top(), ArgSet::unknown())
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ReturnFacts {
    alias: ReturnAlias,
    fresh: bool,
    escapes_args: ArgSet,
}

impl ReturnFacts {
    fn join(self, other: Self) -> Self {
        Self {
            alias: self.alias.join(&other.alias),
            fresh: self.fresh && other.fresh,
            escapes_args: self.escapes_args.union(&other.escapes_args),
        }
    }
}

fn is_pointer_or_any(ty: &TyKind) -> bool {
    ty.is_pointer() || *ty == TyKind::Any
}

fn analyze_returns_with_callees(
    function: &MirFunction,
    callee_summaries: &BTreeMap<String, CallSummary>,
    extern_names: &HashSet<&str>,
) -> CallSummary {
    if !is_pointer_or_any(&function.sig.return_ty) {
        return CallSummary::pure();
    }

    let Some(parameter_locals) = validated_parameter_locals(function) else {
        return unknown_return_summary();
    };

    let mut facts: Option<ReturnFacts> = None;

    for block in &function.blocks {
        let Some(MirTerminator::Return(operand)) = &block.terminator else {
            continue;
        };

        let path_facts = return_facts_with_callees(
            function,
            &parameter_locals,
            block,
            operand,
            callee_summaries,
            extern_names,
        );
        facts = Some(match facts {
            Some(existing) => existing.join(path_facts),
            None => path_facts,
        });
    }

    let Some(facts) = facts else {
        return unknown_return_summary();
    };
    CallSummary {
        effects: EffectSummary::default(),
        returns_fresh: facts.fresh,
        returns_alias_of: facts.alias,
        escapes_args: facts.escapes_args,
    }
}

fn unknown_return_summary() -> CallSummary {
    CallSummary {
        effects: EffectSummary::default(),
        returns_fresh: false,
        returns_alias_of: ReturnAlias::unknown(),
        escapes_args: ArgSet::unknown(),
    }
}

fn return_facts_with_callees(
    function: &MirFunction,
    parameter_locals: &[LocalId],
    block: &crate::mir::MirBlock,
    operand: &MirOperand,
    callee_summaries: &BTreeMap<String, CallSummary>,
    extern_names: &HashSet<&str>,
) -> ReturnFacts {
    let MirOperand::Local(local_id) = operand else {
        return ReturnFacts {
            alias: ReturnAlias::unknown(),
            fresh: false,
            escapes_args: ArgSet::unknown(),
        };
    };
    if !local_has_type(function, *local_id, &function.sig.return_ty) {
        return ReturnFacts {
            alias: ReturnAlias::unknown(),
            fresh: false,
            escapes_args: ArgSet::unknown(),
        };
    }

    if let Some(rvalue) = last_assignment(block, *local_id) {
        if let Some(return_facts) = rvalue_returns_alias(function, parameter_locals, rvalue) {
            return return_facts;
        }
        if let MirRValue::Call { func: callee, args, .. } = rvalue {
            if !extern_names.contains(callee.as_str()) {
                if let Some(cs) = callee_summaries.get(callee) {
                    if cs.returns_fresh && function.sig.return_ty != TyKind::Any {
                        return ReturnFacts {
                            alias: ReturnAlias::known_none(),
                            fresh: true,
                            escapes_args: ArgSet::empty(),
                        };
                    }
                    if let ReturnAlias::Known(Some(j)) = cs.returns_alias_of {
                        if let Some(arg) = args.get(j) {
                            let alias = pointer_parameter_index_from_operand(
                                function,
                                parameter_locals,
                                arg,
                            )
                            .map_or(ReturnAlias::unknown(), ReturnAlias::known_parameter);
                            let escapes_args = operand_escape_arg_set(
                                function,
                                Some(parameter_locals),
                                arg,
                            );
                            return ReturnFacts {
                                alias,
                                fresh: false,
                                escapes_args,
                            };
                        }
                    }
                }
            }
        }
        if rvalue_returns_fresh(rvalue, &function.sig.return_ty) {
            return ReturnFacts {
                alias: ReturnAlias::known_none(),
                fresh: true,
                escapes_args: ArgSet::empty(),
            };
        }
        return ReturnFacts {
            alias: ReturnAlias::unknown(),
            fresh: false,
            escapes_args: ArgSet::unknown(),
        };
    }

    if local_is_assigned(function, *local_id) {
        return ReturnFacts {
            alias: ReturnAlias::unknown(),
            fresh: false,
            escapes_args: ArgSet::unknown(),
        };
    }

    let Some(parameter) = pointer_parameter_index(function, parameter_locals, *local_id) else {
        return ReturnFacts {
            alias: ReturnAlias::unknown(),
            fresh: false,
            escapes_args: ArgSet::unknown(),
        };
    };
    ReturnFacts {
        alias: ReturnAlias::known_parameter(parameter),
        fresh: false,
        escapes_args: ArgSet::single(parameter),
    }
}

fn last_assignment<'a>(
    block: &'a crate::mir::MirBlock,
    local_id: LocalId,
) -> Option<&'a MirRValue> {
    block.stmts.iter().rev().find_map(|statement| {
        let MirStmt::Assign(destination, rvalue) = statement;
        (*destination == local_id).then_some(rvalue)
    })
}

fn local_has_type(function: &MirFunction, local_id: LocalId, expected: &TyKind) -> bool {
    let mut matching = function.locals.iter().filter(|local| local.id == local_id);
    matches!(matching.next(), Some(local) if &local.ty == expected) && matching.next().is_none()
}

fn local_is_assigned(function: &MirFunction, local_id: LocalId) -> bool {
    function.blocks.iter().any(|block| {
        block.stmts.iter().any(
            |statement| matches!(statement, MirStmt::Assign(destination, _) if *destination == local_id),
        )
    })
}

fn rvalue_returns_alias(
    function: &MirFunction,
    parameter_locals: &[LocalId],
    rvalue: &MirRValue,
) -> Option<ReturnFacts> {
    match rvalue {
        MirRValue::Use(operand) => {
            let (alias, escapes_args) =
                match pointer_parameter_index_from_operand(function, parameter_locals, operand) {
                    Some(index) => (ReturnAlias::known_parameter(index), ArgSet::single(index)),
                    None => (ReturnAlias::unknown(), ArgSet::unknown()),
                };
            Some(ReturnFacts {
                alias,
                fresh: false,
                escapes_args,
            })
        }
        MirRValue::RuntimeCall {
            func, args, ret_ty, ..
        } if ret_ty == &function.sig.return_ty => {
            let kind = classify_string_builder_runtime(func, args, ret_ty)?;
            let builder = args.first()?;
            let param_idx =
                pointer_parameter_index_from_operand(function, parameter_locals, builder);
            let (alias, escapes_args) = match (kind, param_idx) {
                (StringBuilderOpKind::FinishMustAlias, Some(index)) => {
                    (ReturnAlias::known_parameter(index), ArgSet::single(index))
                }
                // CoW mutating intrinsics call `mutable_builder(builder)`, which allocates
                // a new `TalqorString` when `builder` is an immortal string literal. They
                // therefore cannot guarantee a must-alias return, though `args[0]` is still
                // the sole parameter that can escape through the returned handle.
                (StringBuilderOpKind::MutatingCow, Some(index)) => {
                    (ReturnAlias::unknown(), ArgSet::single(index))
                }
                (_, None) => (ReturnAlias::unknown(), ArgSet::unknown()),
            };
            Some(ReturnFacts {
                alias,
                fresh: false,
                escapes_args,
            })
        }
        MirRValue::StringBuilderAppendLiteral { builder, .. }
            if function.sig.return_ty == TyKind::String =>
        {
            let escapes_args =
                pointer_parameter_index_from_operand(function, parameter_locals, builder)
                    .map_or(ArgSet::unknown(), ArgSet::single);
            Some(ReturnFacts {
                alias: ReturnAlias::unknown(),
                fresh: false,
                escapes_args,
            })
        }
        _ => None,
    }
}

fn is_boxed_object_return_ty(ty: &TyKind) -> bool {
    match ty {
        TyKind::Object | TyKind::Class(_) => true,
        TyKind::Nullable(inner) => matches!(inner.as_ref(), TyKind::Object | TyKind::Class(_)),
        _ => false,
    }
}

fn rvalue_returns_fresh(rvalue: &MirRValue, enclosing_return_ty: &TyKind) -> bool {
    match rvalue {
        MirRValue::RuntimeCall {
            func, args, ret_ty, ..
        } => {
            if func == "talqor_intrinsic_obj_alloc_fixed"
                && args.len() == 2
                && matches!(enclosing_return_ty, TyKind::Object | TyKind::Class(_))
                && (*ret_ty == TyKind::Int64 || ret_ty == enclosing_return_ty)
            {
                return true;
            }
            if func == "talqor_intrinsic_struct_box"
                && args.len() == 2
                && is_boxed_object_return_ty(enclosing_return_ty)
                && *ret_ty == TyKind::Int64
            {
                return true;
            }
            if is_fresh_typed_list_constructor(func, args)
                && enclosing_return_ty.is_list()
                && (*ret_ty == TyKind::Int64 || ret_ty == enclosing_return_ty)
            {
                return true;
            }
            if is_fresh_string_slice_or_char_runtime(func, args, ret_ty)
                && *enclosing_return_ty == TyKind::String
            {
                return true;
            }
            ret_ty.is_pointer()
                && ret_ty == enclosing_return_ty
                && runtime_returns_fresh(func, args, ret_ty)
        }
        MirRValue::StrFromInt(_)
        | MirRValue::StrFromFloat(_)
        | MirRValue::StrConcat(_, _)
        | MirRValue::StringLit(_) => *enclosing_return_ty == TyKind::String,
        _ => false,
    }
}

fn validated_parameter_locals(function: &MirFunction) -> Option<Vec<LocalId>> {
    let mut ids = BTreeSet::new();
    for local in &function.locals {
        if !ids.insert(local.id) {
            return None;
        }
    }

    let mut parameter_locals = Vec::with_capacity(function.sig.params.len());
    for (index, parameter_ty) in function.sig.params.iter().enumerate() {
        let local = function.locals.get(index)?;
        let expected_id = index as LocalId;
        if local.id != expected_id || &local.ty != parameter_ty {
            return None;
        }
        parameter_locals.push(local.id);
    }
    Some(parameter_locals)
}

fn pointer_parameter_index(
    function: &MirFunction,
    parameter_locals: &[LocalId],
    local_id: LocalId,
) -> Option<usize> {
    parameter_locals.iter().enumerate().find_map(|(index, id)| {
        (*id == local_id && function.sig.params[index].is_pointer()).then_some(index)
    })
}

fn pointer_parameter_index_from_operand(
    function: &MirFunction,
    parameter_locals: &[LocalId],
    operand: &MirOperand,
) -> Option<usize> {
    let MirOperand::Local(local_id) = operand else {
        return None;
    };
    if local_is_assigned(function, *local_id) {
        return None;
    }
    pointer_parameter_index(function, parameter_locals, *local_id)
}

fn is_non_param_stack_buffer_operand(
    function: &MirFunction,
    parameter_locals: Option<&[LocalId]>,
    operand: &MirOperand,
) -> bool {
    match operand {
        MirOperand::ConstInt(_) | MirOperand::ConstFloat(_) | MirOperand::ConstBool(_) => true,
        MirOperand::Local(local_id) => {
            let Some(param_locals) = parameter_locals else {
                return false;
            };
            if param_locals.contains(local_id) || (*local_id as usize) < function.sig.params.len() {
                return false;
            }
            for block in &function.blocks {
                for MirStmt::Assign(dst, rvalue) in &block.stmts {
                    if dst == local_id {
                        let is_stack_alloc = matches!(
                            rvalue,
                            MirRValue::RuntimeCall { func, args, .. }
                                if func == "talqor_intrinsic_struct_stack_alloc" && args.len() == 3
                        );
                        if !is_stack_alloc {
                            return false;
                        }
                    }
                }
            }
            true
        }
    }
}

fn stack_unbox_sources_escape_arg_set(
    function: &MirFunction,
    parameter_locals: Option<&[LocalId]>,
    stack_local: LocalId,
    active: &mut BTreeSet<LocalId>,
) -> ArgSet {
    let mut acc = ArgSet::empty();
    for block in &function.blocks {
        for MirStmt::Assign(_, rvalue) in &block.stmts {
            if let MirRValue::RuntimeCall { func, args, .. } = rvalue {
                if func == "talqor_intrinsic_struct_unbox"
                    && args.len() == 3
                    && args.first() == Some(&MirOperand::Local(stack_local))
                {
                    let src_escapes = args.get(1).map_or(ArgSet::unknown(), |src| {
                        operand_escape_arg_set_inner(function, parameter_locals, src, active)
                    });
                    acc = acc.union(&src_escapes);
                    if acc.is_unknown() {
                        return ArgSet::unknown();
                    }
                }
            }
        }
    }
    acc
}

fn operand_escape_arg_set(
    function: &MirFunction,
    parameter_locals: Option<&[LocalId]>,
    operand: &MirOperand,
) -> ArgSet {
    operand_escape_arg_set_inner(function, parameter_locals, operand, &mut BTreeSet::new())
}

fn operand_escape_arg_set_inner(
    function: &MirFunction,
    parameter_locals: Option<&[LocalId]>,
    operand: &MirOperand,
    active: &mut BTreeSet<LocalId>,
) -> ArgSet {
    let MirOperand::Local(local_id) = operand else {
        return ArgSet::empty();
    };
    let Some(param_locals) = parameter_locals else {
        return ArgSet::unknown();
    };
    if !active.insert(*local_id) {
        return ArgSet::unknown();
    }

    let param_index = param_locals.iter().position(|&id| id == *local_id);
    let mut defs = Vec::new();
    for block in &function.blocks {
        for MirStmt::Assign(dst, rvalue) in &block.stmts {
            if *dst == *local_id {
                defs.push(rvalue);
            }
        }
    }

    let result = if defs.is_empty() {
        match param_index {
            Some(idx) => {
                let param_ty = &function.sig.params[idx];
                if matches!(
                    param_ty,
                    TyKind::Float64 | TyKind::Bool | TyKind::Void | TyKind::None
                ) {
                    ArgSet::empty()
                } else {
                    ArgSet::single(idx)
                }
            }
            None if (*local_id as usize) < function.sig.params.len() => ArgSet::unknown(),
            None => stack_unbox_sources_escape_arg_set(
                function,
                parameter_locals,
                *local_id,
                active,
            ),
        }
    } else {
        let mut acc = match param_index {
            Some(idx) => ArgSet::single(idx),
            None if (*local_id as usize) < function.sig.params.len() => {
                active.remove(local_id);
                return ArgSet::unknown();
            }
            None => ArgSet::empty(),
        };

        for rvalue in defs {
            let def_escapes = match rvalue {
                MirRValue::Use(src) => {
                    operand_escape_arg_set_inner(function, parameter_locals, src, active)
                }
                MirRValue::StringLit(_)
                | MirRValue::ImmortalStringLit(_)
                | MirRValue::StrFromInt(_)
                | MirRValue::StrFromFloat(_)
                | MirRValue::StrConcat(_, _) => ArgSet::empty(),
                MirRValue::RuntimeCall {
                    func, args, ret_ty, ..
                } => {
                    if func == "talqor_intrinsic_obj_alloc_fixed" && args.len() == 2 {
                        ArgSet::empty()
                    } else if func == "talqor_intrinsic_struct_stack_alloc" && args.len() == 3 {
                        stack_unbox_sources_escape_arg_set(
                            function,
                            parameter_locals,
                            *local_id,
                            active,
                        )
                    } else if func == "talqor_intrinsic_struct_box"
                        && args.len() == 2
                        && *ret_ty == TyKind::Int64
                    {
                        operand_escape_arg_set_inner(function, parameter_locals, &args[0], active)
                    } else if (func == "talqor_typed_list_with_capacity"
                        || func == "talqor_typed_list_fill_f64")
                        && args.len() == 2
                    {
                        ArgSet::empty()
                    } else if (func == "talqor_typed_list_fill_i64"
                        || func == "talqor_list_fill_dynamic")
                        && args.len() == 3
                    {
                        let is_non_arc = matches!(
                            args.first(),
                            Some(MirOperand::ConstInt(tag)) if !crate::runtime::is_arc_tag(*tag)
                        );
                        if is_non_arc {
                            ArgSet::empty()
                        } else {
                            operand_escape_arg_set_inner(
                                function,
                                parameter_locals,
                                &args[1],
                                active,
                            )
                        }
                    } else if is_fresh_string_slice_or_char_runtime(func, args, ret_ty) {
                        ArgSet::empty()
                    } else if func == "talqor_module_const_get"
                        && args.len() == 1
                        && !matches!(ret_ty, TyKind::Void | TyKind::None | TyKind::Float64)
                    {
                        ArgSet::empty()
                    } else if func == "talqor_weak_downgrade" && args.len() == 1 {
                        operand_escape_arg_set_inner(
                            function,
                            parameter_locals,
                            &args[0],
                            active,
                        )
                    } else if is_zero_arg_allocation_constructor(func, args, ret_ty) {
                        ArgSet::empty()
                    } else {
                        ArgSet::unknown()
                    }
                }
                _ => ArgSet::unknown(),
            };
            acc = acc.union(&def_escapes);
            if acc.is_unknown() {
                break;
            }
        }
        acc
    };

    active.remove(local_id);
    result
}

/// Computes the Milestone 3B `ModuleCallAbiMap` for `module` (ADR 0014 §4.2, `#43`–`#45`).
///
/// Produces default `Borrowed`/`None` `param_ownership` (which `MidArcOptPass` upgrades to
/// `Move` on promoted internal parameters while clearing `param_no_header_writes[i]`),
/// conservative `ArgumentAccess` (`Capture` for `TyKind::Any`, escaping, or unknown calls),
/// strict `param_no_header_writes` (forbidding any reachable `writes`/`retains`/`releases`/
/// `may_suspend`/`may_capture`, and any `allocates` when `param[i]` is cycle-capable in
/// `sccs`), `ReturnOwnership`, and `is_internal_direct_only`.
pub fn compute_module_call_abis(module: &MirModule, sccs: &TypeSccGraph) -> ModuleCallAbiMap {
    let summaries = analyze_module_summaries(module);
    let extern_names: HashSet<&str> = module.externs.iter().map(|e| e.name.as_str()).collect();
    let mut func_addr_targets: HashSet<String> = HashSet::new();
    for func in &module.functions {
        for block in &func.blocks {
            for MirStmt::Assign(_, rvalue) in &block.stmts {
                if let MirRValue::FuncAddr(name) = rvalue {
                    func_addr_targets.insert(name.clone());
                }
            }
        }
    }

    let all_fn_names: HashSet<&str> = module.functions.iter().map(|f| f.name.as_str()).collect();
    // Direct per-parameter read/write scan (propagated conservatively via `summary.effects`).
    let mut abi_map = ModuleCallAbiMap::new();
    for func in &module.functions {
        let summary = summaries
            .get(&func.name)
            .cloned()
            .unwrap_or_else(CallSummary::conservative_top);
        let layouts = &module.type_layouts;
        let is_sret = func.locals.first().is_some_and(|l| l.name == "__sret")
            || (!func.is_closure_body
                && !func.is_async_resume
                && abi_is_value_struct(&func.sig.return_ty, layouts));
        let is_async_ctor = all_fn_names.contains(format!("{}__resume", func.name).as_str());
        let is_internal_direct_only = func.name != "__talqor_main"
            && !func.is_closure_body
            && !func.is_async_resume
            && !is_async_ctor
            && !is_sret
            && !func.blocks.is_empty()
            && !extern_names.contains(func.name.as_str())
            && !func_addr_targets.contains(&func.name);

        let param_count = func.sig.params.len();
        let mut param_access = Vec::with_capacity(param_count);
        let mut param_ownership = Vec::with_capacity(param_count);
        let mut param_no_header_writes = Vec::with_capacity(param_count);

        for (i, ty) in func.sig.params.iter().enumerate() {
            let pid = i as LocalId;
            if func.locals.get(i).is_some_and(|l| l.name == "__sret") {
                // `__sret` is typed `TyKind::Int64` (`mir/mod.rs:853-855`); never classify it
                // as `ArgumentAccess::None` (`#126` A1).
                param_access.push(ArgumentAccess::Capture);
                param_ownership.push(ParamOwnership::None);
                param_no_header_writes.push(false);
                continue;
            }
            if *ty == TyKind::Any {
                param_access.push(ArgumentAccess::Capture);
                param_ownership.push(ParamOwnership::None);
                param_no_header_writes.push(false);
                continue;
            }
            if !ty.is_pointer() {
                param_access.push(ArgumentAccess::None);
                param_ownership.push(ParamOwnership::None);
                param_no_header_writes.push(false);
                continue;
            }

            let is_value_struct = abi_is_value_struct(ty, layouts);
            param_ownership.push(if is_value_struct {
                ParamOwnership::None
            } else {
                ParamOwnership::Borrowed
            });
            let escapes = match &summary.escapes_args {
                ArgSet::Unknown => true,
                ArgSet::Known(set) => set.contains(&i),
            } || param_may_leak_pointer_bits(func, pid);

            let access = if escapes || local_is_assigned(func, pid) {
                ArgumentAccess::Capture
            } else {
                match (summary.effects.reads, summary.effects.writes) {
                    (false, false) => ArgumentAccess::None,
                    (true, false) => ArgumentAccess::Read,
                    (false, true) => ArgumentAccess::Write,
                    (true, true) => ArgumentAccess::ReadWrite,
                }
            };
            let no_header_writes = !is_value_struct
                && matches!(access, ArgumentAccess::Read | ArgumentAccess::None)
                && !summary.effects.writes
                && !summary.effects.retains
                && !summary.effects.releases
                && !summary.effects.may_suspend
                && !summary.effects.may_capture
                && (!summary.effects.allocates || !sccs.is_type_cyclic(ty));

            param_access.push(access);
            param_no_header_writes.push(no_header_writes);
        }

        let return_ownership = if abi_is_value_struct(&func.sig.return_ty, layouts)
            || !is_pointer_or_any(&func.sig.return_ty)
        {
            ReturnOwnership::None
        } else if func.sig.return_ty == TyKind::Any {
            ReturnOwnership::Owned
        } else if let Some(borrowed_idx) = detect_borrowed_getter_return(func) {
                ReturnOwnership::Borrowed {
                    param_index: borrowed_idx,
                }
            } else if summary.returns_fresh {
                ReturnOwnership::Fresh
            } else {
                ReturnOwnership::Owned
            };

        abi_map.insert(
            func.name.clone(),
            FunctionCallAbiSummary {
                param_access,
                param_ownership,
                param_no_header_writes,
                return_ownership,
                is_internal_direct_only,
            },
        );
    }

    abi_map
}

fn abi_is_value_struct(ty: &TyKind, layouts: &BTreeMap<String, MirTypeLayout>) -> bool {
    matches!(ty, TyKind::Class(name) if layouts.get(name).is_some_and(|l| l.is_structure))
}

fn param_may_leak_pointer_bits(func: &MirFunction, pid: LocalId) -> bool {
    let uses = |op: &MirOperand| matches!(op, MirOperand::Local(id) if *id == pid);
    for block in &func.blocks {
        for MirStmt::Assign(_, rvalue) in &block.stmts {
            match rvalue {
                MirRValue::Use(op) if uses(op) => return true,
                MirRValue::BinaryOp(op, l, r, _) if uses(l) || uses(r) => {
                    let is_null_cmp = matches!(
                        op,
                        crate::ast::BinaryOp::Eq | crate::ast::BinaryOp::Ne
                    ) && (matches!(l, MirOperand::ConstInt(0))
                        || matches!(r, MirOperand::ConstInt(0)));
                    if !is_null_cmp {
                        return true;
                    }
                }
                MirRValue::UnaryOp(_, op, _)
                | MirRValue::PrintInt(op)
                | MirRValue::PrintFloat(op)
                | MirRValue::PrintBool(op)
                | MirRValue::PrintStr(op)
                | MirRValue::StrFromInt(op)
                | MirRValue::StrFromFloat(op)
                    if uses(op) =>
                {
                    return true;
                }
                MirRValue::RuntimeCall { func: name, args, .. }
                    if name == "talqor_intrinsic_ptr_offset" && args.iter().any(uses) =>
                {
                    return true;
                }
                MirRValue::ClosureCall { closure, args, .. }
                    if uses(closure) || args.iter().any(uses) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

fn detect_borrowed_getter_return(func: &MirFunction) -> Option<Option<usize>> {
    let mut found: Option<Option<usize>> = None;
    for block in &func.blocks {
        let Some(MirTerminator::Return(MirOperand::Local(ret_id))) = &block.terminator else {
            continue;
        };
        let Some(MirRValue::RuntimeCall { func: name, args, .. }) =
            last_assignment(block, *ret_id)
        else {
            continue;
        };
        if matches!(
            name.as_str(),
            "talqor_task_get_local_ptr" | "talqor_task_get_awaiting"
        ) {
            let pid = match args.first() {
                Some(MirOperand::Local(p)) if (*p as usize) < func.sig.params.len() => {
                    Some(*p as usize)
                }
                _ => None,
            };
            found = Some(match found {
                None => pid,
                Some(prev) if prev == pid => prev,
                Some(_) => None,
            });
        }
    }
    found
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StringBuilderOpKind {
    FinishMustAlias,
    MutatingCow,
}

fn classify_string_builder_runtime(
    func: &str,
    args: &[MirOperand],
    ret_ty: &TyKind,
) -> Option<StringBuilderOpKind> {
    if *ret_ty != TyKind::String {
        return None;
    }
    let (expected_arity, kind) = match func {
        "talqor_intrinsic_string_builder_finish" => (1, StringBuilderOpKind::FinishMustAlias),
        "talqor_intrinsic_string_builder_clear" => (1, StringBuilderOpKind::MutatingCow),
        "talqor_intrinsic_string_builder_append_value"
        | "talqor_intrinsic_string_builder_append_int"
        | "talqor_intrinsic_string_builder_append_float"
        | "talqor_intrinsic_string_builder_append_bool" => (2, StringBuilderOpKind::MutatingCow),
        "talqor_intrinsic_string_builder_append_literal" => (3, StringBuilderOpKind::MutatingCow),
        "talqor_intrinsic_string_builder_append_decorated_int" => {
            (6, StringBuilderOpKind::MutatingCow)
        }
        _ => return None,
    };
    (args.len() == expected_arity).then_some(kind)
}

fn is_zero_arg_allocation_constructor(func: &str, args: &[MirOperand], ret_ty: &TyKind) -> bool {
    args.is_empty()
        && match func {
            "talqor_list_new" => ret_ty.is_list(),
            "talqor_dict_new" => *ret_ty == TyKind::Dict,
            "talqor_vec_new" => *ret_ty == TyKind::Vector,
            _ => false,
        }
}

fn is_fresh_typed_list_constructor(func: &str, args: &[MirOperand]) -> bool {
    matches!(
        (func, args.len()),
        ("talqor_typed_list_with_capacity", 2)
            | ("talqor_typed_list_fill_i64", 3)
            | ("talqor_typed_list_fill_f64", 2)
            | ("talqor_list_fill_dynamic", 3)
            | ("talqor_list_clone_to_dynamic", 1)
            | ("talqor_list_clone_to_typed", 2)
    )
}

fn is_fresh_string_slice_or_char_runtime(
    func: &str,
    args: &[MirOperand],
    ret_ty: &TyKind,
) -> bool {
    ((func == "talqor_str_byte_slice" && args.len() == 3)
        || (func == "talqor_str_byte_slice_checked" && args.len() == 3)
        || (func == "talqor_str_char_at" && args.len() == 2))
        && matches!(ret_ty, TyKind::String | TyKind::Int64)
}

// Only audited runtime allocation helpers with matching return ABI can reach
// return-summary analysis without hitting the conservative-top boundary in
// `runtime_call_effects`.
fn runtime_returns_fresh(func: &str, args: &[MirOperand], ret_ty: &TyKind) -> bool {
    is_zero_arg_allocation_constructor(func, args, ret_ty)
        || is_fresh_string_slice_or_char_runtime(func, args, ret_ty)
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeSet, HashSet};

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirLocal};

    use super::*;

    fn function(
        name: &str,
        params: Vec<TyKind>,
        return_ty: TyKind,
        locals: Vec<MirLocal>,
        stmts: Vec<MirStmt>,
        terminator: MirTerminator,
    ) -> MirFunction {
        MirFunction {
            name: name.to_string(),
            sig: MirFuncSig { params, return_ty },
            locals,
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: Some(terminator),
            }],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        }
    }

    fn local(id: LocalId, name: &str, ty: TyKind) -> MirLocal {
        MirLocal {
            id,
            name: name.to_string(),
            ty,
        }
    }

    fn assert_top(summary: &CallSummary) {
        assert_eq!(summary.effects, EffectSummary::conservative_top());
        assert!(summary.returns_alias_of.is_unknown());
        assert!(summary.escapes_args.is_unknown());
        assert!(!summary.returns_fresh);
    }

    fn assert_unknown_return(summary: &CallSummary) {
        assert_eq!(summary.returns_alias_of, ReturnAlias::unknown());
        assert!(summary.escapes_args.is_unknown());
        assert!(!summary.returns_fresh);
    }

    #[test]
    fn user_calls_are_conservative_top() {
        let function = function(
            "caller",
            vec![],
            TyKind::Int64,
            vec![local(0, "result", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::Call {
                    func: "callee".to_string(),
                    args: vec![],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        assert_top(&analyze_function_summary(&function));
    }

    #[test]
    fn direct_module_calls_propagate_callee_summary_and_extern_remains_top() {
        let callee = function(
            "callee",
            vec![],
            TyKind::Int64,
            vec![local(0, "result", TyKind::Int64)],
            vec![],
            MirTerminator::Return(MirOperand::ConstInt(1)),
        );
        let caller = function(
            "caller",
            vec![],
            TyKind::Int64,
            vec![local(0, "result", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::Call {
                    func: "callee".to_string(),
                    args: vec![],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let ext_caller = function(
            "ext_caller",
            vec![],
            TyKind::Int64,
            vec![local(0, "result", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::Call {
                    func: "missing_ext".to_string(),
                    args: vec![],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let module = MirModule {
            functions: vec![callee, caller, ext_caller],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let summaries = analyze_module_summaries(&module);
        assert_eq!(
            summaries.get("caller").expect("caller summary").effects,
            EffectSummary::pure()
        );
        assert_top(summaries.get("ext_caller").expect("ext_caller summary"));
    }

    #[test]
    fn closure_calls_are_conservative_top() {
        let function = function(
            "caller",
            vec![TyKind::Closure],
            TyKind::Int64,
            vec![
                local(0, "closure", TyKind::Closure),
                local(1, "result", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::ClosureCall {
                    closure: MirOperand::Local(0),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );

        assert_top(&analyze_function_summary(&function));
    }

    #[test]
    fn unknown_runtime_calls_are_conservative_top() {
        let function = function(
            "caller",
            vec![],
            TyKind::Int64,
            vec![local(0, "result", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "unknown_runtime".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        assert_top(&analyze_function_summary(&function));
    }

    #[test]
    fn historically_pure_runtime_calls_are_conservative_top() {
        let function = function(
            "abs",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "input", TyKind::Int64),
                local(1, "result", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_math_abs_i64".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );

        assert_top(&analyze_function_summary(&function));
    }

    #[test]
    fn allocation_is_not_an_alias_and_uses_explicit_fresh_whitelist() {
        let function = function(
            "new_list",
            vec![],
            TyKind::untyped_list(),
            vec![local(0, "result", TyKind::untyped_list())],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_list_new".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::untyped_list(),
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        let summary = analyze_function_summary(&function);
        assert!(summary.effects.allocates);
        assert!(summary.returns_fresh);
        assert_eq!(summary.returns_alias_of, ReturnAlias::known_none());
        assert_eq!(summary.escapes_args, ArgSet::empty());
    }

    #[test]
    fn wrong_runtime_return_type_is_not_fresh() {
        let function = function(
            "wrong_type",
            vec![],
            TyKind::untyped_list(),
            vec![local(0, "result", TyKind::untyped_list())],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_list_new".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        let summary = analyze_function_summary(&function);
        assert!(summary.effects.allocates);
        assert_unknown_return(&summary);
    }

    #[test]
    fn retain_and_release_are_recorded_separately() {
        let function = function(
            "arc",
            vec![TyKind::String],
            TyKind::Void,
            vec![local(0, "text", TyKind::String), local(1, "anchor", TyKind::Int64)],
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_retain".to_string(),
                        args: vec![MirOperand::ConstInt(0), MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_arc_release".to_string(),
                        args: vec![MirOperand::ConstInt(0), MirOperand::Local(0)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            MirTerminator::ReturnVoid,
        );

        let summary = analyze_function_summary(&function);
        assert!(summary.effects.reads);
        assert!(summary.effects.writes);
        assert!(summary.effects.retains);
        assert!(summary.effects.releases);
        assert!(!summary.effects.may_capture);
        assert_eq!(summary.escapes_args, ArgSet::empty());
    }

    #[test]
    fn task_runtime_calls_remain_conservative_about_suspend_and_capture() {
        let function = function(
            "poll",
            vec![TyKind::Task],
            TyKind::Int64,
            vec![local(0, "task", TyKind::Task), local(1, "result", TyKind::Int64)],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_task_poll".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );

        let summary = analyze_function_summary(&function);
        assert!(summary.effects.may_suspend);
        assert!(summary.effects.may_capture);
        assert!(summary.effects.may_raise);
        assert!(summary.escapes_args.is_unknown());
    }

    #[test]
    fn pointer_parameter_return_is_an_explicit_alias_and_escape() {
        let function = function(
            "identity",
            vec![TyKind::String],
            TyKind::String,
            vec![local(0, "text", TyKind::String)],
            vec![],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        let summary = analyze_function_summary(&function);
        assert_eq!(summary.returns_alias_of, ReturnAlias::known_parameter(0));
        assert_eq!(summary.escapes_args, ArgSet::single(0));
        assert!(summary.effects.may_capture);
        assert!(!summary.returns_fresh);
    }

    #[test]
    fn conflicting_return_aliases_join_to_unknown() {
        let function = MirFunction {
            name: "choose".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::String, TyKind::String],
                return_ty: TyKind::String,
            },
            locals: vec![
                local(0, "left", TyKind::String),
                local(1, "right", TyKind::String),
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        let summary = analyze_function_summary(&function);
        assert_eq!(summary.returns_alias_of, ReturnAlias::unknown());
        let mut expected_escapes = BTreeSet::new();
        expected_escapes.insert(0);
        expected_escapes.insert(1);
        assert_eq!(summary.escapes_args, ArgSet::Known(expected_escapes));
        assert!(!summary.returns_fresh);
    }

    #[test]
    fn parameter_overwritten_in_another_block_is_not_reported_as_an_alias() {
        let function = MirFunction {
            name: "overwritten_parameter".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::String],
                return_ty: TyKind::String,
            },
            locals: vec![local(0, "value", TyKind::String)],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::StringLit("replacement".to_string()),
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(0))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        assert_unknown_return(&analyze_function_summary(&function));
    }

    #[test]
    fn copy_of_parameter_overwritten_in_another_block_is_not_an_alias() {
        let function = MirFunction {
            name: "copy_overwritten_parameter".to_string(),
            sig: MirFuncSig {
                params: vec![TyKind::String],
                return_ty: TyKind::String,
            },
            locals: vec![
                local(0, "value", TyKind::String),
                local(1, "copy", TyKind::String),
            ],
            blocks: vec![
                MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign(
                        0,
                        MirRValue::StringLit("replacement".to_string()),
                    )],
                    terminator: Some(MirTerminator::Goto(1)),
                },
                MirBlock {
                    id: 1,
                    stmts: vec![MirStmt::Assign(
                        1,
                        MirRValue::Use(MirOperand::Local(0)),
                    )],
                    terminator: Some(MirTerminator::Return(MirOperand::Local(1))),
                },
            ],
            is_closure_body: false,
            is_async_resume: false,
            moved_locals: HashSet::new(),
        };

        assert_unknown_return(&analyze_function_summary(&function));
    }

    #[test]
    fn fresh_call_with_mismatched_return_local_type_is_unknown() {
        let function = function(
            "mismatched_return_local",
            vec![],
            TyKind::untyped_list(),
            vec![local(0, "result", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_list_new".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::untyped_list(),
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        assert_unknown_return(&analyze_function_summary(&function));
    }

    #[test]
    fn invalid_parameter_local_type_is_unknown() {
        let function = function(
            "invalid_type",
            vec![TyKind::String],
            TyKind::String,
            vec![local(0, "value", TyKind::Int64)],
            vec![],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        assert_unknown_return(&analyze_function_summary(&function));
    }

    #[test]
    fn gapped_parameter_local_ids_are_unknown() {
        let function = function(
            "gapped",
            vec![TyKind::String],
            TyKind::String,
            vec![local(1, "value", TyKind::String)],
            vec![],
            MirTerminator::Return(MirOperand::Local(1)),
        );

        assert_unknown_return(&analyze_function_summary(&function));
    }

    #[test]
    fn reordered_parameter_locals_are_unknown() {
        let function = function(
            "reordered",
            vec![TyKind::String, TyKind::String],
            TyKind::String,
            vec![
                local(1, "right", TyKind::String),
                local(0, "left", TyKind::String),
            ],
            vec![],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        assert_unknown_return(&analyze_function_summary(&function));
    }

    #[test]
    fn string_equality_records_memory_reads() {
        let function = function(
            "compare",
            vec![TyKind::String, TyKind::String],
            TyKind::Void,
            vec![
                local(0, "left", TyKind::String),
                local(1, "right", TyKind::String),
                local(2, "result", TyKind::Bool),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_str_eq".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                    arg_types: vec![TyKind::String, TyKind::String],
                    ret_ty: TyKind::Bool,
                },
            )],
            MirTerminator::ReturnVoid,
        );

        let summary = analyze_function_summary(&function);
        assert!(summary.effects.reads);
        assert!(!summary.effects.writes);
    }

    #[test]
    fn list_get_data_records_reads_and_retains() {
        let function = function(
            "get_data",
            vec![TyKind::untyped_list(), TyKind::Int64],
            TyKind::Void,
            vec![
                local(0, "list", TyKind::untyped_list()),
                local(1, "index", TyKind::Int64),
                local(2, "value", TyKind::String),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_list_get_data".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                    arg_types: vec![TyKind::untyped_list(), TyKind::Int64],
                    ret_ty: TyKind::String,
                },
            )],
            MirTerminator::ReturnVoid,
        );

        let summary = analyze_function_summary(&function);
        assert!(summary.effects.reads);
        assert!(summary.effects.retains);
        assert!(!summary.effects.writes);
    }

    #[test]
    fn argument_bearing_allocator_is_conservative_about_capture() {
        let function = function(
            "with_capacity",
            vec![],
            TyKind::untyped_list(),
            vec![local(0, "result", TyKind::untyped_list())],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_list_with_capacity".to_string(),
                    args: vec![MirOperand::ConstInt(8)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::untyped_list(),
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );

        assert_top(&analyze_function_summary(&function));
    }

    #[test]
    fn module_analysis_is_deterministic_and_analysis_only() {
        let module = MirModule {
            functions: vec![
                function(
                    "b",
                    vec![],
                    TyKind::Int64,
                    vec![local(0, "result", TyKind::Int64)],
                    vec![],
                    MirTerminator::Return(MirOperand::ConstInt(1)),
                ),
                function(
                    "a",
                    vec![],
                    TyKind::Int64,
                    vec![local(0, "result", TyKind::Int64)],
                    vec![],
                    MirTerminator::Return(MirOperand::ConstInt(2)),
                ),
            ],
            externs: vec![],
            type_layouts: Default::default(),
        };

        let summaries = analyze_module_summaries(&module);
        assert_eq!(
            summaries.keys().map(String::as_str).collect::<Vec<_>>(),
            vec!["a", "b"]
        );
        assert_eq!(module.functions[0].name, "b");
        assert_eq!(module.functions[1].name, "a");
    }

    #[test]
    fn str_concat_records_reads_allocates_and_returns_fresh() {
        let concat_fn = function(
            "concat",
            vec![TyKind::String, TyKind::String],
            TyKind::String,
            vec![
                local(0, "left", TyKind::String),
                local(1, "right", TyKind::String),
                local(2, "out", TyKind::String),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::StrConcat(MirOperand::Local(0), MirOperand::Local(1)),
            )],
            MirTerminator::Return(MirOperand::Local(2)),
        );

        let summary = analyze_function_summary(&concat_fn);
        assert!(summary.effects.reads);
        assert!(summary.effects.allocates);
        assert!(!summary.effects.writes);
        assert!(summary.returns_fresh);
        assert_eq!(summary.returns_alias_of, ReturnAlias::known_none());
        assert_eq!(summary.escapes_args, ArgSet::empty());
    }

    #[test]
    fn string_lit_and_conversions_return_fresh_while_immortal_lit_does_not() {
        let lit_fn = function(
            "lit",
            vec![],
            TyKind::String,
            vec![local(0, "out", TyKind::String)],
            vec![MirStmt::Assign(
                0,
                MirRValue::StringLit("hello".to_string()),
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let lit_summary = analyze_function_summary(&lit_fn);
        assert!(!lit_summary.effects.reads);
        assert!(lit_summary.effects.allocates);
        assert!(lit_summary.returns_fresh);
        assert_eq!(lit_summary.returns_alias_of, ReturnAlias::known_none());
        assert_eq!(lit_summary.escapes_args, ArgSet::empty());

        let from_int_fn = function(
            "from_int",
            vec![TyKind::Int64],
            TyKind::String,
            vec![local(0, "n", TyKind::Int64), local(1, "out", TyKind::String)],
            vec![MirStmt::Assign(
                1,
                MirRValue::StrFromInt(MirOperand::Local(0)),
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let from_int_summary = analyze_function_summary(&from_int_fn);
        assert!(from_int_summary.returns_fresh);
        assert_eq!(from_int_summary.returns_alias_of, ReturnAlias::known_none());

        let immortal_fn = function(
            "immortal",
            vec![],
            TyKind::String,
            vec![local(0, "out", TyKind::String)],
            vec![MirStmt::Assign(
                0,
                MirRValue::ImmortalStringLit("pooled".to_string()),
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let immortal_summary = analyze_function_summary(&immortal_fn);
        assert!(!immortal_summary.returns_fresh);
        assert_unknown_return(&immortal_summary);
    }

    #[test]
    fn string_builder_finish_must_aliases_while_cow_mutations_report_unknown_alias() {
        let finish_fn = function(
            "finish_builder",
            vec![TyKind::String],
            TyKind::String,
            vec![
                local(0, "builder", TyKind::String),
                local(1, "out", TyKind::String),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_string_builder_finish".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::String],
                    ret_ty: TyKind::String,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let finish_summary = analyze_function_summary(&finish_fn);
        assert!(finish_summary.effects.reads);
        assert!(!finish_summary.effects.writes);
        assert!(!finish_summary.effects.allocates);
        assert!(finish_summary.effects.may_capture);
        assert_eq!(
            finish_summary.returns_alias_of,
            ReturnAlias::known_parameter(0)
        );
        assert_eq!(finish_summary.escapes_args, ArgSet::single(0));
        assert!(!finish_summary.returns_fresh);

        // Mutating string-builder intrinsics use CoW (`mutable_builder`), so they must not
        // report `ReturnAlias::known_parameter`, while still tracking `args[0]` escape only.
        let append_val_fn = function(
            "append_val",
            vec![TyKind::String, TyKind::String],
            TyKind::String,
            vec![
                local(0, "builder", TyKind::String),
                local(1, "suffix", TyKind::String),
                local(2, "out", TyKind::String),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_string_builder_append_value".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                    arg_types: vec![TyKind::String, TyKind::String],
                    ret_ty: TyKind::String,
                },
            )],
            MirTerminator::Return(MirOperand::Local(2)),
        );
        let append_val_summary = analyze_function_summary(&append_val_fn);
        assert!(append_val_summary.effects.reads);
        assert!(append_val_summary.effects.writes);
        assert!(append_val_summary.effects.allocates);
        assert!(append_val_summary.effects.may_capture);
        assert_eq!(append_val_summary.returns_alias_of, ReturnAlias::unknown());
        assert_eq!(append_val_summary.escapes_args, ArgSet::single(0));
        assert!(!append_val_summary.returns_fresh);

        // `MirRValue::StringBuilderAppendLiteral` matches CoW append_literal behavior.
        let rvalue_append_lit_fn = function(
            "append_lit_rvalue",
            vec![TyKind::String],
            TyKind::String,
            vec![
                local(0, "builder", TyKind::String),
                local(1, "out", TyKind::String),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::StringBuilderAppendLiteral {
                    builder: MirOperand::Local(0),
                    text: "!".to_string(),
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let rvalue_append_summary = analyze_function_summary(&rvalue_append_lit_fn);
        assert!(rvalue_append_summary.effects.reads);
        assert!(rvalue_append_summary.effects.writes);
        assert!(rvalue_append_summary.effects.allocates);
        assert!(!rvalue_append_summary.effects.may_raise);
        assert!(!rvalue_append_summary.effects.may_suspend);
        assert!(rvalue_append_summary.effects.may_capture);
        assert_eq!(
            rvalue_append_summary.returns_alias_of,
            ReturnAlias::unknown()
        );
        assert_eq!(rvalue_append_summary.escapes_args, ArgSet::single(0));
        assert!(!rvalue_append_summary.returns_fresh);
    }

    #[test]
    fn malformed_runtime_arity_or_return_types_fall_back_to_conservative_top() {
        // Mismatched pointer constructor return type (e.g. `talqor_list_new` claiming `Dict`).
        let bad_ctor = function(
            "bad_list_as_dict",
            vec![],
            TyKind::Dict,
            vec![local(0, "out", TyKind::Dict)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_list_new".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Dict,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        assert_top(&analyze_function_summary(&bad_ctor));

        // Malformed arity on `talqor_str_eq` (1 arg instead of 2).
        let bad_str_eq = function(
            "bad_str_eq",
            vec![TyKind::String],
            TyKind::Void,
            vec![
                local(0, "s", TyKind::String),
                local(1, "eq", TyKind::Bool),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_str_eq".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::String],
                    ret_ty: TyKind::Bool,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        assert_top(&analyze_function_summary(&bad_str_eq));

        // Malformed arity on `talqor_intrinsic_string_builder_finish` (2 args instead of 1).
        let bad_finish = function(
            "bad_finish",
            vec![TyKind::String, TyKind::String],
            TyKind::String,
            vec![
                local(0, "a", TyKind::String),
                local(1, "b", TyKind::String),
                local(2, "out", TyKind::String),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_string_builder_finish".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                    arg_types: vec![TyKind::String, TyKind::String],
                    ret_ty: TyKind::String,
                },
            )],
            MirTerminator::Return(MirOperand::Local(2)),
        );
        assert_top(&analyze_function_summary(&bad_finish));
    }

    #[test]
    fn fixed_layout_memory_and_alloc_intrinsics_have_precise_effect_summaries() {
        let class_ty = TyKind::Class("Point".to_string());
        let mutate_fn = function(
            "mutate_point",
            vec![class_ty.clone()],
            TyKind::Float64,
            vec![
                local(0, "self", class_ty.clone()),
                local(1, "ix", TyKind::Int64),
                local(2, "fx", TyKind::Float64),
                local(3, "ptr_slot", TyKind::Int64),
                local(4, "sink", TyKind::Int64),
            ],
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(16),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    4,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_store_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstFloat(2.5),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Float64,
                            TyKind::Int64,
                        ],
                        ret_ty: TyKind::Void,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_mem_load_f64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Float64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_load_ptr".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(32),
                            MirOperand::ConstInt(crate::runtime::TAG_STRING),
                            MirOperand::ConstInt(0),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::Local(2)),
        );
        let summary = analyze_function_summary(&mutate_fn);
        assert!(summary.effects.reads);
        assert!(summary.effects.writes);
        assert!(summary.effects.retains);
        assert!(!summary.effects.allocates);
        assert!(!summary.effects.may_raise);
        assert!(!summary.effects.may_suspend);
        assert!(!summary.effects.may_capture);
        assert_eq!(summary.escapes_args, ArgSet::empty());

        let alloc_fn = function(
            "alloc_both",
            vec![],
            class_ty.clone(),
            vec![
                local(0, "stack_tmp", class_ty.clone()),
                local(1, "heap_out", class_ty),
            ],
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_struct_stack_alloc".to_string(),
                        args: vec![
                            MirOperand::ConstInt(1),
                            MirOperand::ConstInt(16),
                            MirOperand::ConstInt(8),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_obj_alloc_fixed".to_string(),
                        args: vec![MirOperand::ConstInt(2), MirOperand::ConstInt(16)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let alloc_summary = analyze_function_summary(&alloc_fn);
        assert!(alloc_summary.effects.allocates);
        assert!(alloc_summary.effects.writes);
        assert!(!alloc_summary.effects.may_raise);
        assert!(!alloc_summary.effects.may_capture);
        assert!(alloc_summary.returns_fresh);
        assert_eq!(alloc_summary.escapes_args, ArgSet::empty());
    }

    #[test]
    fn ptr_offset_mem_store_i64_obj_store_ptr_and_struct_box_unbox_summaries_match_contract() {
        let class_ty = TyKind::Class("Node".to_string());
        let ptr_off_fn = function(
            "offset_only",
            vec![TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "base", TyKind::Int64),
                local(1, "addr", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_ptr_offset".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::ConstInt(24)],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let ptr_off_summary = analyze_function_summary(&ptr_off_fn);
        assert_eq!(ptr_off_summary.effects, EffectSummary::pure());
        assert_eq!(ptr_off_summary.escapes_args, ArgSet::empty());

        let store_i64_fn = function(
            "store_i64",
            vec![class_ty.clone()],
            TyKind::Void,
            vec![local(0, "self", class_ty.clone()), local(1, "sink", TyKind::Int64)],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_mem_store_i64".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(24),
                        MirOperand::ConstInt(7),
                        MirOperand::ConstInt(1),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let store_i64_summary = analyze_function_summary(&store_i64_fn);
        assert_eq!(
            store_i64_summary.effects,
            EffectSummary {
                writes: true,
                may_raise: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(store_i64_summary.escapes_args, ArgSet::empty());

        let store_ptr_fn = function(
            "store_ptr_param",
            vec![class_ty.clone(), TyKind::String],
            TyKind::Void,
            vec![
                local(0, "self", class_ty.clone()),
                local(1, "label", TyKind::String),
                local(2, "sink", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_obj_store_ptr".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(24),
                        MirOperand::ConstInt(crate::runtime::TAG_STRING),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(1),
                        MirOperand::ConstInt(0),
                    ],
                    arg_types: vec![
                        TyKind::Int64,
                        TyKind::Int64,
                        TyKind::Int64,
                        TyKind::Int64,
                        TyKind::Int64,
                        TyKind::Int64,
                    ],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let store_ptr_summary = analyze_function_summary(&store_ptr_fn);
        assert_eq!(
            store_ptr_summary.effects,
            EffectSummary {
                writes: true,
                retains: true,
                releases: true,
                may_capture: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(store_ptr_summary.escapes_args, ArgSet::single(1));

        let box_fn = function(
            "box_stack_struct",
            vec![],
            TyKind::Object,
            vec![
                local(0, "stack_buf", class_ty.clone()),
                local(1, "boxed", TyKind::Object),
            ],
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_struct_stack_alloc".to_string(),
                        args: vec![
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(1),
                            MirOperand::ConstInt(16),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_struct_box".to_string(),
                        args: vec![MirOperand::Local(0), MirOperand::ConstInt(1)],
                        arg_types: vec![TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let box_summary = analyze_function_summary(&box_fn);
        assert_eq!(
            box_summary.effects,
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains: true,
                may_raise: true,
                ..EffectSummary::pure()
            }
        );
        assert!(box_summary.returns_fresh);
        assert_eq!(box_summary.returns_alias_of, ReturnAlias::known_none());
        assert_eq!(box_summary.escapes_args, ArgSet::empty());

        let unbox_fn = function(
            "unbox_into_local",
            vec![TyKind::Object],
            TyKind::Void,
            vec![
                local(0, "boxed_in", TyKind::Object),
                local(1, "stack_dst", class_ty),
                local(2, "sink", TyKind::Int64),
            ],
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_struct_stack_alloc".to_string(),
                        args: vec![
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(1),
                            MirOperand::ConstInt(16),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_struct_unbox".to_string(),
                        args: vec![
                            MirOperand::Local(1),
                            MirOperand::Local(0),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            MirTerminator::ReturnVoid,
        );
        let unbox_summary = analyze_function_summary(&unbox_fn);
        assert_eq!(
            unbox_summary.effects,
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains: true,
                releases: true,
                may_raise: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(unbox_summary.escapes_args, ArgSet::empty());
    }

    #[test]
    fn typed_list_intrinsics_and_helpers_have_precise_non_raising_and_escape_summaries() {
        let list_int_ty = TyKind::list_of(TyKind::Int64);
        let node_ty = TyKind::Class("Node".to_string());
        let list_node_ty = TyKind::list_of(node_ty.clone());

        // Soft null/OOB list indexing (`TypedListLoad*` and `TypedListStore*`) has `may_raise: false`.
        let scalar_loop_fn = function(
            "typed_list_scalar_ops",
            vec![list_int_ty.clone()],
            TyKind::Int64,
            vec![
                local(0, "xs", list_int_ty),
                local(1, "len", TyKind::Int64),
                local(2, "val", TyKind::Int64),
                local(3, "sink", TyKind::Int64),
            ],
            vec![
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_list_len_known".to_string(),
                        args: vec![MirOperand::Local(0)],
                        arg_types: vec![TyKind::untyped_list()],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_load_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    3,
                    MirRValue::RuntimeCall {
                        func: "talqor_intrinsic_typed_list_store_i64".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(0),
                            MirOperand::Local(2),
                            MirOperand::ConstInt(1),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: TyKind::Void,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let scalar_summary = analyze_function_summary(&scalar_loop_fn);
        assert_eq!(
            scalar_summary.effects,
            EffectSummary {
                reads: true,
                writes: true,
                may_raise: false,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(scalar_summary.escapes_args, ArgSet::empty());

        // Pointer element store escapes only the stored element parameter, not the receiver list.
        let store_ptr_fn = function(
            "typed_list_store_ptr_param",
            vec![list_node_ty.clone(), node_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "xs", list_node_ty.clone()),
                local(1, "item", node_ty),
                local(2, "sink", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_typed_list_store_ptr".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(1),
                        MirOperand::ConstInt(1),
                    ],
                    arg_types: vec![
                        TyKind::Int64,
                        TyKind::Int64,
                        TyKind::Int64,
                        TyKind::Int64,
                        TyKind::Int64,
                        TyKind::Int64,
                    ],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let store_ptr_summary = analyze_function_summary(&store_ptr_fn);
        assert!(store_ptr_summary.effects.reads);
        assert!(store_ptr_summary.effects.writes);
        assert!(store_ptr_summary.effects.retains);
        assert!(store_ptr_summary.effects.releases);
        assert!(!store_ptr_summary.effects.may_raise);
        assert_eq!(store_ptr_summary.escapes_args, ArgSet::single(1));

        // `[0; 16]` with non-negative constant count returns a fresh list without `may_raise`.
        let fill_fn = function(
            "typed_fill",
            vec![],
            TyKind::list_of(TyKind::Int64),
            vec![local(0, "out", TyKind::list_of(TyKind::Int64))],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_typed_list_fill_i64".to_string(),
                    args: vec![
                        MirOperand::ConstInt(crate::runtime::TAG_INT),
                        MirOperand::ConstInt(0),
                        MirOperand::ConstInt(16),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let fill_summary = analyze_function_summary(&fill_fn);
        assert!(fill_summary.returns_fresh);
        assert_eq!(fill_summary.returns_alias_of, ReturnAlias::known_none());
        assert!(!fill_summary.effects.may_raise);
        assert_eq!(fill_summary.escapes_args, ArgSet::empty());

        // Narrowing `list[any] -> list[int]` (`talqor_list_clone_to_typed`) records `may_raise: true` and `returns_fresh: true`.
        let clone_typed_fn = function(
            "narrow_list",
            vec![TyKind::untyped_list()],
            TyKind::list_of(TyKind::Int64),
            vec![
                local(0, "dyn_xs", TyKind::untyped_list()),
                local(1, "typed_xs", TyKind::list_of(TyKind::Int64)),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_list_clone_to_typed".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(crate::runtime::TAG_INT),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let clone_typed_summary = analyze_function_summary(&clone_typed_fn);
        assert!(clone_typed_summary.returns_fresh);
        assert!(clone_typed_summary.effects.may_raise);
        assert!(!clone_typed_summary.effects.retains);
        assert_eq!(clone_typed_summary.escapes_args, ArgSet::empty());
    }

    #[test]
    fn string_byte_primitives_and_module_const_helpers_have_precise_call_summaries() {
        let byte_len_fn = function(
            "byte_len",
            vec![TyKind::String],
            TyKind::Int64,
            vec![local(0, "s", TyKind::String), local(1, "len", TyKind::Int64)],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_str_byte_len".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::String],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let byte_len_summary = analyze_function_summary(&byte_len_fn);
        assert_eq!(
            byte_len_summary.effects,
            EffectSummary {
                reads: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(byte_len_summary.escapes_args, ArgSet::empty());

        let byte_at_fn = function(
            "byte_at",
            vec![TyKind::String, TyKind::Int64],
            TyKind::Int64,
            vec![
                local(0, "s", TyKind::String),
                local(1, "i", TyKind::Int64),
                local(2, "b", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_str_byte_at".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::Local(1)],
                    arg_types: vec![TyKind::String, TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(2)),
        );
        let byte_at_summary = analyze_function_summary(&byte_at_fn);
        assert_eq!(
            byte_at_summary.effects,
            EffectSummary {
                reads: true,
                may_raise: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(byte_at_summary.escapes_args, ArgSet::empty());

        for (name, callee, call_args, call_arg_types) in [
            (
                "slice_str",
                "talqor_str_byte_slice",
                vec![
                    MirOperand::Local(0),
                    MirOperand::ConstInt(0),
                    MirOperand::ConstInt(2),
                ],
                vec![TyKind::String, TyKind::Int64, TyKind::Int64],
            ),
            (
                "checked_slice_str",
                "talqor_str_byte_slice_checked",
                vec![
                    MirOperand::Local(0),
                    MirOperand::ConstInt(0),
                    MirOperand::ConstInt(2),
                ],
                vec![TyKind::String, TyKind::Int64, TyKind::Int64],
            ),
            (
                "char_at_str",
                "talqor_str_char_at",
                vec![MirOperand::Local(0), MirOperand::ConstInt(0)],
                vec![TyKind::String, TyKind::Int64],
            ),
        ] {
            for rt_ret_ty in [TyKind::String, TyKind::Int64] {
                let fn_ir = function(
                    name,
                    vec![TyKind::String],
                    TyKind::String,
                    vec![local(0, "s", TyKind::String), local(1, "out", TyKind::String)],
                    vec![MirStmt::Assign(
                        1,
                        MirRValue::RuntimeCall {
                            func: callee.to_string(),
                            args: call_args.clone(),
                            arg_types: call_arg_types.clone(),
                            ret_ty: rt_ret_ty.clone(),
                        },
                    )],
                    MirTerminator::Return(MirOperand::Local(1)),
                );
                let summary = analyze_function_summary(&fn_ir);
                assert_eq!(
                    summary.effects,
                    EffectSummary {
                        reads: true,
                        allocates: true,
                        may_raise: true,
                        ..EffectSummary::pure()
                    },
                    "unexpected effect summary for {} with ret_ty {:?}",
                    callee,
                    rt_ret_ty
                );
                assert!(
                    summary.returns_fresh,
                    "expected returns_fresh for {} with ret_ty {:?}",
                    callee,
                    rt_ret_ty
                );
                assert_eq!(summary.returns_alias_of, ReturnAlias::known_none());
                assert_eq!(summary.escapes_args, ArgSet::empty());

                // Storing the freshly allocated slice/char result (even with ret_ty: Int64)
                // into a container or module const must not mark input parameter `s` as escaping.
                let store_fn = function(
                    name,
                    vec![TyKind::String],
                    TyKind::Void,
                    vec![
                        local(0, "s", TyKind::String),
                        local(1, "fresh", TyKind::String),
                        local(2, "sink", TyKind::Int64),
                    ],
                    vec![
                        MirStmt::Assign(
                            1,
                            MirRValue::RuntimeCall {
                                func: callee.to_string(),
                                args: call_args.clone(),
                                arg_types: call_arg_types.clone(),
                                ret_ty: rt_ret_ty,
                            },
                        ),
                        MirStmt::Assign(
                            2,
                            MirRValue::RuntimeCall {
                                func: "talqor_module_const_set".to_string(),
                                args: vec![
                                    MirOperand::ConstInt(11),
                                    MirOperand::ConstInt(crate::runtime::TAG_STRING),
                                    MirOperand::Local(1),
                                ],
                                arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::String],
                                ret_ty: TyKind::Void,
                            },
                        ),
                    ],
                    MirTerminator::ReturnVoid,
                );
                let store_summary = analyze_function_summary(&store_fn);
                assert_eq!(store_summary.escapes_args, ArgSet::empty());
                assert!(!store_summary.effects.may_capture);
            }
        }

        let const_set_arc_fn = function(
            "init_str_const",
            vec![TyKind::Int64, TyKind::String],
            TyKind::Void,
            vec![
                local(0, "unused_slot", TyKind::Int64),
                local(1, "val", TyKind::String),
                local(2, "sink", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_module_const_set".to_string(),
                    args: vec![
                        MirOperand::ConstInt(7),
                        MirOperand::ConstInt(crate::runtime::TAG_STRING),
                        MirOperand::Local(1),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::String],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let const_set_arc_summary = analyze_function_summary(&const_set_arc_fn);
        assert_eq!(
            const_set_arc_summary.effects,
            EffectSummary {
                writes: true,
                retains: true,
                releases: true,
                may_capture: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(const_set_arc_summary.escapes_args, ArgSet::single(1));

        let const_get_fn = function(
            "read_const",
            vec![],
            TyKind::Int64,
            vec![
                local(0, "tag", TyKind::Int64),
                local(1, "val", TyKind::String),
            ],
            vec![
                MirStmt::Assign(
                    0,
                    MirRValue::RuntimeCall {
                        func: "talqor_module_const_get_tag".to_string(),
                        args: vec![MirOperand::ConstInt(7)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::Int64,
                    },
                ),
                MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_module_const_get".to_string(),
                        args: vec![MirOperand::ConstInt(7)],
                        arg_types: vec![TyKind::Int64],
                        ret_ty: TyKind::String,
                    },
                ),
            ],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let const_get_summary = analyze_function_summary(&const_get_fn);
        assert_eq!(
            const_get_summary.effects,
            EffectSummary {
                reads: true,
                retains: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(const_get_summary.escapes_args, ArgSet::empty());

        let const_get_tag_only_fn = function(
            "read_const_tag",
            vec![],
            TyKind::Int64,
            vec![local(0, "tag", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_module_const_get_tag".to_string(),
                    args: vec![MirOperand::ConstInt(7)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let const_get_tag_summary = analyze_function_summary(&const_get_tag_only_fn);
        assert_eq!(
            const_get_tag_summary.effects,
            EffectSummary {
                reads: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(const_get_tag_summary.escapes_args, ArgSet::empty());
    }

    #[test]
    fn any_tag_channel_runtime_helpers_have_precise_non_escaping_call_summaries() {
        let set_arg_fn = function(
            "set_arg_tag",
            vec![TyKind::String],
            TyKind::Void,
            vec![
                local(0, "unused_str", TyKind::String),
                local(1, "sink", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_set_any_arg_tag".to_string(),
                    args: vec![
                        MirOperand::ConstInt(0),
                        MirOperand::ConstInt(crate::runtime::TAG_STRING),
                    ],
                    arg_types: vec![TyKind::Int64, TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let set_arg_summary = analyze_function_summary(&set_arg_fn);
        assert_eq!(
            set_arg_summary.effects,
            EffectSummary {
                writes: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(set_arg_summary.escapes_args, ArgSet::empty());

        let take_arg_fn = function(
            "take_arg_tag",
            vec![],
            TyKind::Int64,
            vec![local(0, "tag", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_take_any_arg_tag".to_string(),
                    args: vec![MirOperand::ConstInt(0)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let take_arg_summary = analyze_function_summary(&take_arg_fn);
        assert_eq!(
            take_arg_summary.effects,
            EffectSummary {
                reads: true,
                writes: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(take_arg_summary.escapes_args, ArgSet::empty());

        let set_ret_fn = function(
            "set_ret_tag",
            vec![],
            TyKind::Void,
            vec![local(0, "sink", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_set_any_ret_tag".to_string(),
                    args: vec![MirOperand::ConstInt(crate::runtime::TAG_FLOAT)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let set_ret_summary = analyze_function_summary(&set_ret_fn);
        assert_eq!(
            set_ret_summary.effects,
            EffectSummary {
                writes: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(set_ret_summary.escapes_args, ArgSet::empty());

        let take_ret_fn = function(
            "take_ret_tag",
            vec![],
            TyKind::Int64,
            vec![local(0, "tag", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_take_any_ret_tag".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let take_ret_summary = analyze_function_summary(&take_ret_fn);
        assert_eq!(
            take_ret_summary.effects,
            EffectSummary {
                reads: true,
                writes: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(take_ret_summary.escapes_args, ArgSet::empty());

        // Malformed arity or return ABI stays at conservative_top.
        let bad_take_ret = function(
            "bad_take_ret",
            vec![],
            TyKind::Void,
            vec![local(0, "sink", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_take_any_ret_tag".to_string(),
                    args: vec![MirOperand::ConstInt(0)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        assert_top(&analyze_function_summary(&bad_take_ret));
    }

    #[test]
    fn weak_reference_and_gc_collect_runtime_helpers_have_exact_call_summaries() {
        let node_ty = TyKind::Class("Node".to_string());
        let nullable_node_ty = TyKind::nullable(node_ty.clone());

        // 1. talqor_weak_downgrade escapes target arg 0 and never raises.
        let downgrade_fn = function(
            "downgrade_param",
            vec![node_ty.clone()],
            TyKind::Int64,
            vec![
                local(0, "target", node_ty.clone()),
                local(1, "cb", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_weak_downgrade".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let downgrade_summary = analyze_function_summary(&downgrade_fn);
        assert_eq!(
            downgrade_summary.effects,
            EffectSummary {
                reads: true,
                writes: true,
                allocates: true,
                retains: true,
                may_capture: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(downgrade_summary.escapes_args, ArgSet::single(0));
        assert!(!downgrade_summary.returns_fresh);

        // 2. talqor_weak_load borrows cb, retains +1 target, never raises, and returns unknown alias (NOT fresh).
        let weak_load_fn = function(
            "upgrade_weak",
            vec![TyKind::Int64],
            nullable_node_ty.clone(),
            vec![
                local(0, "cb", TyKind::Int64),
                local(1, "upgraded", nullable_node_ty.clone()),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_weak_load".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: nullable_node_ty.clone(),
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let weak_load_summary = analyze_function_summary(&weak_load_fn);
        assert_eq!(weak_load_summary.effects.reads, true);
        assert_eq!(weak_load_summary.effects.retains, true);
        assert_eq!(weak_load_summary.effects.writes, false);
        assert_eq!(weak_load_summary.effects.may_raise, false);
        assert!(!weak_load_summary.returns_fresh);
        assert_eq!(weak_load_summary.returns_alias_of, ReturnAlias::unknown());

        // 3. talqor_obj_load_weak borrows receiver arg 0, can raise iff check_null != 0, and is NOT fresh.
        for (check_null, expected_raise) in [(0, false), (1, true)] {
            let load_weak_void_fn = function(
                "load_weak_field",
                vec![node_ty.clone()],
                TyKind::Int64,
                vec![
                    local(0, "self", node_ty.clone()),
                    local(1, "peer", nullable_node_ty.clone()),
                ],
                vec![MirStmt::Assign(
                    1,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_load_weak".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::ConstInt(check_null),
                        ],
                        arg_types: vec![TyKind::Int64, TyKind::Int64, TyKind::Int64],
                        ret_ty: nullable_node_ty.clone(),
                    },
                )],
                MirTerminator::Return(MirOperand::ConstInt(0)),
            );
            let load_summary = analyze_function_summary(&load_weak_void_fn);
            assert_eq!(
                load_summary.effects,
                EffectSummary {
                    reads: true,
                    retains: true,
                    may_raise: expected_raise,
                    ..EffectSummary::pure()
                }
            );
            assert_eq!(load_summary.escapes_args, ArgSet::empty());
            assert!(!load_summary.returns_fresh);
        }

        // 4. talqor_obj_store_weak borrows receiver arg 0, escapes target arg 2, and raises iff check_null != 0.
        for (check_null, expected_raise) in [(0, false), (1, true)] {
            let store_weak_fn = function(
                "store_weak_field",
                vec![node_ty.clone(), node_ty.clone()],
                TyKind::Void,
                vec![
                    local(0, "self", node_ty.clone()),
                    local(1, "target", node_ty.clone()),
                    local(2, "sink", TyKind::Int64),
                ],
                vec![MirStmt::Assign(
                    2,
                    MirRValue::RuntimeCall {
                        func: "talqor_obj_store_weak".to_string(),
                        args: vec![
                            MirOperand::Local(0),
                            MirOperand::ConstInt(24),
                            MirOperand::Local(1),
                            MirOperand::ConstInt(check_null),
                        ],
                        arg_types: vec![
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                            TyKind::Int64,
                        ],
                        ret_ty: TyKind::Void,
                    },
                )],
                MirTerminator::ReturnVoid,
            );
            let store_summary = analyze_function_summary(&store_weak_fn);
            assert_eq!(
                store_summary.effects,
                EffectSummary {
                    reads: true,
                    writes: true,
                    allocates: true,
                    retains: true,
                    releases: true,
                    may_raise: expected_raise,
                    may_capture: true,
                    ..EffectSummary::pure()
                }
            );
            assert_eq!(store_summary.escapes_args, ArgSet::single(1));
        }

        // 5. talqor_gc_collect takes 0 args, never raises, reads/writes/releases heap cycles.
        let gc_fn = function(
            "run_gc",
            vec![],
            TyKind::Int64,
            vec![local(0, "freed", TyKind::Int64)],
            vec![MirStmt::Assign(
                0,
                MirRValue::RuntimeCall {
                    func: "talqor_gc_collect".to_string(),
                    args: vec![],
                    arg_types: vec![],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let gc_summary = analyze_function_summary(&gc_fn);
        assert_eq!(
            gc_summary.effects,
            EffectSummary {
                reads: true,
                writes: true,
                releases: true,
                ..EffectSummary::pure()
            }
        );
        assert_eq!(gc_summary.escapes_args, ArgSet::empty());
    }

    #[test]
    fn compute_module_call_abis_enforces_header_write_any_capture_and_store_flag_masks() {
        let mut layouts = BTreeMap::new();
        let node_ty = TyKind::Class("Node".to_string());
        layouts.insert(
            "Node".to_string(),
            MirTypeLayout {
                name: "Node".to_string(),
                type_id: 1,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: crate::runtime::META_MAY_CYCLE,
                slot_tags: vec![crate::runtime::TAG_INT],
                fields: vec![],
            },
        );
        let reader = function(
            "reader",
            vec![node_ty.clone(), TyKind::Any],
            TyKind::Int64,
            vec![
                local(0, "n", node_ty.clone()),
                local(1, "a", TyKind::Any),
                local(2, "out", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_mem_load_i64".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(24),
                        MirOperand::ConstInt(0),
                    ],
                    arg_types: vec![TyKind::Int64; 3],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(2)),
        );
        let store_flags2 = function(
            "store_flags2",
            vec![node_ty.clone(), node_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "dst", node_ty.clone()),
                local(1, "val", node_ty),
                local(2, "tmp", TyKind::Void),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_obj_store_ptr".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(24),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(ARC_STORE_FLAG_SKIP_RELEASE_OLD),
                        MirOperand::ConstInt(0),
                    ],
                    arg_types: vec![TyKind::Int64; 6],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let task_getter = function(
            "task_getter",
            vec![TyKind::Task],
            TyKind::Task,
            vec![local(0, "t", TyKind::Task), local(1, "w", TyKind::Task)],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_task_get_awaiting".to_string(),
                    args: vec![MirOperand::Local(0)],
                    arg_types: vec![TyKind::Int64],
                    ret_ty: TyKind::Task,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let box_to_any = function(
            "box_to_any",
            vec![TyKind::Class("Node".to_string())],
            TyKind::Any,
            vec![local(0, "n", TyKind::Class("Node".to_string()))],
            vec![],
            MirTerminator::Return(MirOperand::Local(0)),
        );
        let dyn_push = function(
            "dyn_push",
            vec![
                TyKind::list_of(TyKind::Class("Node".to_string())),
                TyKind::Class("Node".to_string()),
                TyKind::Int64,
            ],
            TyKind::Void,
            vec![
                local(0, "xs", TyKind::list_of(TyKind::Class("Node".to_string()))),
                local(1, "n", TyKind::Class("Node".to_string())),
                local(2, "flags", TyKind::Int64),
                local(3, "tmp", TyKind::Void),
            ],
            vec![MirStmt::Assign(
                3,
                MirRValue::RuntimeCall {
                    func: "talqor_typed_list_push_ptr".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::Local(1),
                        MirOperand::Local(2),
                    ],
                    arg_types: vec![TyKind::Int64; 4],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let ptr_off_reader = function(
            "ptr_off_reader",
            vec![TyKind::Class("Node".to_string())],
            TyKind::Int64,
            vec![
                local(0, "n", TyKind::Class("Node".to_string())),
                local(1, "p", TyKind::Int64),
            ],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_ptr_offset".to_string(),
                    args: vec![MirOperand::Local(0), MirOperand::ConstInt(24)],
                    arg_types: vec![TyKind::Int64; 2],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let module = MirModule {
            functions: vec![
                reader,
                store_flags2,
                task_getter,
                box_to_any,
                dyn_push,
                ptr_off_reader,
            ],
            externs: vec![],
            type_layouts: layouts.clone(),
        };
        let sccs = super::super::type_scc::compute_type_sccs(&layouts);
        let summaries = analyze_module_summaries(&module);
        // `flags == 2` (SKIP_RELEASE_OLD, bit 0 == 0): retains == false, releases == true (null drop).
        assert!(!summaries["store_flags2"].effects.retains);
        assert!(summaries["store_flags2"].effects.releases);
        // Dynamic `talqor_typed_list_push_ptr` flags fail closed on both retains and releases.
        assert!(summaries["dyn_push"].effects.retains);
        assert!(summaries["dyn_push"].effects.releases);
        // `TyKind::Any` return fails closed on return alias and parameter escape.
        assert!(summaries["box_to_any"].returns_alias_of.is_unknown());
        assert!(!summaries["box_to_any"].returns_fresh);

        let abis = compute_module_call_abis(&module, &sccs);
        assert!(abis["reader"].is_internal_direct_only);
        assert_eq!(abis["reader"].param_access[0], ArgumentAccess::Read);
        assert!(abis["reader"].param_no_header_writes[0]);
        assert_eq!(abis["reader"].param_access[1], ArgumentAccess::Capture);
        assert!(!abis["reader"].param_no_header_writes[1]);
        assert!(!abis["store_flags2"].param_no_header_writes[0]);
        assert_eq!(
            abis["task_getter"].return_ownership,
            ReturnOwnership::Borrowed { param_index: Some(0) }
        );
        assert_eq!(abis["box_to_any"].param_access[0], ArgumentAccess::Capture);
        assert_eq!(abis["box_to_any"].return_ownership, ReturnOwnership::Owned);
        assert_eq!(abis["ptr_off_reader"].param_access[0], ArgumentAccess::Capture);
    }

    #[test]
    fn compute_module_call_abis_tracks_value_struct_sret_and_obj_store_any() {
        let mut layouts = BTreeMap::new();
        let node_ty = TyKind::Class("Node".to_string());
        let struct_ty = TyKind::Class("Cell".to_string());
        layouts.insert(
            "Node".to_string(),
            MirTypeLayout {
                name: "Node".to_string(),
                type_id: 1,
                is_structure: false,
                header_bytes: 24,
                num_slots: 1,
                byte_size: 32,
                flags: crate::runtime::META_MAY_CYCLE,
                slot_tags: vec![crate::runtime::TAG_OBJECT],
                fields: vec![],
            },
        );
        layouts.insert(
            "Cell".to_string(),
            MirTypeLayout {
                name: "Cell".to_string(),
                type_id: 2,
                is_structure: true,
                header_bytes: 0,
                num_slots: 2,
                byte_size: 16,
                flags: crate::runtime::META_HAS_DYNAMIC_TAGS,
                slot_tags: vec![],
                fields: vec![],
            },
        );
        let cell_read = function(
            "cell_read",
            vec![struct_ty.clone()],
            TyKind::Int64,
            vec![local(0, "self", struct_ty.clone()), local(1, "v", TyKind::Int64)],
            vec![MirStmt::Assign(
                1,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_mem_load_i64".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        MirOperand::ConstInt(0),
                    ],
                    arg_types: vec![TyKind::Int64; 3],
                    ret_ty: TyKind::Int64,
                },
            )],
            MirTerminator::Return(MirOperand::Local(1)),
        );
        let cell_set_int = function(
            "cell_set_int",
            vec![struct_ty.clone(), TyKind::Int64],
            TyKind::Void,
            vec![
                local(0, "self", struct_ty.clone()),
                local(1, "x", TyKind::Int64),
                local(2, "tmp", TyKind::Void),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_obj_store_any".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(TAG_INT),
                        MirOperand::ConstInt(ARC_STORE_FLAG_RETAIN_NEW),
                        MirOperand::ConstInt(0),
                    ],
                    arg_types: vec![TyKind::Int64; 6],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let cell_set_obj = function(
            "cell_set_obj",
            vec![struct_ty.clone(), node_ty.clone()],
            TyKind::Void,
            vec![
                local(0, "self", struct_ty),
                local(1, "n", node_ty),
                local(2, "tmp", TyKind::Void),
            ],
            vec![MirStmt::Assign(
                2,
                MirRValue::RuntimeCall {
                    func: "talqor_intrinsic_obj_store_any".to_string(),
                    args: vec![
                        MirOperand::Local(0),
                        MirOperand::ConstInt(0),
                        MirOperand::Local(1),
                        MirOperand::ConstInt(crate::runtime::TAG_OBJECT),
                        MirOperand::ConstInt(
                            ARC_STORE_FLAG_RETAIN_NEW | ARC_STORE_FLAG_SKIP_RELEASE_OLD,
                        ),
                        MirOperand::ConstInt(1),
                    ],
                    arg_types: vec![TyKind::Int64; 6],
                    ret_ty: TyKind::Void,
                },
            )],
            MirTerminator::ReturnVoid,
        );
        let cell_sret = function(
            "cell_sret",
            vec![TyKind::Int64],
            TyKind::Void,
            vec![local(0, "__sret", TyKind::Int64)],
            vec![],
            MirTerminator::ReturnVoid,
        );
        let module = MirModule {
            functions: vec![cell_read, cell_set_int, cell_set_obj, cell_sret],
            externs: vec![],
            type_layouts: layouts.clone(),
        };
        let sccs = super::super::type_scc::compute_type_sccs(&layouts);
        let summaries = analyze_module_summaries(&module);
        assert!(summaries["cell_set_int"].effects.reads);
        assert!(summaries["cell_set_int"].effects.writes);
        assert!(!summaries["cell_set_int"].effects.retains);
        assert!(summaries["cell_set_int"].effects.releases);
        assert!(!summaries["cell_set_int"].effects.may_raise);
        assert_eq!(summaries["cell_set_int"].escapes_args, ArgSet::empty());

        assert!(summaries["cell_set_obj"].effects.retains);
        assert!(!summaries["cell_set_obj"].effects.releases);
        assert!(summaries["cell_set_obj"].effects.may_raise);
        assert_eq!(summaries["cell_set_obj"].escapes_args, ArgSet::single(1));

        let abis = compute_module_call_abis(&module, &sccs);
        assert_eq!(abis["cell_read"].param_access[0], ArgumentAccess::Read);
        assert_eq!(abis["cell_read"].param_ownership[0], ParamOwnership::None);
        assert!(!abis["cell_read"].param_no_header_writes[0]);

        assert_eq!(abis["cell_set_int"].param_access[0], ArgumentAccess::ReadWrite);
        assert_eq!(abis["cell_set_int"].param_ownership[0], ParamOwnership::None);
        assert!(!abis["cell_set_int"].param_no_header_writes[0]);

        assert_eq!(abis["cell_set_obj"].param_access[0], ArgumentAccess::ReadWrite);
        assert_eq!(abis["cell_set_obj"].param_access[1], ArgumentAccess::Capture);

        assert_eq!(abis["cell_sret"].param_access[0], ArgumentAccess::Capture);
        assert_eq!(abis["cell_sret"].param_ownership[0], ParamOwnership::None);
        assert!(!abis["cell_sret"].param_no_header_writes[0]);
    }
}
