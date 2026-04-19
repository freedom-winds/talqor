use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::time::{Duration, Instant};

use crate::ast::BinaryOp;
use crate::hir::TyKind;
use crate::mir::{MirModule, MirOperand, MirRValue, MirStmt, MirTerminator};

use super::arc_cleanup::ArcCleanupPass;
use super::async_spill::AsyncSpillNarrowingPass;
use super::cfg::CfgSimplifyPass;
use super::compact_locals::CompactLocalsPass;
use super::const_prop::LocalConstCopyPropPass;
use super::dce::DeadAssignElimPass;
use super::inline::InlineSmallLeafPass;
use super::pass::{MirPass, OptLevel, OptimizeOptions, PassContext};
use super::verify::verify_module;

#[derive(Debug, Clone, Copy, Default)]
pub struct ModuleStats {
    pub functions: usize,
    pub locals: usize,
    pub blocks: usize,
    pub statements: usize,
    pub loop_headers: usize,
    pub back_edges: usize,
    pub runtime_calls: usize,
    pub iterator_runtime_calls: usize,
    pub range_runtime_calls: usize,
    pub induction_var_candidates: usize,
}

#[derive(Debug, Clone, Default)]
pub struct FunctionStats {
    pub name: String,
    pub locals: usize,
    pub blocks: usize,
    pub statements: usize,
    pub loop_headers: usize,
    pub back_edges: usize,
    pub runtime_calls: usize,
    pub iterator_runtime_calls: usize,
    pub range_runtime_calls: usize,
    pub induction_var_candidates: usize,
    pub runtime_calls_by_callee: BTreeMap<String, usize>,
}

#[derive(Debug, Clone, Default)]
pub struct ModuleDiagnostics {
    pub totals: ModuleStats,
    pub functions: Vec<FunctionStats>,
}

#[derive(Debug, Clone)]
pub struct PassReport {
    pub name: &'static str,
    pub changed: bool,
    pub elapsed: Duration,
    pub before: ModuleStats,
    pub after: ModuleStats,
}

#[derive(Debug, Clone)]
pub struct OptimizationReport {
    pub opt_level: OptLevel,
    pub before: ModuleStats,
    pub after: ModuleStats,
    pub before_diagnostics: ModuleDiagnostics,
    pub after_diagnostics: ModuleDiagnostics,
    pub total_time: Duration,
    pub passes: Vec<PassReport>,
}

pub fn optimize_module(
    module: &mut MirModule,
    options: OptimizeOptions,
) -> Result<OptimizationReport, String> {
    if options.verify_module {
        verify_module(module)?;
    }

    if options.dump.before_optimization {
        dump_module(
            &format!("MIR before optimization ({})", options.opt_level.as_str()),
            module,
        );
    }

    let before_diagnostics = collect_diagnostics(module);
    let before = before_diagnostics.totals;
    let mut pass_reports = Vec::new();
    let mut ctx = PassContext::new(options.opt_level);
    let pipeline = build_pipeline(options.opt_level);

    let total_start = Instant::now();
    for pass in pipeline {
        let before_pass = collect_stats(module);
        let start = Instant::now();
        let result = pass.run(module, &mut ctx);
        let elapsed = start.elapsed();

        if options.verify_after_each_pass {
            verify_module(module).map_err(|error| format!("after {}: {}", pass.name(), error))?;
        }

        if options.dump.after_each_pass {
            dump_module(&format!("MIR after pass {}", pass.name()), module);
        }

        let after_pass = collect_stats(module);
        pass_reports.push(PassReport {
            name: pass.name(),
            changed: result.changed,
            elapsed,
            before: before_pass,
            after: after_pass,
        });
    }
    let total_time = total_start.elapsed();

    if options.verify_module {
        verify_module(module)?;
    }

    if options.dump.after_optimization {
        dump_module(
            &format!("MIR after optimization ({})", options.opt_level.as_str()),
            module,
        );
    }

    let after_diagnostics = collect_diagnostics(module);

    Ok(OptimizationReport {
        opt_level: options.opt_level,
        before,
        after: after_diagnostics.totals,
        before_diagnostics,
        after_diagnostics,
        total_time,
        passes: pass_reports,
    })
}

fn build_pipeline(level: OptLevel) -> Vec<Box<dyn MirPass>> {
    match level {
        OptLevel::O0 => Vec::new(),
        OptLevel::O1 => vec![
            Box::<CfgSimplifyPass>::default(),
            Box::<LocalConstCopyPropPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<ArcCleanupPass>::default(),
            Box::<AsyncSpillNarrowingPass>::default(),
            Box::<CompactLocalsPass>::default(),
        ],
        OptLevel::O2 => vec![
            Box::<CfgSimplifyPass>::default(),
            Box::<LocalConstCopyPropPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<InlineSmallLeafPass>::default(),
            Box::<LocalConstCopyPropPass>::default(),
            Box::<DeadAssignElimPass>::default(),
            Box::<CfgSimplifyPass>::default(),
            Box::<ArcCleanupPass>::default(),
            Box::<AsyncSpillNarrowingPass>::default(),
            Box::<CompactLocalsPass>::default(),
        ],
    }
}

pub fn collect_stats(module: &MirModule) -> ModuleStats {
    collect_diagnostics(module).totals
}

pub fn collect_diagnostics(module: &MirModule) -> ModuleDiagnostics {
    let mut totals = ModuleStats {
        functions: module.functions.len(),
        ..ModuleStats::default()
    };
    let mut functions = Vec::with_capacity(module.functions.len());

    for func in &module.functions {
        let stats = analyze_function(func);
        totals.locals += stats.locals;
        totals.blocks += stats.blocks;
        totals.statements += stats.statements;
        totals.loop_headers += stats.loop_headers;
        totals.back_edges += stats.back_edges;
        totals.runtime_calls += stats.runtime_calls;
        totals.iterator_runtime_calls += stats.iterator_runtime_calls;
        totals.range_runtime_calls += stats.range_runtime_calls;
        totals.induction_var_candidates += stats.induction_var_candidates;
        functions.push(stats);
    }

    ModuleDiagnostics { totals, functions }
}

fn analyze_function(func: &crate::mir::MirFunction) -> FunctionStats {
    let mut runtime_calls_by_callee = BTreeMap::new();
    let mut back_edge_targets = BTreeSet::new();
    let mut induction_candidates = BTreeSet::new();
    let mut statements = 0usize;
    let mut runtime_calls = 0usize;
    let mut iterator_runtime_calls = 0usize;
    let mut range_runtime_calls = 0usize;
    let mut back_edges = 0usize;

    for block in &func.blocks {
        statements += block.stmts.len();

        for stmt in &block.stmts {
            match stmt {
                MirStmt::Assign(_, MirRValue::RuntimeCall { func, .. }) => {
                    runtime_calls += 1;
                    *runtime_calls_by_callee.entry(func.clone()).or_insert(0) += 1;
                    if is_iterator_runtime_call(func) {
                        iterator_runtime_calls += 1;
                    }
                    if func == "talqor_range" {
                        range_runtime_calls += 1;
                    }
                }
                MirStmt::Assign(dst, MirRValue::BinaryOp(op, left, right, ty)) => {
                    if matches!(op, BinaryOp::Add | BinaryOp::Sub)
                        && matches!(ty, TyKind::Int64 | TyKind::Float64)
                        && (operand_mentions_local(left, *dst)
                            || operand_mentions_local(right, *dst))
                    {
                        induction_candidates.insert(*dst);
                    }
                }
                MirStmt::Assign(_, _) => {}
            }
        }

        if let Some(term) = &block.terminator {
            match term {
                MirTerminator::Goto(target) => {
                    note_back_edge(block.id, *target, &mut back_edges, &mut back_edge_targets);
                }
                MirTerminator::Branch {
                    then_block,
                    else_block,
                    ..
                } => {
                    note_back_edge(
                        block.id,
                        *then_block,
                        &mut back_edges,
                        &mut back_edge_targets,
                    );
                    note_back_edge(
                        block.id,
                        *else_block,
                        &mut back_edges,
                        &mut back_edge_targets,
                    );
                }
                MirTerminator::Return(_) | MirTerminator::ReturnVoid => {}
            }
        }
    }

    FunctionStats {
        name: func.name.clone(),
        locals: func.locals.len(),
        blocks: func.blocks.len(),
        statements,
        loop_headers: back_edge_targets.len(),
        back_edges,
        runtime_calls,
        iterator_runtime_calls,
        range_runtime_calls,
        induction_var_candidates: induction_candidates.len(),
        runtime_calls_by_callee,
    }
}

fn note_back_edge(
    source: u32,
    target: u32,
    back_edges: &mut usize,
    back_edge_targets: &mut BTreeSet<u32>,
) {
    if target <= source {
        *back_edges += 1;
        back_edge_targets.insert(target);
    }
}

fn operand_mentions_local(operand: &MirOperand, local: u32) -> bool {
    matches!(operand, MirOperand::Local(id) if *id == local)
}

fn is_iterator_runtime_call(func: &str) -> bool {
    func.starts_with("talqor_iter_")
}

fn dump_module(title: &str, module: &MirModule) {
    eprintln!("=== {} ===", title);
    eprintln!("{}", render_module(module));
}

fn render_module(module: &MirModule) -> String {
    let mut out = String::new();
    for func in &module.functions {
        let _ = writeln!(
            out,
            "fn {}({}) -> {:?}",
            func.name,
            func.sig
                .params
                .iter()
                .map(|ty| format!("{:?}", ty))
                .collect::<Vec<_>>()
                .join(", "),
            func.sig.return_ty
        );
        if !func.locals.is_empty() {
            let _ = writeln!(out, "  locals:");
            for local in &func.locals {
                let _ = writeln!(out, "    %{} {}: {:?}", local.id, local.name, local.ty);
            }
        }
        for block in &func.blocks {
            let _ = writeln!(out, "  b{}:", block.id);
            for stmt in &block.stmts {
                let _ = writeln!(out, "    {}", render_stmt(stmt));
            }
            if let Some(term) = &block.terminator {
                let _ = writeln!(out, "    {}", render_terminator(term));
            }
        }
        let _ = writeln!(out);
    }
    out
}

fn render_stmt(stmt: &MirStmt) -> String {
    match stmt {
        MirStmt::Assign(dst, rvalue) => format!("%{} = {}", dst, render_rvalue(rvalue)),
    }
}

fn render_rvalue(rvalue: &MirRValue) -> String {
    match rvalue {
        MirRValue::Use(op) => format!("use {}", render_operand(op)),
        MirRValue::BinaryOp(op, left, right, ty) => format!(
            "{:?} {}, {} : {:?}",
            op,
            render_operand(left),
            render_operand(right),
            ty
        ),
        MirRValue::UnaryOp(op, operand, ty) => {
            format!("{:?} {} : {:?}", op, render_operand(operand), ty)
        }
        MirRValue::Call { func, args, ret_ty } => format!(
            "call {}({}) -> {:?}",
            func,
            render_operand_list(args),
            ret_ty
        ),
        MirRValue::RuntimeCall {
            func, args, ret_ty, ..
        } => format!(
            "rtcall {}({}) -> {:?}",
            func,
            render_operand_list(args),
            ret_ty
        ),
        MirRValue::FuncAddr(name) => format!("func_addr {}", name),
        MirRValue::ClosureCall {
            closure,
            args,
            ret_ty,
            ..
        } => format!(
            "closure_call {}({}) -> {:?}",
            render_operand(closure),
            render_operand_list(args),
            ret_ty
        ),
        MirRValue::PrintInt(op) => format!("print_int {}", render_operand(op)),
        MirRValue::PrintFloat(op) => format!("print_float {}", render_operand(op)),
        MirRValue::PrintBool(op) => format!("print_bool {}", render_operand(op)),
        MirRValue::PrintStr(op) => format!("print_str {}", render_operand(op)),
        MirRValue::StrFromInt(op) => format!("str_from_int {}", render_operand(op)),
        MirRValue::StrFromFloat(op) => format!("str_from_float {}", render_operand(op)),
        MirRValue::StrConcat(left, right) => {
            format!(
                "str_concat {}, {}",
                render_operand(left),
                render_operand(right)
            )
        }
        MirRValue::StringLit(text) => format!("string_lit {:?}", text),
        MirRValue::PowInt(left, right) => {
            format!(
                "pow_int {}, {}",
                render_operand(left),
                render_operand(right)
            )
        }
        MirRValue::PowFloat(left, right) => {
            format!(
                "pow_float {}, {}",
                render_operand(left),
                render_operand(right)
            )
        }
    }
}

fn render_terminator(term: &MirTerminator) -> String {
    match term {
        MirTerminator::Return(op) => format!("return {}", render_operand(op)),
        MirTerminator::ReturnVoid => "return_void".to_string(),
        MirTerminator::Goto(target) => format!("goto b{}", target),
        MirTerminator::Branch {
            cond,
            then_block,
            else_block,
        } => format!(
            "branch {} -> b{}, b{}",
            render_operand(cond),
            then_block,
            else_block
        ),
    }
}

fn render_operand_list(operands: &[MirOperand]) -> String {
    operands
        .iter()
        .map(render_operand)
        .collect::<Vec<_>>()
        .join(", ")
}

fn render_operand(operand: &MirOperand) -> String {
    match operand {
        MirOperand::Local(local) => format!("%{}", local),
        MirOperand::ConstInt(value) => value.to_string(),
        MirOperand::ConstFloat(value) => value.to_string(),
        MirOperand::ConstBool(value) => value.to_string(),
    }
}
