use std::sync::Arc;

use crate::mir::MirModule;

use super::analysis::{
    analyze_control_flow, analyze_loops, ControlFlowInfo, DominatorTree, LoopInfo,
};
use super::liveness::{analyze_function_liveness, LivenessInfo};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AnalysisKind {
    ControlFlow,
    Dominators,
    Loops,
    Liveness,
}

impl AnalysisKind {
    const fn bit(self) -> u8 {
        match self {
            Self::ControlFlow => 1 << 0,
            Self::Dominators => 1 << 1,
            Self::Loops => 1 << 2,
            Self::Liveness => 1 << 3,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreservedAnalyses {
    bits: u8,
}

impl PreservedAnalyses {
    const ALL_BITS: u8 = (1 << 4) - 1;

    pub const fn all() -> Self {
        Self {
            bits: Self::ALL_BITS,
        }
    }

    pub const fn none() -> Self {
        Self { bits: 0 }
    }

    pub const fn cfg_family() -> Self {
        Self::all().without(AnalysisKind::Liveness)
    }

    pub const fn only(kind: AnalysisKind) -> Self {
        Self { bits: kind.bit() }
    }

    pub const fn preserving(mut self, kind: AnalysisKind) -> Self {
        self.bits |= kind.bit();
        self
    }

    pub fn preserve(&mut self, kind: AnalysisKind) {
        self.bits |= kind.bit();
    }

    pub const fn without(mut self, kind: AnalysisKind) -> Self {
        self.bits &= !kind.bit();
        self
    }

    pub const fn preserves(self, kind: AnalysisKind) -> bool {
        self.bits & kind.bit() != 0
    }
}

impl Default for PreservedAnalyses {
    fn default() -> Self {
        Self::none()
    }
}

#[derive(Debug, Clone, Default)]
pub struct AnalysisManager {
    function_names: Vec<String>,
    control_flow: Vec<Option<Arc<ControlFlowInfo>>>,
    dominators: Vec<Option<Arc<DominatorTree>>>,
    loops: Vec<Option<Arc<Vec<LoopInfo>>>>,
    liveness: Vec<Option<Arc<LivenessInfo>>>,
}

impl AnalysisManager {
    pub const fn new() -> Self {
        Self {
            function_names: Vec::new(),
            control_flow: Vec::new(),
            dominators: Vec::new(),
            loops: Vec::new(),
            liveness: Vec::new(),
        }
    }

    pub fn clear(&mut self) {
        self.function_names.clear();
        self.control_flow.clear();
        self.dominators.clear();
        self.loops.clear();
        self.liveness.clear();
    }

    pub fn cfg(&mut self, module: &MirModule, function_index: usize) -> Arc<ControlFlowInfo> {
        self.ensure_function(module, function_index);
        let function = &module.functions[function_index];
        self.control_flow[function_index]
            .get_or_insert_with(|| Arc::new(analyze_control_flow(function)))
            .clone()
    }

    pub fn control_flow(
        &mut self,
        module: &MirModule,
        function_index: usize,
    ) -> Arc<ControlFlowInfo> {
        self.cfg(module, function_index)
    }

    pub fn dominators(&mut self, module: &MirModule, function_index: usize) -> Arc<DominatorTree> {
        self.ensure_function(module, function_index);
        if let Some(dominators) = &self.dominators[function_index] {
            return Arc::clone(dominators);
        }

        let cfg = self.cfg(module, function_index);
        let dominators = Arc::new(DominatorTree::compute(
            &module.functions[function_index],
            &cfg,
        ));
        self.dominators[function_index] = Some(Arc::clone(&dominators));
        dominators
    }

    pub fn loops(&mut self, module: &MirModule, function_index: usize) -> Arc<Vec<LoopInfo>> {
        self.ensure_function(module, function_index);
        if let Some(loops) = &self.loops[function_index] {
            return Arc::clone(loops);
        }

        let cfg = self.cfg(module, function_index);
        let dominators = self.dominators(module, function_index);
        let loops = Arc::new(analyze_loops(
            &module.functions[function_index],
            &cfg,
            &dominators,
        ));
        self.loops[function_index] = Some(Arc::clone(&loops));
        loops
    }

    pub fn liveness(&mut self, module: &MirModule, function_index: usize) -> Arc<LivenessInfo> {
        self.ensure_function(module, function_index);
        let function = &module.functions[function_index];
        self.liveness[function_index]
            .get_or_insert_with(|| Arc::new(analyze_function_liveness(function)))
            .clone()
    }

    pub fn invalidate(&mut self, module: &MirModule, preserved: PreservedAnalyses) {
        if self.sync_module_layout(module) {
            return;
        }

        if !preserved.preserves(AnalysisKind::ControlFlow) {
            self.control_flow.fill(None);
            self.dominators.fill(None);
            self.loops.fill(None);
            self.liveness.fill(None);
        } else if !preserved.preserves(AnalysisKind::Dominators) {
            self.dominators.fill(None);
            self.loops.fill(None);
        } else if !preserved.preserves(AnalysisKind::Loops) {
            self.loops.fill(None);
        }

        if !preserved.preserves(AnalysisKind::Liveness) {
            self.liveness.fill(None);
        }
    }

    pub fn invalidate_function(&mut self, function_index: usize, preserved: PreservedAnalyses) {
        if function_index >= self.function_names.len() {
            return;
        }

        if !preserved.preserves(AnalysisKind::ControlFlow) {
            self.control_flow[function_index] = None;
            self.dominators[function_index] = None;
            self.loops[function_index] = None;
            self.liveness[function_index] = None;
        } else if !preserved.preserves(AnalysisKind::Dominators) {
            self.dominators[function_index] = None;
            self.loops[function_index] = None;
        } else if !preserved.preserves(AnalysisKind::Loops) {
            self.loops[function_index] = None;
        }

        if !preserved.preserves(AnalysisKind::Liveness) {
            self.liveness[function_index] = None;
        }
    }

    fn ensure_function(&mut self, module: &MirModule, function_index: usize) {
        let function_count = module.functions.len();
        assert!(
            function_index < function_count,
            "analysis function index {function_index} out of range for module with {function_count} functions"
        );
        self.sync_module_layout(module);
    }

    fn sync_module_layout(&mut self, module: &MirModule) -> bool {
        let layout_matches = self.function_names.len() == module.functions.len()
            && self
                .function_names
                .iter()
                .zip(&module.functions)
                .all(|(cached_name, func)| cached_name == &func.name);
        if layout_matches {
            return false;
        }

        self.clear();
        let function_count = module.functions.len();
        self.function_names = module
            .functions
            .iter()
            .map(|func| func.name.clone())
            .collect();
        self.control_flow.resize_with(function_count, || None);
        self.dominators.resize_with(function_count, || None);
        self.loops.resize_with(function_count, || None);
        self.liveness.resize_with(function_count, || None);
        true
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use crate::hir::TyKind;
    use crate::mir::{MirBlock, MirFuncSig, MirFunction, MirLocal, MirOperand, MirRValue, MirStmt, MirTerminator};

    use super::*;

    fn module_with_functions(count: usize) -> MirModule {
        MirModule {
            externs: Vec::new(),
            type_layouts: Default::default(),
            functions: (0..count)
                .map(|index| MirFunction {
                    name: format!("function_{index}"),
                    sig: MirFuncSig {
                        params: Vec::new(),
                        return_ty: TyKind::Void,
                    },
                    locals: Vec::new(),
                    blocks: vec![MirBlock {
                        id: 0,
                        stmts: Vec::new(),
                        terminator: Some(MirTerminator::ReturnVoid),
                    }],
                    is_closure_body: false,
                    is_async_resume: false,
                    moved_locals: HashSet::new(),
                })
                .collect(),
        }
    }

    fn module_with_cfg_successor() -> MirModule {
        let mut module = module_with_functions(1);
        module.functions[0].blocks[0].terminator = Some(MirTerminator::Goto(1));
        module.functions[0].blocks.push(MirBlock {
            id: 1,
            stmts: Vec::new(),
            terminator: Some(MirTerminator::ReturnVoid),
        });
        module
    }

    #[test]
    fn queries_reuse_arc_owned_results() {
        let module = module_with_functions(1);
        let mut manager = AnalysisManager::new();

        assert!(Arc::ptr_eq(
            &manager.cfg(&module, 0),
            &manager.cfg(&module, 0)
        ));
        assert!(Arc::ptr_eq(
            &manager.dominators(&module, 0),
            &manager.dominators(&module, 0)
        ));
        assert!(Arc::ptr_eq(
            &manager.loops(&module, 0),
            &manager.loops(&module, 0)
        ));
        assert!(Arc::ptr_eq(
            &manager.liveness(&module, 0),
            &manager.liveness(&module, 0)
        ));
    }

    #[test]
    fn invalidation_recomputes_dependencies_only() {
        let module = module_with_functions(1);
        let mut manager = AnalysisManager::new();
        let cfg = manager.cfg(&module, 0);
        let dominators = manager.dominators(&module, 0);
        let loops = manager.loops(&module, 0);
        let liveness = manager.liveness(&module, 0);

        manager.invalidate(
            &module,
            PreservedAnalyses::all().without(AnalysisKind::Dominators),
        );

        assert!(Arc::ptr_eq(&cfg, &manager.cfg(&module, 0)));
        assert!(!Arc::ptr_eq(&dominators, &manager.dominators(&module, 0)));
        assert!(!Arc::ptr_eq(&loops, &manager.loops(&module, 0)));
        assert!(Arc::ptr_eq(&liveness, &manager.liveness(&module, 0)));

        let cfg = manager.cfg(&module, 0);
        let dominators = manager.dominators(&module, 0);
        let loops = manager.loops(&module, 0);
        let liveness = manager.liveness(&module, 0);
        manager.invalidate(
            &module,
            PreservedAnalyses::all().without(AnalysisKind::ControlFlow),
        );

        assert!(!Arc::ptr_eq(&cfg, &manager.cfg(&module, 0)));
        assert!(!Arc::ptr_eq(&dominators, &manager.dominators(&module, 0)));
        assert!(!Arc::ptr_eq(&loops, &manager.loops(&module, 0)));
        assert!(!Arc::ptr_eq(&liveness, &manager.liveness(&module, 0)));
    }

    #[test]
    fn invalidation_respects_loop_liveness_and_none() {
        let module = module_with_functions(1);
        let mut manager = AnalysisManager::new();

        let cfg = manager.cfg(&module, 0);
        let dominators = manager.dominators(&module, 0);
        let loops = manager.loops(&module, 0);
        let liveness = manager.liveness(&module, 0);

        manager.invalidate(
            &module,
            PreservedAnalyses::all().without(AnalysisKind::Loops),
        );
        assert!(Arc::ptr_eq(&cfg, &manager.cfg(&module, 0)));
        assert!(Arc::ptr_eq(&dominators, &manager.dominators(&module, 0)));
        assert!(!Arc::ptr_eq(&loops, &manager.loops(&module, 0)));
        assert!(Arc::ptr_eq(&liveness, &manager.liveness(&module, 0)));

        let cfg = manager.cfg(&module, 0);
        let dominators = manager.dominators(&module, 0);
        let loops = manager.loops(&module, 0);
        let liveness = manager.liveness(&module, 0);
        manager.invalidate(
            &module,
            PreservedAnalyses::all().without(AnalysisKind::Liveness),
        );
        assert!(Arc::ptr_eq(&cfg, &manager.cfg(&module, 0)));
        assert!(Arc::ptr_eq(&dominators, &manager.dominators(&module, 0)));
        assert!(Arc::ptr_eq(&loops, &manager.loops(&module, 0)));
        assert!(!Arc::ptr_eq(&liveness, &manager.liveness(&module, 0)));

        let cfg = manager.cfg(&module, 0);
        let dominators = manager.dominators(&module, 0);
        let loops = manager.loops(&module, 0);
        let liveness = manager.liveness(&module, 0);
        manager.invalidate(&module, PreservedAnalyses::none());
        assert!(!Arc::ptr_eq(&cfg, &manager.cfg(&module, 0)));
        assert!(!Arc::ptr_eq(&dominators, &manager.dominators(&module, 0)));
        assert!(!Arc::ptr_eq(&loops, &manager.loops(&module, 0)));
        assert!(!Arc::ptr_eq(&liveness, &manager.liveness(&module, 0)));
    }

    #[test]
    fn statement_mutation_with_cfg_family_preserves_cfg_analyses_and_recomputes_liveness() {
        let mut module = module_with_functions(2);
        module.functions[0].locals = vec![
            MirLocal {
                id: 0,
                name: "x".to_string(),
                ty: TyKind::Int64,
            },
            MirLocal {
                id: 1,
                name: "y".to_string(),
                ty: TyKind::Int64,
            },
        ];
        module.functions[0].blocks[0].stmts = vec![MirStmt::Assign(
            1,
            MirRValue::Use(MirOperand::Local(0)),
        )];

        let mut manager = AnalysisManager::new();
        let cfg = manager.cfg(&module, 0);
        let dominators = manager.dominators(&module, 0);
        let loops = manager.loops(&module, 0);
        let liveness = manager.liveness(&module, 0);
        let untouched_liveness = manager.liveness(&module, 1);
        assert!(liveness.live_in[0].contains(&0));

        // Mutate block.stmts in-place without changing CFG structure.
        module.functions[0].blocks[0].stmts.clear();
        manager.invalidate_function(0, PreservedAnalyses::cfg_family());

        assert!(Arc::ptr_eq(&cfg, &manager.cfg(&module, 0)));
        assert!(Arc::ptr_eq(&dominators, &manager.dominators(&module, 0)));
        assert!(Arc::ptr_eq(&loops, &manager.loops(&module, 0)));
        assert!(Arc::ptr_eq(&untouched_liveness, &manager.liveness(&module, 1)));
        let recomputed_liveness = manager.liveness(&module, 0);
        assert!(!Arc::ptr_eq(&liveness, &recomputed_liveness));
        assert!(!recomputed_liveness.live_in[0].contains(&0));

        // Module-level invalidate with cfg_family() likewise preserves CFG family.
        module.functions[0].blocks[0].stmts.push(MirStmt::Assign(
            1,
            MirRValue::Use(MirOperand::Local(0)),
        ));
        manager.invalidate(&module, PreservedAnalyses::cfg_family());

        assert!(Arc::ptr_eq(&cfg, &manager.cfg(&module, 0)));
        assert!(Arc::ptr_eq(&dominators, &manager.dominators(&module, 0)));
        assert!(Arc::ptr_eq(&loops, &manager.loops(&module, 0)));
        let module_recomputed_liveness = manager.liveness(&module, 0);
        assert!(!Arc::ptr_eq(&recomputed_liveness, &module_recomputed_liveness));
        assert!(module_recomputed_liveness.live_in[0].contains(&0));
    }

    #[test]
    fn terminator_mutation_with_none_invalidates_and_recomputes_all_analyses() {
        let mut module = module_with_cfg_successor();
        module.functions[0].blocks[0].terminator = Some(MirTerminator::ReturnVoid);
        let mut manager = AnalysisManager::new();

        let cfg = manager.cfg(&module, 0);
        let dominators = manager.dominators(&module, 0);
        let loops = manager.loops(&module, 0);
        let liveness = manager.liveness(&module, 0);
        assert!(cfg.successors(0).is_empty());

        module.functions[0].blocks[0].terminator = Some(MirTerminator::Goto(1));
        manager.invalidate(&module, PreservedAnalyses::none());

        let changed_cfg = manager.cfg(&module, 0);
        assert!(!Arc::ptr_eq(&cfg, &changed_cfg));
        assert_eq!(changed_cfg.successors(0), &[1]);
        assert!(!Arc::ptr_eq(&dominators, &manager.dominators(&module, 0)));
        assert!(!Arc::ptr_eq(&loops, &manager.loops(&module, 0)));
        assert!(!Arc::ptr_eq(&liveness, &manager.liveness(&module, 0)));
    }

    #[test]
    #[should_panic(expected =
        "analysis function index 1 out of range for module with 1 functions"
    )]
    fn out_of_range_function_index_has_clear_panic() {
        let module = module_with_functions(1);
        AnalysisManager::new().cfg(&module, 1);
    }

    #[test]
    fn adding_removing_and_reordering_functions_resets_caches_via_function_names_sync() {
        let mut module = module_with_functions(1);
        let mut manager = AnalysisManager::new();
        let initial_cfg = manager.cfg(&module, 0);
        assert_eq!(manager.function_names, vec!["function_0".to_string()]);

        // Adding a function resets caches cleanly even under PreservedAnalyses::all().
        let mut second = module_with_cfg_successor().functions.pop().unwrap();
        second.name = "function_1".to_string();
        module.functions.push(second);
        manager.invalidate(&module, PreservedAnalyses::all());
        assert_eq!(
            manager.function_names,
            vec!["function_0".to_string(), "function_1".to_string()]
        );
        assert!(manager.control_flow.iter().all(Option::is_none));
        assert!(!Arc::ptr_eq(&initial_cfg, &manager.cfg(&module, 0)));

        // Reordering functions with the same count resets caches cleanly.
        let fn0_cfg = manager.cfg(&module, 0);
        let fn1_cfg = manager.cfg(&module, 1);
        assert!(fn0_cfg.successors(0).is_empty());
        assert_eq!(fn1_cfg.successors(0), &[1]);

        module.functions.swap(0, 1);
        let swapped_slot0_cfg = manager.cfg(&module, 0);
        assert_eq!(
            manager.function_names,
            vec!["function_1".to_string(), "function_0".to_string()]
        );
        assert!(!Arc::ptr_eq(&fn0_cfg, &swapped_slot0_cfg));
        assert!(!Arc::ptr_eq(&fn1_cfg, &swapped_slot0_cfg));
        assert_eq!(swapped_slot0_cfg.successors(0), &[1]);

        // Removing a function resets caches cleanly.
        module.functions.pop();
        manager.invalidate(&module, PreservedAnalyses::all());
        assert_eq!(manager.function_names, vec!["function_1".to_string()]);
        assert_eq!(manager.control_flow.len(), 1);
        assert!(manager.control_flow[0].is_none());
    }
}
