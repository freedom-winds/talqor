use crate::mir::MirModule;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptLevel {
    O0,
    O1,
    O2,
}

impl OptLevel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::O0 => "O0",
            Self::O1 => "O1",
            Self::O2 => "O2",
        }
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct MirDumpConfig {
    pub before_optimization: bool,
    pub after_optimization: bool,
    pub after_each_pass: bool,
}

impl MirDumpConfig {
    pub const fn none() -> Self {
        Self {
            before_optimization: false,
            after_optimization: false,
            after_each_pass: false,
        }
    }

    pub const fn before_and_after() -> Self {
        Self {
            before_optimization: true,
            after_optimization: true,
            after_each_pass: false,
        }
    }

    pub const fn with_pass_dumps() -> Self {
        Self {
            before_optimization: true,
            after_optimization: true,
            after_each_pass: true,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct OptimizeOptions {
    pub opt_level: OptLevel,
    pub dump: MirDumpConfig,
    pub verify_module: bool,
    pub verify_after_each_pass: bool,
    pub enable_scalar_ssa: bool,
    pub enable_inlining: bool,
    pub enable_ip_specialization: bool,
    pub enable_runtime_intrinsics: bool,
    pub enable_sroa: bool,
    pub enable_bounds: bool,
    pub enable_container_fusion: bool,
    pub enable_string_builder: bool,
}

impl OptimizeOptions {
    pub const fn new(opt_level: OptLevel) -> Self {
        Self {
            opt_level,
            dump: MirDumpConfig::none(),
            verify_module: true,
            verify_after_each_pass: true,
            enable_scalar_ssa: true,
            enable_inlining: true,
            enable_ip_specialization: true,
            enable_runtime_intrinsics: true,
            enable_sroa: true,
            enable_bounds: true,
            enable_container_fusion: true,
            enable_string_builder: true,
        }
    }
}

impl Default for OptimizeOptions {
    fn default() -> Self {
        Self::new(OptLevel::O1)
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct PassResult {
    pub changed: bool,
}

impl PassResult {
    pub const fn changed() -> Self {
        Self { changed: true }
    }

    pub const fn unchanged() -> Self {
        Self { changed: false }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct PassContext {
    pub opt_level: OptLevel,
    pub enable_scalar_ssa: bool,
    pub enable_inlining: bool,
    pub enable_ip_specialization: bool,
    pub enable_runtime_intrinsics: bool,
    pub enable_sroa: bool,
    pub enable_bounds: bool,
    pub enable_container_fusion: bool,
    pub enable_string_builder: bool,
}

impl PassContext {
    pub const fn new(opt_level: OptLevel) -> Self {
        Self {
            opt_level,
            enable_scalar_ssa: true,
            enable_inlining: true,
            enable_ip_specialization: true,
            enable_runtime_intrinsics: true,
            enable_sroa: true,
            enable_bounds: true,
            enable_container_fusion: true,
            enable_string_builder: true,
        }
    }

    pub const fn with_scalar_ssa(mut self, enable_scalar_ssa: bool) -> Self {
        self.enable_scalar_ssa = enable_scalar_ssa;
        self
    }

    pub const fn with_inlining(mut self, enable_inlining: bool) -> Self {
        self.enable_inlining = enable_inlining;
        self
    }

    pub const fn with_ip_specialization(mut self, enable_ip_specialization: bool) -> Self {
        self.enable_ip_specialization = enable_ip_specialization;
        self
    }

    pub const fn with_runtime_intrinsics(mut self, enable_runtime_intrinsics: bool) -> Self {
        self.enable_runtime_intrinsics = enable_runtime_intrinsics;
        self
    }

    pub const fn with_sroa(mut self, enable_sroa: bool) -> Self {
        self.enable_sroa = enable_sroa;
        self
    }

    pub const fn with_bounds(mut self, enable_bounds: bool) -> Self {
        self.enable_bounds = enable_bounds;
        self
    }

    pub const fn with_container_fusion(mut self, enable_container_fusion: bool) -> Self {
        self.enable_container_fusion = enable_container_fusion;
        self
    }

    pub const fn with_string_builder(mut self, enable_string_builder: bool) -> Self {
        self.enable_string_builder = enable_string_builder;
        self
    }
}

pub trait MirPass {
    fn name(&self) -> &'static str;
    fn run(&self, module: &mut MirModule, ctx: &mut PassContext) -> PassResult;
}
