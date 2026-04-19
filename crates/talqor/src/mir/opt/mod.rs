mod cfg;
mod const_prop;
mod pass;
mod pipeline;
mod verify;

pub use cfg::CfgSimplifyPass;
pub use const_prop::LocalConstCopyPropPass;
pub use pass::{MirDumpConfig, MirPass, OptLevel, OptimizeOptions, PassContext, PassResult};
pub use pipeline::{optimize_module, ModuleStats, OptimizationReport, PassReport};
pub use verify::{verify_function, verify_module};
