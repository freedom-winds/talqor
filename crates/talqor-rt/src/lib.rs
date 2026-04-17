//! Talqor Runtime — static library for AOT-compiled binaries.
//!
//! Re-exports all runtime C ABI functions from the talqor crate.
//! This crate compiles to a .lib/.a static library that gets linked
//! with AOT-compiled Talqor object files to produce native executables.

// Re-export all runtime symbols so the linker can find them
pub use talqor::runtime::*;
