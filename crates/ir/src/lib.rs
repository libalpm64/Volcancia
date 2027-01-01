//! Typed SSA, lifting, dataflow, optimization, interpretation and verification.
//! Code generation and application-specific observation import live downstream.
use volcanica_core::{cfg, sha256};
use volcanica_x64 as x64;

// Keep the ir namespace while resolving its children directly under src/.
#[path = "ir.rs"]
mod ir;
pub mod simd_rules;
pub use ir::*;

#[cfg(test)]
#[path = "../build.rs"]
mod rule_compiler;
