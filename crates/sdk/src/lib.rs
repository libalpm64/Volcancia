//! Library entry points for offline analysis of Windows x64 images.
//! Consumers can depend on the individual crates for a smaller dependency graph.
//!
//! Inspect a recorded entry without loading the image into the process.
//!
//! ```
//! use volcanica_sdk::{cfg::Analyzer, ir};
//!
//! fn inspect(bytes: &[u8], entry: u32) -> Result<(usize, bool), Box<dyn std::error::Error>> {
//!     let image = Analyzer::new(bytes)?;
//!     let function = ir::lift_at(&image, entry)?;
//!     Ok((function.blocks.len(), function.is_partial()))
//! }
//!
//! assert!(inspect(&[], 0).is_err());
//! ```
pub mod program;
pub use volcanica_codegen as codegen;
pub use volcanica_core::{Finding, Function, Gap, Headers, ImageMap, Section, cfg, sha256, unwind};
pub use volcanica_ir as ir;
pub use volcanica_lang as lang;
pub use volcanica_x64 as x64;
