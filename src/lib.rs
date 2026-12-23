//! Compatibility exports for applications using the original Volcanica API.
//! New library consumers can depend directly on `volcanica-sdk` without the CLI.
pub mod object;
pub use volcanica_observe::checkout;
pub use volcanica_sdk::{
    Finding, Function, Gap, Headers, ImageMap, Section, cfg, codegen, lang, program, sha256,
    unwind, x64,
};

/// Original SSA API, including the historical backend path.
pub mod ir {
    pub use volcanica_sdk::codegen as backend;
    pub use volcanica_sdk::ir::*;
}
