//! Offline analysis of PE32+ images for Windows x64.

mod analysis;
pub mod cfg;
mod pe;
pub mod unwind;
use volcanica_x64 as x64;

pub use analysis::{Finding, Function, Gap, ImageMap};
pub use pe::{Headers, Section};

pub fn sha256(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    format!("{:x}", Sha256::digest(bytes))
}
