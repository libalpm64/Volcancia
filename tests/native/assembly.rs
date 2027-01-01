//! Assemble synthetic Windows frames with the shared GNU assembler macros.
use std::{fs, io, path::Path};

#[path = "tool.rs"]
mod tool;
pub use tool::run;

pub fn write_assembly(path: impl AsRef<Path>, source: impl AsRef<[u8]>) -> io::Result<()> {
    let macros = include_bytes!("frames.inc");
    fs::write(path, [macros.as_slice(), source.as_ref()].concat())
}

pub fn entry(a: &volcanica::cfg::Analyzer<'_>, name: &str) -> u32 {
    *a.map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|s| s == name))
        .unwrap_or_else(|| panic!("missing fixture export {name}"))
        .0
}
