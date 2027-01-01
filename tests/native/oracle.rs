//! Link a test-owned assembly listing and its C++ reference in the specified order.
#[path = "tool.rs"]
mod tool;
use std::fs;

#[track_caller]
pub fn check(assembly: &str, reference: &str, sources: [&str; 2], exe: &str) {
    let dir = tempfile::tempdir().unwrap();
    for source in sources {
        let text = if source.ends_with(".s") {
            assembly
        } else {
            reference
        };
        fs::write(dir.path().join(source), text).unwrap();
    }
    let path = dir.path().join(exe);
    tool::run(
        dir.path(),
        "g++",
        &[
            "-std=c++17",
            "-O2",
            "-static",
            sources[0],
            sources[1],
            "-o",
            exe,
        ],
    );
    tool::run(dir.path(), &path, &[]);
}
