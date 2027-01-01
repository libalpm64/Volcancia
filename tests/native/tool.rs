use std::{path::Path, process::Command};

#[track_caller]
pub fn run(dir: &Path, program: impl AsRef<Path>, args: &[&str]) {
    let program = program.as_ref();
    let out = Command::new(program)
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{program:?} {args:?} {} {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
}
