//! Assemble a synthetic Windows DLL for static inspection.
#[path = "tool.rs"]
mod tool;
use std::fs;

/// Optional imports specify the definition filename, its text and the import library.
#[track_caller]
pub fn assemble(stem: &str, source: &str, imports: Option<(&str, &str, &str)>) -> Vec<u8> {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let asm = format!("{stem}.s");
    let object = format!("{stem}.o");
    let dll = format!("{stem}.dll");
    fs::write(dir.join(&asm), source).unwrap();
    let mut args = vec![
        "-shared",
        "--export-all-symbols",
        "-e",
        "0",
        "-o",
        &dll,
        &object,
    ];
    if let Some((file, text, lib)) = imports {
        fs::write(dir.join(file), text).unwrap();
        tool::run(dir, "dlltool", &["-d", file, "-l", lib]);
        args.push(lib);
    }
    tool::run(dir, "as", &["-o", &object, &asm]);
    tool::run(dir, "ld", &args);
    fs::read(dir.join(dll)).unwrap()
}
