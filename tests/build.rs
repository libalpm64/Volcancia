use serde_json::Value;
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    path::Path,
    process::{Command, Stdio},
};

fn builder(root: &Path, out: &str) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_volcanica"));
    c.current_dir(root).args(["build", "--out-dir", out]);
    c
}

fn build(c: &mut Command) -> Value {
    let r = c.output().unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    serde_json::from_slice(&r.stdout).unwrap()
}

fn sources(root: &Path) {
    for (name, src) in [
        ("scan", include_str!("../examples/programs/scan.vc")),
        ("checkout", include_str!("../examples/programs/checkout.vc")),
        (
            "histogram",
            include_str!("../examples/programs/histogram.vc"),
        ),
    ] {
        fs::write(root.join(format!("{name}.vc")), src).unwrap()
    }
}

#[test]
fn serial_parallel_and_single_objects_match_without_assembler() {
    let d = tempfile::tempdir().unwrap();
    let dir = d.path();
    sources(dir);
    for speed in [false, true] {
        let flags = if speed { vec!["--speed"] } else { vec![] };
        let files = ["scan.vc", "checkout.vc", "histogram.vc"];
        let serial = build(
            builder(dir, "serial")
                .args(&flags)
                .args(["-j", "1"])
                .args(files)
                .env("PATH", ""),
        );
        let parallel = build(
            builder(dir, "parallel")
                .args(&flags)
                .args(["-j", "3"])
                .args(files)
                .env("PATH", ""),
        );
        assert_eq!(serial["workers"], 1);
        assert_eq!(parallel["workers"], 3);
        for (j, path) in files.iter().enumerate() {
            let symbol = path.strip_suffix(".vc").unwrap();
            let object = format!("{symbol}.obj");
            assert_eq!(parallel["objects"][j]["symbol"], symbol);
            let expected = fs::read(dir.join("serial").join(&object)).unwrap();
            assert_eq!(
                expected,
                fs::read(dir.join("parallel").join(&object)).unwrap()
            );
            let output = format!("{symbol}-{speed}.obj");
            let r = Command::new(env!("CARGO_BIN_EXE_volcanica"))
                .current_dir(dir)
                .env("PATH", "")
                .args([
                    "compile",
                    path,
                    "--program",
                    "--symbol",
                    symbol,
                    "--object",
                    &output,
                ])
                .args(&flags)
                .output()
                .unwrap();
            assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
            assert_eq!(expected, fs::read(dir.join(output)).unwrap());
        }
        let again = build(builder(dir, "parallel").args(&flags).args(files));
        assert_eq!(again["cached"], 3);
        assert_eq!(again["workers"], 0);
    }
}

#[test]
fn persistent_edit_revert_errors_and_cache_invalidation() {
    let d = tempfile::tempdir().unwrap();
    let root = d.path();
    sources(root);
    let args = ["--speed", "scan.vc", "checkout.vc", "histogram.vc"];
    let mut child = builder(root, "obj")
        .args(args)
        .arg("--serve")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut writer = child.stdin.take().unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
    let mut request = || -> Value {
        writeln!(writer, "build").unwrap();
        serde_json::from_str(&lines.next().unwrap().unwrap()).unwrap()
    };
    assert_eq!(request()["compiled"], 3);
    assert_eq!(request()["cached"], 3);
    let scan = root.join("scan.vc");
    let original = fs::read_to_string(&scan).unwrap();
    let original_obj = fs::read(root.join("obj/scan.obj")).unwrap();
    fs::write(&scan, original.replace("17, 11", "23, 11")).unwrap();
    let result = request();
    assert_eq!(result["compiled"], 1);
    assert_eq!(result["cached"], 2);
    assert_ne!(original_obj, fs::read(root.join("obj/scan.obj")).unwrap());
    fs::write(&scan, original).unwrap();
    assert_eq!(request()["restored"], 1);
    assert_eq!(original_obj, fs::read(root.join("obj/scan.obj")).unwrap());
    fs::write(&scan, "fn main()->u64{return 1}").unwrap();
    fs::write(root.join("checkout.vc"), "broken").unwrap();
    assert_eq!(request()["ok"], false);
    assert_eq!(original_obj, fs::read(root.join("obj/scan.obj")).unwrap());
    sources(root);
    assert_eq!(request()["cached"], 3);
    writeln!(writer, "quit").unwrap();
    assert!(child.wait().unwrap().success());
    let cold = build(builder(root, "obj").args(args));
    assert_eq!(cold["cached"], 3);
    let more = build(builder(root, "obj").args(args).args(["--trials", "65"]));
    assert_eq!(more["compiled"], 3);
    fs::write(root.join("obj/scan.obj"), "edited").unwrap();
    assert!(
        !builder(root, "obj")
            .args(args)
            .output()
            .unwrap()
            .status
            .success()
    );
    assert_eq!(fs::read(root.join("obj/scan.obj")).unwrap(), b"edited");
}

#[test]
fn collisions_and_unmanaged_outputs_fail_closed() {
    let d = tempfile::tempdir().unwrap();
    let root = d.path();
    sources(root);
    fs::create_dir(root.join("obj")).unwrap();
    fs::write(root.join("obj/scan.obj"), "existing").unwrap();
    for files in [&["checkout.vc", "Checkout.vc"][..], &["scan.vc"]] {
        assert!(
            !builder(root, "obj")
                .args(files)
                .output()
                .unwrap()
                .status
                .success()
        );
    }
    assert_eq!(fs::read(root.join("obj/scan.obj")).unwrap(), b"existing");
    assert!(!root.join("obj/checkout.obj").exists());
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn windows_accepts_small_and_large_unwind_records() {
    let d = tempfile::tempdir().unwrap();
    let root = d.path();
    sources(root);
    build(builder(root, "obj").args(["scan.vc", "checkout.vc"]));
    fs::write(root.join("verify.cpp"), include_str!("native/build.cpp")).unwrap();
    let out = Command::new("g++")
        .current_dir(root)
        .args([
            "-std=c++20",
            "-O2",
            "-static",
            "verify.cpp",
            "obj/scan.obj",
            "obj/checkout.obj",
            "-o",
            "verify.exe",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(root.join("verify.exe"))
        .current_dir(root)
        .status()
        .unwrap();
    assert!(run.success(), "native unwind validation failed {run}");
}
