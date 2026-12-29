//! Only the CLI runs. The fixture DLL is read as data.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]

use serde_json::{Value, json};
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn fixture() -> tempfile::TempDir {
    let d = tempfile::tempdir().unwrap();
    // A DIV with no proof of AH initialization must stay blocked even
    // though prepared byte divisions and carry rotations now compile.
    fs::write(
        d.path().join("unknown.s"),
        r#"
.section .drectve
.ascii " -export:unknown_high"
.text
.globl unknown_high
.seh_proc unknown_high
unknown_high:
.seh_endprologue
divb %cl
ret
.seh_endproc
"#,
    )
    .unwrap();
    let status = Command::new("gcc")
        .current_dir(d.path())
        .args(["-shared", "-Wl,--no-insert-timestamp"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/integer.S"))
        .args(["unknown.s", "-o", "owned.dll"])
        .status()
        .unwrap();
    assert!(status.success());
    d
}

fn run(d: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .current_dir(d)
        .args(["functions", "owned.dll", "--json"])
        .args(args)
        .output()
        .unwrap()
}

fn rows(out: Output) -> Vec<Value> {
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["schema"], "volcanica.functions.x64.v1");
    report["functions"].as_array().unwrap().clone()
}

#[test]
fn functions_keep_independent_results_when_ssa_declines() {
    let tmp = fixture();
    let d = tmp.path();
    let items = rows(run(
        d,
        &["--entry", "sum64,unknown_high", "--entry", "sum64"],
    ));
    assert_eq!(items.len(), 2);
    assert!(
        items
            .iter()
            .all(|r| r["observations"] == json!([]) && r["discovery"]["status"] == "found")
    );
    assert_eq!(items[0]["ssa"]["status"], "emitted");
    assert_eq!(items[1]["ir"]["status"], "verified");
    assert_eq!(items[1]["structural"]["status"], "relocated");
    assert_eq!(items[1]["ssa"]["status"], "blocked");
    assert!(
        items[1]["ssa"]["reason"]
            .as_str()
            .unwrap()
            .contains("high half")
    );
    let address = items[0]["entry_rva"].as_u64().unwrap();
    let select = format!("{address:#x},{:#x}", address + 1);
    let again = rows(run(d, &["--entry", &select]));
    assert_eq!(again[0], items[0]);
    assert_eq!(again[1]["discovery"]["status"], "missing");
    assert_eq!(again[1]["ssa"]["status"], "unavailable");
    assert!(
        !run(d, &["--entry", "sum64", "--sha256", &"0".repeat(64)])
            .status
            .success()
    );
}

#[test]
fn observations_require_exact_image_and_entry_and_never_override_compilation() {
    let tmp = fixture();
    let d = tmp.path();
    let mut input = rows(run(d, &["--entry", "sum64"])).remove(0);
    let probe = input["ssa"].clone();
    input["ssa"] = json!({"status":"blocked"});
    input["observations"] = json!([{
        "case":"sum64","scope":"function","route":"ir","backend":"ir",
        "output_sha256":null,"total":3,"held_out":1,"matched":2,
        "conditional":null,"stop":null
    }]);
    let check = |items: Vec<Value>| {
        fs::write(
            d.join("saved.json"),
            serde_json::to_vec(&json!({
                "schema":"volcanica.functions.x64.v1","functions":items
            }))
            .unwrap(),
        )
        .unwrap();
        run(d, &["--entry", "sum64,rcl8", "--evidence", "saved.json"])
    };
    let merged = rows(check(vec![input.clone()]));
    assert_eq!(merged[0]["ssa"], probe);
    assert_eq!(merged[0]["observations"][0]["matched"], 2);
    assert_eq!(merged[1]["observations"], json!([]));
    assert!(!check(vec![input.clone(), input.clone()]).status.success());
    let mut wrong = input.clone();
    wrong["image_sha256"] = json!("f".repeat(64));
    assert!(!check(vec![wrong]).status.success());
    input["observations"][0]["stop"] = json!("declined");
    assert!(!check(vec![input]).status.success());
}
