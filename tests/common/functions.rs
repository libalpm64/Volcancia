//! Probe the exact source image while its fixture is still alive. The CLI
//! reads the temporary file as data. No native path is accepted from the caller.
use std::{collections::BTreeMap, fs, process::Command};

pub fn inventory(image: &[u8], entries: &[(&str, u32)]) {
    if std::env::var_os("VOLCANICA_PILOT_INVENTORY").is_none() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("source.input");
    fs::write(&path, image).unwrap();
    let hash = volcanica::sha256(image);
    let mut command = Command::new(env!("CARGO_BIN_EXE_volcanica"));
    command
        .arg("functions")
        .arg(path)
        .args(["--json", "--sha256", &hash]);
    let mut selectors = BTreeMap::new();
    for &(name, at) in entries {
        assert!(selectors.insert(at, name).is_none());
        command.args(["--entry", &format!("{at:#x}")]);
    }
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["schema"], "volcanica.functions.x64.v1");
    for row in report["functions"].as_array().unwrap() {
        assert_eq!(row["image_sha256"], hash);
        assert_eq!(row["discovery"]["status"], "found");
        let at = u32::try_from(row["entry_rva"].as_u64().unwrap()).unwrap();
        let name = selectors.remove(&at).unwrap();
        println!(
            "VOLCANICA_FUNCTION {}",
            serde_json::json!({"fixture":name,"row":row})
        );
    }
    assert!(selectors.is_empty());
}
