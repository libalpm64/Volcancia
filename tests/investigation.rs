//! Checkout is inspected as bytes. Only the separate source-built meter fixture
//! executes to supply its own independent input and native return.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use serde_json::Value;
use std::{collections::BTreeSet, fs, path::Path, process::Command};

#[test]
fn checkout_investigation_is_reproducible_across_builds() {
    let tmp = tempfile::tempdir().unwrap();
    let repo = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut expected = None;
    for mode in ["-O0", "-O2"] {
        let dir = tmp.path().join(mode);
        fs::create_dir(&dir).unwrap();
        assert!(
            Command::new("g++")
                .current_dir(&dir)
                .args([
                    "-std=c++17",
                    mode,
                    "-static",
                    "-shared",
                    "-fno-optimize-sibling-calls"
                ])
                .arg(repo.join("tests/native/pricing.cpp"))
                .args(["-o", "pricing.dll"])
                .status()
                .unwrap()
                .success()
        );
        let run = |out: &str| {
            Command::new(env!("CARGO_BIN_EXE_volcanica"))
                .current_dir(&dir)
                .args([
                    "investigate",
                    "pricing.dll",
                    "--entry",
                    "pricing!total",
                    "--focus",
                    "eax",
                    "--layout",
                ])
                .arg(repo.join("examples/checkout-layout.json"))
                .args(["--out", out])
                .output()
                .unwrap()
        };
        for out in ["first", "second"] {
            let result = run(out);
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
        assert!(
            !run("first").status.success(),
            "never overwrite existing bundles"
        );
        let read = |file: &str| fs::read(dir.join("first").join(file)).unwrap();
        for file in ["investigation.json", "llm.json", "context.json"] {
            assert_eq!(read(file), fs::read(dir.join("second").join(file)).unwrap());
        }
        let full: Value = serde_json::from_slice(&read("investigation.json")).unwrap();
        let llm: Value = serde_json::from_slice(&read("llm.json")).unwrap();
        assert_eq!(full["status"], "symbolic");
        assert_eq!(full["derived"]["form"], "u32(subtotal + fee - discount)");
        assert_eq!(llm["derived"], full["derived"]);
        assert_eq!(full["subject"]["width_bits"], 32);
        let nodes = full["nodes"].as_array().unwrap();
        let ids: BTreeSet<_> = nodes.iter().map(|n| n["id"].as_str().unwrap()).collect();
        assert_eq!(ids.len(), nodes.len());
        for n in nodes {
            assert!(full["instructions"][n["rva"].as_str().unwrap()].is_string());
            for d in n["inputs"].as_array().into_iter().flatten() {
                assert!(ids.contains(d.as_str().unwrap()));
            }
        }
        let cases = full["cases"].as_array().unwrap();
        assert_eq!(cases.len(), 2);
        let forms: Vec<_> = cases
            .iter()
            .map(|c| {
                let g = &c["guards"][0];
                assert_eq!(g["condition"], "(discount == 0)");
                assert!(ids.contains(g["id"].as_str().unwrap()));
                assert!(ids.contains(c["output"].as_str().unwrap()));
                (g["taken"].clone(), c["form"].clone())
            })
            .collect();
        assert_eq!(forms[0].1, "u32((fee + subtotal))");
        assert_eq!(forms[1].1, "u32((subtotal + (fee - discount)))");
        if let Some(prev) = &expected {
            assert_eq!(prev, &forms);
        }
        expected = Some(forms);
        assert!(llm["omitted_nodes"].as_u64().unwrap() > 0);
        assert!(read("llm.json").len() <= 4000);
        assert_eq!(llm["omitted_cases"], 0);
        assert!(
            llm["evidence"]
                .as_array()
                .unwrap()
                .iter()
                .all(|n| ids.contains(n["id"].as_str().unwrap()))
        );
    }
}

#[test]
fn independent_meter_observation_keeps_unknown_bits_and_conflicts() {
    use volcanica::{
        cfg::Analyzer,
        ir::investigation::{
            investigate,
            observation::{Replay, Sample},
        },
    };
    let tmp = tempfile::tempdir().unwrap();
    let exe = tmp.path().join("meter.exe");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/meter.cpp");
    assert!(
        Command::new("g++")
            .current_dir(tmp.path())
            .args(["-std=c++17", "-O2", "-static"])
            .arg(src)
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap()
            .success()
    );
    let run = Command::new(&exe).current_dir(tmp.path()).output().unwrap();
    assert!(run.status.success());
    let raw = run.stdout;
    assert_eq!(raw.len(), 12);
    let image = fs::read(&exe).unwrap();
    let a = Analyzer::new(&image).unwrap();
    let entry = volcanica::checkout::export(&a, "decode_meter").unwrap();
    let layout = serde_json::from_value(serde_json::json!({"register":"rcx","fields":[
        {"offset":0,"bits":32,"name":"reading"},{"offset":4,"bits":32,"name":"toggle"}]}))
    .unwrap();
    let graph = investigate(&a, entry, "eax", None, Some(&layout), 2000).unwrap();
    let original = graph.full.clone();
    let replay = Replay::new(&graph).unwrap();
    let digest = volcanica::sha256(&raw);
    let mut sample = Sample {
        image_sha256: &a.map().sha256,
        entry_rva: entry,
        trace_sha256: &digest,
        event: 2,
        object: 1,
        allocated: 1,
        released: 3,
        ptr: 0x10000,
        bytes: &raw[..8],
        known: &[255; 8],
        observed_eax: u32::from_le_bytes(raw[8..].try_into().unwrap()),
    };
    let complete = replay.apply(&sample).unwrap();
    assert_eq!(complete["comparison"], "matched");
    assert_eq!(complete["delta"]["sample_unknowns_before"], 2);
    assert_eq!(complete["delta"]["sample_unknowns_after"], 0);
    sample.known = &[0xf0, 255, 255, 255, 255, 255, 255, 255];
    let partial = replay.apply(&sample).unwrap();
    assert_eq!(partial["comparison"], "partial");
    assert_eq!(partial["selected"]["known_mask"], "0xfffffff0");
    assert_eq!(partial["delta"]["sample_unknowns_after"], 1);
    assert_eq!(partial["inputs"][0]["value"], 0x57341270);
    sample.observed_eax ^= 0x10;
    assert_eq!(
        replay.apply(&sample).unwrap()["comparison"],
        "contradiction"
    );
    sample.known = &[255; 8];
    sample.observed_eax ^= 0x10;
    assert_eq!(replay.apply(&sample).unwrap(), complete);
    assert_eq!(graph.full, original);
    sample.released = 2;
    assert!(replay.apply(&sample).is_err());
    sample.released = 3;
    sample.entry_rva += 1;
    assert!(replay.apply(&sample).is_err());
}
