//! The only native image invoked here is built from these two fixture sources.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};
use volcanica::{cfg::Analyzer, ir::investigation::investigate};

#[test]
fn native_loop_trace_matches_each_version_and_stops_at_the_call() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    let image = dir.join("words.exe");
    assert!(
        Command::new("g++")
            .current_dir(dir)
            .args(["-static", "-std=c++17", "-O2"])
            .arg(root.join("branch.cpp"))
            .arg(root.join("branch.S"))
            .arg("-o")
            .arg(&image)
            .status()
            .unwrap()
            .success()
    );
    let original = fs::read(&image).unwrap();
    let digest = volcanica::sha256(&original);
    let analyzer = Analyzer::new(&original).unwrap();
    let output = Command::new(&image).current_dir(dir).output().unwrap();
    assert!(output.status.success());
    let trace = String::from_utf8(output.stdout).unwrap();
    assert_eq!(trace.lines().count(), 2);
    for (name, s) in ["word_loop", "word_barrier"].into_iter().zip(trace.lines()) {
        let mut trial: Value = serde_json::from_str(s).unwrap();
        trial["image_sha256"] = json!(digest);
        let entry = trial["entry_rva"].as_u64().unwrap() as u32;
        let site = trial["branch_rva"].as_u64().unwrap() as u32;
        let focus = format!("branch:{site:x}");
        let input = serde_json::to_vec(&trial).unwrap();
        fs::write(dir.join("cases.json"), &input).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_volcanica"))
            .current_dir(dir)
            .args([
                "investigate",
                "words.exe",
                "--entry",
                name,
                "--focus",
                &focus,
                "--branch-cases",
                "cases.json",
                "--tokens",
                "1500",
                "--out",
                name,
            ])
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let read = |file: &str| fs::read(dir.join(name).join(file)).unwrap();
        let report: Value = serde_json::from_slice(&read("branch.json")).unwrap();
        let full: Value = serde_json::from_slice(&read("investigation.json")).unwrap();
        let llm: Value = serde_json::from_slice(&read("llm.json")).unwrap();
        assert!(read("llm.json").len() <= 3000);
        let loop_info = &full["branch"]["loop"];
        assert!(loop_info["header"].is_string());
        assert_eq!(loop_info["exits"].as_array().unwrap().len(), 2);
        let incoming = loop_info["incoming"].as_array().unwrap();
        assert_eq!(incoming.len(), 2);
        assert!(
            incoming
                .iter()
                .any(|e| e["back_edge"] == true && e["arguments"]["rdx"].is_number())
        );
        assert_eq!(full["branch"]["flags"], json!(["cf"]));
        let cases = report["cases"].as_array().unwrap();
        let loads = full["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|n| n["op"] == "load")
            .collect::<Vec<_>>();
        if name == "word_barrier" {
            assert_eq!(llm["replay"]["stopped"], 1);
            assert_eq!(cases[0]["stop"]["kind"], "indirect_call");
            assert_eq!(cases[0]["stop"]["rva"], full["cases"][0]["requires"]["rva"]);
            assert_eq!(cases[0]["events"], json!([]));
            assert_eq!(loads.len(), 1);
            assert_eq!(loads[0]["byte_sources"], json!([null, null]));
            assert!(
                loads[0]["unknown"]
                    .as_str()
                    .unwrap()
                    .contains("indirect call")
            );
            continue;
        }
        assert_eq!(full["status"], "bounded");
        assert_eq!(llm["replay"]["matched"], 8);
        assert_eq!(llm["replay"]["events"], 13);
        let last = &llm["replay"]["example"]["last_decision"];
        assert_eq!(last["first_load"]["value"], "0x103");
        assert_eq!(last["flags"]["cf"], 0);
        assert_eq!(cases.len(), 8);
        let mut checked = 0;
        for case in cases {
            assert_eq!(case["comparison"], "matched");
            for (i, event) in case["events"].as_array().unwrap().iter().enumerate() {
                assert_eq!(event["iteration"], i + 1);
                assert_eq!(event["flags"], case["observed"][i]["flags"]);
                assert_eq!(event["flags"].as_object().unwrap().len(), 6);
                assert_eq!(event["taken"], case["observed"][i]["taken"]);
                assert_eq!(event["taken"], event["flags"]["cf"] == 0);
                assert_eq!(event["loads"][0]["entry_rsp_offset"], -8);
                checked += 1;
            }
        }
        assert_eq!(checked, 13);
        assert_eq!(cases[0]["events"], json!([]));
        let events = cases[2]["events"].as_array().unwrap();
        let words: Vec<_> = events
            .iter()
            .map(|e| e["loads"][0]["value"].as_str().unwrap())
            .collect();
        assert_eq!(words, ["0x0", "0x1", "0x2", "0x103"]);
        let final_bytes = &events[3]["loads"][0]["bytes"];
        assert_ne!(
            final_bytes[0]["writer"]["rva"],
            final_bytes[1]["writer"]["rva"]
        );
        assert_ne!(
            events[0]["loads"][0]["bytes"][0]["writer"]["visit"],
            final_bytes[0]["writer"]["visit"]
        );
        assert!(
            loads
                .iter()
                .any(|n| n["byte_sources"][0]["writer"] != n["byte_sources"][1]["writer"])
        );
        let graph = investigate(&analyzer, entry, &focus, None, None, 1500).unwrap();
        assert_eq!(graph.branch_replay(&input).unwrap(), report);
        trial["cases"][2]["observed"][3]["flags"]["cf"] = json!(1);
        let conflict = graph
            .branch_replay(&serde_json::to_vec(&trial).unwrap())
            .unwrap();
        assert_eq!(conflict["cases"][2]["comparison"], "contradiction");
        assert_eq!(conflict["cases"][2]["events"], cases[2]["events"]);
        trial["branch_rva"] = json!(site + 1);
        assert!(
            graph
                .branch_replay(&serde_json::to_vec(&trial).unwrap())
                .is_err()
        );
        println!(
            "{checked} native decisions, reloaded words and {} defined flag checks matched",
            checked * 6
        );
    }
    assert_eq!(fs::read(image).unwrap(), original);
}
