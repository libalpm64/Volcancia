//! Compare survey outcomes with the branches taken by source-built x64 fixtures.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]

use std::{fs, path::Path, process::Command};
use volcanica::{cfg::Analyzer, ir::investigation::survey::survey};

#[test]
fn native_return_agreement() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    for (name, flags) in [
        (
            "return_cases.S",
            &["-shared", "-nostdlib", "-Wl,--entry,0", "-o", "cases.dll"][..],
        ),
        (
            "return_cases.cpp",
            &["-static", "cases.dll", "-o", "check.exe"][..],
        ),
    ] {
        assert!(
            Command::new("g++")
                .current_dir(dir)
                .arg(src.join(name))
                .args(flags)
                .status()
                .unwrap()
                .success()
        );
    }
    let image = fs::read(dir.join("cases.dll")).unwrap();
    let a = Analyzer::new(&image).unwrap();
    let report = survey(&a, 1).unwrap();
    let result = Command::new(dir.join("check.exe"))
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(result.status.success());
    let observations: Vec<Vec<u64>> = String::from_utf8(result.stdout)
        .unwrap()
        .lines()
        .map(|s| s.split_whitespace().map(|v| v.parse().unwrap()).collect())
        .collect();
    assert_eq!(observations.len(), 256);
    let (&stack, _) = a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "stack_word"))
        .unwrap();
    let cross = &report.json["uses"]
        .as_array()
        .unwrap()
        .iter()
        .find(|u| u["callee"] == stack && u["read"]["location"] == "rax")
        .unwrap()["cross_call"];
    assert_eq!(cross["closed"], true, "{cross}");
    let cases = cross["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2);
    for path in cases {
        let slot = &path["stack_reads"][0];
        assert_eq!(slot["caller_rsp_offset"], -8);
        let bytes = slot["forwarded_bytes"].as_array().unwrap();
        assert_eq!(bytes.len(), 4);
        assert_eq!(bytes[0]["writer"], bytes[3]["writer"]);
        assert_eq!(bytes[1]["writer"], bytes[2]["writer"]);
        assert_ne!(bytes[0]["writer"], bytes[1]["writer"]);
        assert_eq!(bytes[2]["byte"], 1);
        assert_eq!(path["known_bits"]["known"], u32::MAX);
    }
    for (n, values) in observations.iter().enumerate() {
        let selected = cases
            .iter()
            .find(|x| x["proof"]["guards"][0][2] == (n % 2 == 0))
            .unwrap();
        assert_eq!(selected["known_bits"]["value"], values[8]);
    }
    println!("256 native cross-call stack results including overlapping stores");
    let (&choice, _) = a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "choose_code"))
        .unwrap();
    let (&rule_caller, _) = a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "test_rule"))
        .unwrap();
    let mut checked = std::collections::BTreeSet::new();
    for u in report.json["uses"].as_array().unwrap().iter().filter(|u| {
        u["callee"] == choice && u["caller"] != rule_caller && u["read"]["location"] == "rax"
    }) {
        let p = &u["propagation"];
        assert_eq!(p["status"], "constant", "{p}");
        let arg = p["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|b| b["location"] == "rcx" && b["frame"] == 1)
            .unwrap();
        let n = usize::from_str_radix(
            arg["form"]["text"]
                .as_str()
                .unwrap()
                .trim_start_matches("0x"),
            16,
        )
        .unwrap();
        assert!(checked.insert(n));
        assert_eq!(p["known_bits"]["value"], observations[n][5], "{p}");
        assert_eq!(p["choices"][0]["taken"], n & 1 != 0);
        if n & 1 == 0 {
            assert_eq!(p["choices"][1]["taken"], n & 2 != 0);
        }
    }
    assert_eq!(checked.len(), 256);
    println!(
        "{} native return values across a three-way join",
        checked.len()
    );
    let (&linear, _) = a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "linear_state"))
        .unwrap();
    let mut loops = std::collections::BTreeSet::new();
    for u in report.json["uses"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|u| u["callee"] == linear && u["read"]["location"] == "rax")
    {
        let p = &u["propagation"];
        assert_eq!(p["value_status"], "constant", "{p}");
        let arg = p["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|b| b["location"] == "rcx" && b["frame"] == 1)
            .unwrap();
        let bits = arg["form"]["text"]
            .as_str()
            .unwrap()
            .trim_start_matches("0x");
        let initial = usize::from_str_radix(bits, 16).unwrap();
        assert_eq!(initial % 2, 0);
        assert!(loops.insert(initial / 2));
        assert_eq!(
            p["known_bits"]["value"],
            observations[initial / 2][7],
            "{p}"
        );
    }
    assert_eq!(loops.len(), 256);
    assert_eq!(observations[0][7], 0x1234_5678_0000_0017);
    println!(
        "{} native loop values including zero iterations",
        loops.len()
    );
    let predicates = report.json["caller_predicates"].as_array().unwrap();
    let varied = predicates
        .iter()
        .find(|p| p["caller"] == rule_caller)
        .unwrap();
    let outcome = &varied["outcome"];
    assert_eq!(outcome["reason"], "different_outcomes", "{outcome}");
    assert!(outcome["taken"].is_null());
    let rule = &outcome["by_return"][0]["decision_rule"];
    let root = &rule["tree"];
    assert_eq!(root["site"], choice + 3, "{outcome}");
    assert_eq!(root["when_false"]["site"], choice + 8, "{outcome}");
    for (n, row) in observations.iter().enumerate() {
        let arm = if n & 1 != 0 {
            &root["when_true"]
        } else if n & 2 != 0 {
            &root["when_false"]["when_true"]
        } else {
            &root["when_false"]["when_false"]
        };
        assert_eq!(arm["taken"], row[6] != 0, "input {n}: {rule}");
    }
    println!(
        "{} native branch outcomes for {}",
        observations.len(),
        rule["taken_if"]
    );
    for (col, name) in ["test_zero", "test_flags", "test_shared", "test_varies"]
        .iter()
        .enumerate()
    {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap();
        let p = predicates
            .iter()
            .find(|p| p["caller"] == entry)
            .unwrap_or_else(|| panic!("{name} {}", report.text));
        let o = &p["outcome"];
        if col == 0 {
            let bits = &p["bindings"]["rax"]["caller_binding"]["known_bits"];
            let mask = bits["known"].as_u64().unwrap();
            assert_eq!(mask, !3u64);
            assert!(
                observations
                    .iter()
                    .all(|row| row[0] & mask == bits["value"].as_u64().unwrap())
            );
        }
        if col == 3 {
            assert_eq!(o["reason"], "different_outcomes", "{p}");
            assert!(o["taken"].is_null());
            assert_eq!(o["callee_branch"]["relation"], "same", "{p}");
            let arms = o["by_return"][0]["by_edge"].as_array().unwrap();
            assert_eq!(arms.len(), 2);
            for arm in arms {
                let bit = u64::from(arm["taken"].as_bool().unwrap());
                let when = arm["required_guard"]["when"].as_bool().unwrap();
                assert!(
                    observations
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| (i & 4 == 0) == when)
                        .all(|(_, row)| row[4] == bit)
                );
            }
        } else {
            let bit = u64::from(o["taken"].as_bool().unwrap_or_else(|| panic!("{p}")));
            assert!(observations.iter().all(|row| row[col + 1] == bit), "{p}");
        }
    }
    println!(
        "{} native branch observations across four caller conditions",
        observations.len() * 4
    );
}
