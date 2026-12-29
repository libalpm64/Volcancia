//! The only native image invoked here is built from these two fixture sources.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};
use volcanica::{cfg::Analyzer, ir::investigation::investigate};
#[path = "common/functions.rs"]
mod functions;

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

#[test]
fn loop_execution_pilot() {
    use std::collections::{BTreeMap, BTreeSet};
    use volcanica::{
        codegen::{framed::RangeCompiler, structural::Image},
        ir::{self, Location::*},
    };

    // (limit, start) pairs fixed before probing. Reserve the final six
    // for the same comparison after the three development cases.
    const INPUTS: [(u32, u32); 9] = [
        (0, 0),
        (2, 0),
        (8, 0),
        (0, 65535),
        (3, 254),
        (6, 1),
        (2, 32768),
        (4, 65535),
        (8, 65536),
    ];
    const DEVELOPMENT: usize = 3;
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    let link = |name: &str, placement: Option<u32>, reduced: bool| {
        let mut cmd = Command::new("g++");
        cmd.current_dir(dir)
            .args([
                "-static",
                "-std=c++17",
                "-O2",
                "-Wl,--image-base,0x140000000",
                "-Wl,--no-insert-timestamp",
            ])
            .arg(root.join("branch_pilot.cpp"))
            .arg(root.join("branch.S"));
        if reduced {
            // Preprocess only the temporary build. The original assembly
            // and its normal replay controls keep their exact source hashes.
            cmd.arg("-Dlahf=nop");
        }
        if let Some(rva) = placement {
            cmd.args(["-DRELOCATED", "copy.s"]).arg(format!(
                "-Wl,--section-start,.verify={:#x}",
                0x140000000u64 + u64::from(rva)
            ));
        }
        let out = cmd.args(["-o", name]).output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        fs::read(dir.join(name)).unwrap()
    };
    let original = link("original.exe", None, false);
    let digest = volcanica::sha256(&original);
    let a = Analyzer::new(&original).unwrap();
    let entry = *a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|s| s == "word_loop"))
        .unwrap()
        .0;
    let graph = a.at(entry).unwrap();
    functions::inventory(&original, &[("loop", entry)]);
    assert!(graph.issues.is_empty() && graph.unvisited.is_empty());
    let source_row = a.map().lookup(entry).unwrap();
    let dest = a.map().headers.image_size + (entry & 15);
    let fragment = Image::new(&a)
        .unwrap()
        .lift(entry)
        .unwrap()
        .relocate(dest)
        .unwrap();
    assert_eq!(fragment.retained, 0);
    let lahf = graph
        .instructions()
        .find(|x| x.instruction.mnemonic == "lahf")
        .unwrap();
    assert_eq!(fragment.bytes[(lahf.rva - entry) as usize], 0x9f);
    fs::write(
        dir.join("copy.s"),
        r#"
.section .verify,"xr"
.globl relocated_loop
relocated_loop:
.incbin "body.bin"
.section .pdata,"dr"
.incbin "row.bin"
"#,
    )
    .unwrap();
    fs::write(dir.join("body.bin"), &fragment.bytes).unwrap();
    fs::write(dir.join("row.bin"), fragment.pdata().unwrap()).unwrap();
    let linked = link("structural.exe", Some(dest), false);
    let b = Analyzer::new(&linked).unwrap();
    let row = b.map().lookup(dest).unwrap();
    assert_eq!(Some(row.range), fragment.runtime);
    assert_eq!(row.range.unwind_rva, source_row.range.unwind_rva);
    assert!(row.unwind.is_some());
    assert_eq!(json!(row.unwind), json!(source_row.unwind));
    assert_eq!(
        b.code_bytes(dest, fragment.end_rva).unwrap(),
        fragment.bytes
    );
    assert_eq!(
        a.code_bytes(entry, source_row.range.end_rva).unwrap(),
        b.code_bytes(entry, source_row.range.end_rva).unwrap()
    );

    let ir = ir::lift_independent(&graph).unwrap();
    ir.verify().unwrap();
    let optimized = ir.optimize().unwrap().0;
    let mut memory = ir::Snapshot::default();
    memory.scratch(0x8008 - 40, 40).unwrap();
    const BUFFER: u64 = 0x20000;
    const INITIAL: [u8; 80] = [0xa5; 80];
    memory.insert_writable(BUFFER - 8, &INITIAL).unwrap();
    let run = |name: &str, rva: u32, limit: u32, start: u32| {
        let out = Command::new(dir.join(name))
            .current_dir(dir)
            .args([limit.to_string(), start.to_string()])
            .output()
            .unwrap();
        assert!(out.status.success(), "{name}, limit={limit}, start={start}");
        assert_eq!(out.stdout[..4], rva.to_le_bytes(), "wrong native entry");
        <[u8; 80]>::try_from(&out.stdout[4..]).unwrap()
    };
    let mut paths = BTreeSet::new();
    let mut decisions = 0;
    let mut taken = 0;
    let mut visits = Vec::new();
    for (limit, start) in INPUTS {
        let expected = run("original.exe", entry, limit, start);
        let copied = run("structural.exe", dest, limit, start);
        let regs = BTreeMap::from([
            (Rsp, 0x8008),
            (Rcx, u64::from(limit)),
            (Rdx, u64::from(start)),
            (R8, BUFFER),
        ]);
        let (state, _) = ir.run_checked(&optimized, &regs, &memory, 20_000).unwrap();
        assert!(state.return_rva.is_some());
        let mut predicted = INITIAL;
        for (&addr, bits) in state.written.range(BUFFER - 8..BUFFER + 72) {
            predicted[(addr - (BUFFER - 8)) as usize] = bits.concrete(ir::Type::I8).unwrap() as u8;
        }
        // The function returns void. Compare every record byte, including
        // the reloaded word, OF, LAHF (CF/PF/AF/ZF/SF), direction and padding.
        assert_eq!(predicted, expected, "IR limit={limit}, start={start}");
        assert_eq!(copied, expected, "structural limit={limit}, start={start}");
        assert_eq!(&expected[..8], &INITIAL[..8]);
        let mut n = 0;
        let mut accepted = false;
        for record in expected[8..72].chunks_exact(8).take(limit as usize) {
            assert!(record[2] <= 1 && record[4] <= 1);
            assert_eq!(record[4], 1 - (record[3] & 1));
            assert_eq!(&record[5..], &[0xa5; 3]);
            n += 1;
            if record[4] == 1 {
                accepted = true;
                taken += 1;
                break;
            }
        }
        assert_eq!(&expected[8 + 8 * n..], &INITIAL[8 + 8 * n..]);
        visits.push(n);
        decisions += n;
        paths.insert(if limit == 0 {
            "zero"
        } else if accepted {
            "early"
        } else {
            "normal"
        });
    }
    assert_eq!(visits, [0, 2, 4, 0, 3, 3, 1, 1, 4]);
    let report = |route: &str,
                  output: Option<String>,
                  emitted: Option<bool>,
                  executed: bool,
                  detail: Value| {
        let total = if executed { INPUTS.len() } else { 0 };
        let row = json!({
            "case":"loop", "route":route, "image_sha256":digest, "output_sha256":output,
            "discovered":true, "emitted":emitted, "linked":emitted,
            "executed":executed, "matched":(executed && route != "native").then_some(total),
            "total":total, "held_out":total.saturating_sub(DEVELOPMENT),
            "paths":if executed { json!(paths) } else { json!([]) },
            "conditional":emitted.map(|_|false),
            "detail":detail
        });
        println!("VOLCANICA_PILOT {row}");
    };
    let common = json!({"inputs_limit_start":INPUTS,"visits":visits,"decisions":decisions,
        "taken":taken,"defined_flags":6*decisions,"bytes_per_case":80,"return_type":"void",
        "blocks":graph.blocks.len()});
    report("native", Some(digest.clone()), None, true, common.clone());
    report("ir", None, None, true, common.clone());
    let mut detail = common.clone();
    detail["encoded"] = json!(fragment.encoded);
    detail["retained"] = json!(fragment.retained);
    detail["encoded_instruction"] = json!({"rva":lahf.rva,"mnemonic":"lahf","byte":"9f"});
    detail["destination_rva"] = json!(dest);
    report(
        "structural",
        Some(volcanica::sha256(&linked)),
        Some(true),
        true,
        detail,
    );

    let rebuild = |analyzer: &Analyzer<'_>, name: &str, reduced: bool| {
        let compiler = RangeCompiler::new(analyzer).unwrap();
        let volcanica::codegen::framed::CompiledRange::Independent(body, None) =
            compiler.compile(entry).unwrap()
        else {
            panic!("expected independent SSA for the observation fixture");
        };
        body.source.verify().unwrap();
        body.generated.verify().unwrap();
        assert!(body.memory_equivalence.is_none());
        assert!(
            body.fragment
                .fixups
                .iter()
                .all(|fix| matches!(fix.target, volcanica::codegen::Reference::Local { .. }))
        );
        // This fixture has one stack allocation, no callee bindings and only
        // fragment-local jumps. Let the assembler emit its fresh unwind record.
        assert_eq!(body.frame.prologue.len(), 1);
        let boundary = body.frame.prologue[0].end_offset;
        let allocation = body.frame.allocation;
        fs::write(dir.join("body.bin"), &body.fragment.bytes).unwrap();
        fs::write(
            dir.join("copy.s"),
            format!(
                r#"
.section .verify,"xr"
.globl relocated_loop
.seh_proc relocated_loop
relocated_loop:
.incbin "body.bin",0,{boundary}
.seh_stackalloc {allocation}
.seh_endprologue
.incbin "body.bin",{boundary}
.seh_endproc
"#
            ),
        )
        .unwrap();
        let placed = link(name, Some(dest), reduced);
        let copy = Analyzer::new(&placed).unwrap();
        let row = copy.map().lookup(dest).unwrap();
        assert_eq!(row.range.begin_rva, dest);
        body.frame
            .check_unwind(row.unwind.as_ref().unwrap())
            .unwrap();
        assert_eq!(
            copy.code_bytes(dest, row.range.end_rva).unwrap(),
            body.fragment.bytes
        );
        (placed, body.fragment.bytes.len())
    };
    let (rebuilt, size) = rebuild(&a, "ssa.exe", false);
    for (limit, start) in INPUTS {
        let full = run("original.exe", entry, limit, start);
        let actual = run("ssa.exe", dest, limit, start);
        assert_eq!(actual, full, "SSA limit={limit}, start={start}");
    }
    // Isolate the effect of observation itself. Keep this result outside
    // the primary route counts. Replacing LAHF changes the recorded flags.
    let variant = link("baseline.exe", None, true);
    let v = Analyzer::new(&variant).unwrap();
    let mut expected_code = a
        .code_bytes(entry, source_row.range.end_rva)
        .unwrap()
        .to_vec();
    expected_code[(lahf.rva - entry) as usize] = 0x90;
    let source = v.map().lookup(entry).unwrap();
    assert_eq!(source.range, source_row.range);
    assert_eq!(
        v.code_bytes(entry, source.range.end_rva).unwrap(),
        expected_code
    );
    let (placed, reduced_size) = rebuild(&v, "reduced.exe", true);
    for (limit, start) in INPUTS {
        let reduced = run("baseline.exe", entry, limit, start);
        let rebuilt = run("reduced.exe", dest, limit, start);
        assert_eq!(rebuilt, reduced, "reduced SSA limit={limit}, start={start}");
        let mut full = run("original.exe", entry, limit, start);
        // Cross-fixture comparison excludes only the AH byte written at
        // each visited record. The two reduced versions compare all bytes.
        for (a, b) in full[8..72]
            .chunks_exact_mut(8)
            .zip(reduced[8..72].chunks_exact(8))
        {
            if a[4] <= 1 {
                a[3] = b[3];
            }
        }
        assert_eq!(
            full, reduced,
            "changed control flow or non-LAHF data at {limit}, {start}"
        );
    }
    let control = json!({
        "image_sha256":volcanica::sha256(&variant),
        "output_sha256":volcanica::sha256(&placed),
        "instruction_rva":lahf.rva, "replacement":"LAHF to NOP",
        "matched":INPUTS.len(), "held_out":INPUTS.len()-DEVELOPMENT,
        "native_bytes":expected_code.len(), "ssa_bytes":reduced_size,
        "checked":"All 80 bytes within variant. Exclude sampled AH at each visit across variants."
    });
    let mut detail = common;
    detail["control"] = control;
    detail["ssa_bytes"] = json!(size);
    detail["destination_rva"] = json!(dest);
    detail["verified_ir"] = json!(true);
    report(
        "ssa",
        Some(volcanica::sha256(&rebuilt)),
        Some(true),
        true,
        detail,
    );
}
