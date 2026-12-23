//! Only the known sums, trip checks and reference interpreter in our source-built fixture run.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};
use volcanica::{
    cfg::Analyzer,
    ir::{self, Location::*, Type, investigation::investigate},
};

fn check_conditional_callee(a: &Analyzer<'_>) {
    for name in [
        "address_call",
        "address_load",
        "address_cycle",
        "address_flags",
    ] {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap();
        let before = serde_json::to_value(a.at(entry).unwrap()).unwrap();
        let doc = investigate(a, entry, "rax", None, None, 2000).unwrap();
        let c = &doc.full["cross_block"];
        let site = &c["behavior"]["boundaries"][0];
        let candidate = &site["static_candidate"];
        assert_eq!(c["indirect"][0]["target_verified"], false);
        assert_eq!(candidate["target_verified"], false);
        assert_eq!(candidate["if_low_image_base_bits_zero"], 0);
        assert_eq!(before, serde_json::to_value(a.at(entry).unwrap()).unwrap());
        let ptr = &candidate["leaf_rax"];
        if matches!(name, "address_cycle" | "address_load") {
            assert_eq!(candidate["status"], "stopped");
            assert!(ptr.is_null());
            assert!(candidate["caller_uses"].is_null());
            let reason = candidate["reason"].as_str().unwrap();
            assert!(reason.contains(if name == "address_cycle" {
                "cycle"
            } else {
                "effects"
            }));
            continue;
        }
        assert_eq!(candidate["status"], "conditional_address_return");
        assert_eq!(candidate["instructions"].as_array().unwrap().len(), 3);
        assert_eq!(ptr["storage"], "zero_fill");
        let post = &candidate["on_return"];
        assert_eq!(post["registers"], serde_json::json!(["rax", "rbx"]));
        assert_eq!(post["reads"][0]["rva"], ptr["rva"]);
        assert_eq!(post["reads"][0]["contents"], "unknown");
        if name == "address_flags" {
            assert!(post["zero_test"].is_null());
            continue;
        }
        assert_eq!(post["zero_test"]["rva"], ptr["rva"]);
        let caller = &candidate["caller_uses"]["branches"][0];
        let route = &caller["nonzero_path"];
        assert_eq!(caller["if_zero"], route[1]["target"]);
        assert_eq!(route[1]["producer"]["zf_when"], "low8(rax) == 0");
        let check = &route[1]["producer"]["inner_call"];
        assert_eq!(check["rcx_from_entry"], "rax");
        assert_eq!(check["returns_inner_rax"], true);
        assert_eq!(check["conditional_restores"]["rbx"]["entry_rsp_offset"], -8);
        let import = &route[2]["import_use"];
        assert!(import["import"].as_str().unwrap().ends_with("!lstrlenA"));
        assert_eq!(import["via_register"], "rbx");
        assert_eq!(import["target_verified"], false);
        assert_eq!(import["intervening_calls"][0], route[0]["site"]);
    }
}

fn check_indirect_stack_read(a: &Analyzer<'_>, exe: &Path, mem: &ir::Snapshot) {
    let native = Command::new(exe)
        .current_dir(exe.parent().unwrap())
        .args(["check", "computed", "stack", "read"])
        .output()
        .unwrap();
    assert!(native.status.success());
    let trials = String::from_utf8(native.stdout).unwrap();
    assert_eq!(trials.lines().count(), 256);
    for name in [
        "chain_cancel",
        "chain_changed",
        "chain_fence",
        "chain_alias",
    ] {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, e)| e.iter().any(|n| n == name))
            .unwrap();
        let report = investigate(a, entry, "rax", None, None, 2000).unwrap();
        let c = &report.full["cross_block"];
        let read = c["stack_origins"]["reads"]
            .as_object()
            .unwrap()
            .values()
            .next()
            .unwrap();
        assert_eq!(read["entry_rsp_offset"], 24);
        let exact = name == "chain_cancel";
        assert_eq!(c["feedback"]["entry_formulas"], if exact { 3 } else { 2 });
        let site = c["iterations"]["composition"]["consumers"]["boundaries"][0]["site"]
            .as_u64()
            .unwrap();
        let bits = &c["known_bits"][format!("{site:#x}")];
        if exact {
            assert_eq!(read["source"]["location"], "rcx");
            assert_eq!(bits["known"], u64::MAX);
            assert_eq!(bits["value"], 0);
            assert_eq!(c["behavior"]["boundaries"][0]["value"]["constant"], 0);
        } else {
            assert!(read["source"].is_null());
            assert_ne!(bits["known"], u64::MAX);
            assert!(c["behavior"]["boundaries"][0]["value"]["constant"].is_null());
            if name != "chain_changed" {
                assert_eq!(
                    read["other_bytes"]["0"]["stops"][0]["reason"],
                    if name == "chain_alias" {
                        "possible_alias"
                    } else {
                        "barrier"
                    }
                );
                continue;
            }
            let bytes = &read["other_bytes"];
            assert_ne!(
                bytes["0"]["stores"][0]["ssa"],
                bytes["1"]["stores"][0]["ssa"]
            );
        }
        let f = ir::lift_at(a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        for (i, line) in trials.lines().enumerate() {
            let [x, y, plain, changed]: [u64; 4] = line
                .split_whitespace()
                .map(|n| n.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            assert_eq!((x >> 8) & 255, i as u64);
            let expected = if exact { plain } else { changed };
            assert_eq!(
                expected,
                if exact {
                    0
                } else {
                    256u64.wrapping_sub((i as u64) << 8)
                }
            );
            let state = BTreeMap::from([(Rsp, 0x2000), (Rcx, x), (Rdx, y)]);
            let (run, _) = f.run_checked(&opt, &state, mem, 200_000).unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(expected));
        }
    }
    println!("Computed stack reads matched 512 native returns across all 256 second-byte values");
}

fn check_nested(a: &Analyzer<'_>, exe: &Path, mem: &ir::Snapshot) {
    let output = Command::new(exe)
        .current_dir(exe.parent().unwrap())
        .args(["check", "nested", "loops"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let rows = String::from_utf8(output.stdout).unwrap();
    let rows: Vec<[u64; 7]> = rows
        .lines()
        .map(|row| {
            row.split_whitespace()
                .map(|s| s.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap()
        })
        .collect();
    assert_eq!(rows.len(), 256);
    check_early_pruning(a, mem, &rows);
    for (which, name) in [
        "nested_disjoint",
        "nested_shared",
        "nested_countdown",
        "nested_sparse",
    ]
    .into_iter()
    .enumerate()
    {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap();
        let f = ir::lift_at(a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let graph = f.visit_states().unwrap();
        assert!(graph.early_pruning.is_none());
        let projection = graph.refinements.as_ref().unwrap();
        assert_eq!(projection.limit, None);
        assert_eq!(projection.cases.len(), 1);
        let case = &projection.cases[0];
        assert_eq!(case.zero_low_image_bits, 0);
        assert!(!case.terminal_counts_limited);
        assert_eq!(case.bounds.len(), 2);
        let report = investigate(a, entry, "rax", None, None, 2000).unwrap();
        let loops = &report.full["control"]["loops"];
        let outer = loops[0]["header"].as_u64().unwrap() as u32;
        let inner = loops[1]["header"].as_u64().unwrap() as u32;
        assert_eq!(loops[1]["parent"], 0);
        let trips = if which == 2 { 3 } else { 2 };
        assert_eq!(case.bounds[&outer], [trips; 2]);
        assert_eq!(
            graph.outer_counters[&outer],
            (1..=u64::from(trips)).collect()
        );
        let exits = &case.nested_exits[&inner];
        assert_eq!(exits.len(), trips as usize);
        let compact = &report.compact["cross_block"]["visit_states"];
        assert_eq!(
            compact["nested_exits"],
            serde_json::to_value(&case.nested_exits).unwrap()
        );
        if which == 2 {
            for n in 0..3 {
                assert_eq!(exits[&n], [[2 - n, 2 - n]]);
            }
            let seeds = projection.counter_inputs[&inner]
                .values()
                .map(|c| (c.value, c.trips))
                .collect::<BTreeSet<_>>();
            assert_eq!(seeds, BTreeSet::from([(2, 2), (1, 1), (0, 0)]));
        } else {
            let composition = &report.full["cross_block"]["iterations"]["composition"];
            assert_eq!(composition["sums"].as_array().unwrap().len(), 0);
            let local = &composition["reentries"][0];
            assert_eq!(local["header"], inner);
            assert!(local["path"].as_array().unwrap().len() >= 2);
            assert!(
                local["expressions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|e| e["input"].as_str().is_some_and(|s| s.starts_with("block(")))
            );
            if which == 3 {
                assert!(graph.visits.iter().filter(|v| v.block == inner).count() > 32);
                assert_eq!(case.excluded_counts[&inner], [3]);
                for n in 0..2 {
                    assert_eq!(exits[&n], [[2, 2], [4, 4]]);
                }
            } else {
                assert_eq!(graph.return_rax.unwrap().known, !7u64);
                for n in 0..2 {
                    assert_eq!(exits[&n], [[1, 1 + which as u8]]);
                }
            }
        }
        let mut observed = BTreeSet::new();
        for (i, data) in rows.iter().enumerate() {
            let input = i as u64;
            let shared = 2 + ((input >> 1) & 1) + ((input >> 2) & 1);
            assert_eq!(data[..5], [input, 2, shared, 3, 2 * shared]);
            let native = data[which + 1];
            let args = BTreeMap::from([(Rcx, input), (Rsp, 0x2000)]);
            let (run, _) = f.run_checked(&opt, &args, mem, 1000).unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(native));
            assert_eq!(run.visits[&outer], u64::from(trips) + 1);
            // One extra header test per invocation, even on a zero-trip entry.
            assert_eq!(run.visits[&inner], native + u64::from(trips));
            observed.insert(native);
        }
        let projected = case
            .terminals
            .iter()
            .map(|t| {
                graph.visits[t.state]
                    .return_rax
                    .unwrap()
                    .concrete(Type::I64)
                    .unwrap()
            })
            .collect::<BTreeSet<_>>();
        assert_eq!(observed, projected);
        if matches!(which, 1 | 3) {
            assert_eq!(case.return_rax_candidates, observed);
            let mut histories = BTreeSet::new();
            for term in &case.terminals {
                assert_eq!(term.exit_counts[&outer], [[2, 2]]);
                let rows = &term.nested_exits[&inner];
                let [a, b] = [0, 1].map(|i| {
                    let n = rows[&i][0][0];
                    assert_eq!(rows[&i], [[n, n]]);
                    n
                });
                assert_eq!(
                    graph.visits[term.state].return_rax.unwrap().value,
                    u64::from(a + b)
                );
                histories.insert((a, b));
            }
            let k = if which == 1 { 1 } else { 2 };
            assert_eq!(
                histories,
                BTreeSet::from([(k, k), (k, 2 * k), (2 * k, k), (2 * k, 2 * k)])
            );
            if which == 1 {
                assert_eq!(compact["return_paths"].as_array().unwrap().len(), 4);
            }
            assert_eq!(
                compact["return_rax_candidates"],
                serde_json::to_value(&observed).unwrap()
            );
        } else {
            assert_eq!(
                case.return_rax.unwrap().concrete(Type::I64),
                observed.first().copied()
            );
            assert!(case.return_rax_candidates.is_empty());
            assert_eq!(case.terminals[0].nested_exits, case.nested_exits);
        }
        println!("{name} matched 256 native inputs, returns {observed:?}, nested exits {exits:?}");
    }
}

fn check_early_pruning(a: &Analyzer<'_>, mem: &ir::Snapshot, rows: &[[u64; 7]]) {
    let rva = |name: &str| {
        *a.map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap()
            .0
    };
    for (name, index, allowed) in [
        ("nested_gaps", 5, vec![[2u8, 2], [5, 5]]),
        ("nested_fixed", 6, vec![[6, 6]]),
    ] {
        let entry = rva(name);
        let f = ir::lift_at(a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let graph = f.visit_states().unwrap();
        let early = graph.early_pruning.as_ref().unwrap();
        assert_eq!(early.initial_limit, "states_per_block");
        assert_eq!(graph.limit, None);
        assert!(graph.visits.len() < early.initial_states);
        assert!(graph.work > early.initial_work && graph.work <= 600_000);
        let (&header, ranges) = early.allowed_counts.first_key_value().unwrap();
        assert_eq!(ranges, &allowed);
        assert!(!early.cuts.is_empty());
        for cut in &early.cuts {
            let visit = &graph.visits[cut.state];
            assert_eq!(visit.block, header);
            assert!(!visit.next.iter().any(|t| t.edge == cut.edge));
        }
        let projection = graph.refinements.as_ref().unwrap();
        assert_eq!(projection.limit, None);
        let case = &projection.cases[0];
        assert!(case.excluded_states.is_empty() && case.cuts.is_empty());
        let mut observed = BTreeSet::new();
        for row in rows {
            let x = row[0];
            let trips: [u8; 4] = std::array::from_fn(|i| {
                if index == 6 {
                    6
                } else if x & (2 << i) == 0 {
                    2
                } else {
                    5
                }
            });
            let native = row[index];
            assert_eq!(native, trips.iter().copied().map(u64::from).sum::<u64>());
            let args = BTreeMap::from([(Rcx, x), (Rsp, 0x2000)]);
            let (run, _) = f.run_checked(&opt, &args, mem, 5000).unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(native));
            assert_eq!(run.visits[&header], native + 4);
            assert!(case.terminals.iter().any(|t| {
                graph.visits[t.state]
                    .return_rax
                    .unwrap()
                    .concrete(Type::I64)
                    == Some(native)
                    && trips.iter().enumerate().all(|(i, n)| {
                        t.nested_exits[&header][&(i as u8)]
                            .iter()
                            .any(|[lo, hi]| (lo..=hi).contains(&n))
                    })
            }));
            observed.insert(native);
        }
        let predicted: BTreeSet<_> = case
            .terminals
            .iter()
            .map(|t| {
                graph.visits[t.state]
                    .return_rax
                    .unwrap()
                    .concrete(Type::I64)
                    .unwrap()
            })
            .collect();
        assert_eq!(predicted, observed);
        let result = investigate(a, entry, "rax", None, None, 2000).unwrap();
        let compact = &result.compact["cross_block"]["visit_states"];
        assert_eq!(compact["early_pruning"]["excluded_edges"], early.cuts.len());
        if index == 5 {
            assert_eq!(
                compact["return_rax_candidates"],
                serde_json::json!([8, 11, 14, 17, 20])
            );
        } else {
            assert_eq!(graph.return_rax.unwrap().concrete(Type::I64), Some(24));
        }
        println!(
            "{name} matched 256 native inputs, {} initial states, {} after pruning, returns {observed:?}",
            early.initial_states,
            graph.visits.len()
        );
    }
    // Even after pruning, this larger loop cannot fit. Never publish a
    // partial return or project counter seeds from an incomplete prefix.
    let f = ir::lift_at(a, rva("nested_limit")).unwrap();
    let g = f.visit_states().unwrap();
    assert!(g.early_pruning.is_some() && g.limit.is_some());
    assert!(g.return_rax.is_none() && g.refinements.is_none());
}

#[test]
fn iteration_proofs_match_both_native_sums_and_reject_near_misses() {
    let tmp = tempfile::tempdir().unwrap();
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    let exe = tmp.path().join("iteration.exe");
    assert!(
        Command::new("g++")
            .current_dir(tmp.path())
            .args(["-static", "-std=c++17", "-O2"])
            .arg(src.join("iteration.cpp"))
            .arg(src.join("iteration.S"))
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap()
            .success()
    );
    let bytes = fs::read(&exe).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let (&program, _) = a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "visit_program"))
        .unwrap();
    let reference = Command::new(&exe)
        .current_dir(tmp.path())
        .arg("visits")
        .output()
        .unwrap();
    assert!(reference.status.success());
    let expected: u64 = String::from_utf8(reference.stdout)
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    assert_eq!(expected, 0x1218);
    let f = ir::lift_at(&a, program).unwrap();
    let states = f.visit_states().unwrap();
    assert_eq!(states.limit, None);
    assert_eq!(states.stops, 0);
    assert_eq!(
        states.return_rax.unwrap().concrete(Type::I64),
        Some(expected)
    );
    assert_eq!(states.split_branches.len(), 2);
    let result = investigate(&a, program, "rax", None, None, 2000).unwrap();
    let g = &result.full["cross_block"]["visit_states"];
    assert_eq!(g["return_rax"]["value"], expected);
    assert_eq!(
        result.compact["cross_block"]["visit_states"]["return_rax"]["value"],
        expected
    );
    println!(
        "Reference interpreter matched {expected} across {} abstract states with {} refined decisions",
        states.visits.len(),
        states.refined_decisions
    );
    let output = Command::new(&exe).current_dir(tmp.path()).output().unwrap();
    assert!(output.status.success());
    let trials = String::from_utf8(output.stdout).unwrap();
    assert_eq!(trials.lines().count(), 260);
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x2000, 40).unwrap();
    check_indirect_stack_read(&a, &exe, &mem);
    check_conditional_callee(&a);
    // Inspect these transfers statically. The fixture never calls them.
    for name in [
        "stack_pass",
        "stack_pass_partial",
        "stack_pass_source",
        "stack_pass_stop",
    ] {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap();
        let report = investigate(&a, entry, "rax", None, None, 2000).unwrap();
        let call = &report.full["cross_block"]["behavior"]["boundaries"][0];
        let pre = &call["before"];
        let out = &pre["outgoing_stack"];
        assert_eq!(call["target_verified"], false);
        assert_eq!(
            call["after_normal_return"]["copies_of_call_rax"],
            serde_json::json!(["rax"])
        );
        assert_eq!(
            pre["writes_confined_below_entry_rsp"],
            name != "stack_pass_source"
        );
        match name {
            "stack_pass" => {
                assert_eq!(out["same_position_stack_slots"], serde_json::json!([5, 6]));
                assert_eq!(
                    out["ranges"][0],
                    serde_json::json!({"source":40,"destination":-24,"bytes":16})
                );
            }
            "stack_pass_partial" => {
                assert_eq!(out["same_position_stack_slots"], serde_json::json!([6]))
            }
            _ => assert!(out.is_null()),
        }
    }
    check_nested(&a, &exe, &mem);
    let probe = Command::new(&exe)
        .current_dir(tmp.path())
        .args(["check", "trips"])
        .output()
        .unwrap();
    assert!(probe.status.success());
    let observed = String::from_utf8(probe.stdout).unwrap();
    assert_eq!(observed.lines().count(), 256);
    for (which, name) in ["disjoint_bits", "shared_bit"].into_iter().enumerate() {
        let (&rva, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap();
        let f = ir::lift_at(&a, rva).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let graph = f.visit_states().unwrap();
        assert_eq!(graph.return_rax.unwrap().known, !1u64);
        let projection = graph.refinements.as_ref().unwrap();
        assert_eq!(projection.limit, None);
        assert_eq!(projection.cases.len(), 1);
        let case = &projection.cases[0];
        assert_eq!(case.zero_low_image_bits, 0);
        let (&header, &bounds) = case.bounds.first_key_value().unwrap();
        let mut seen = std::collections::BTreeSet::new();
        for (index, row) in observed.lines().enumerate() {
            let data: Vec<u64> = row.split_whitespace().map(|n| n.parse().unwrap()).collect();
            assert_eq!(data[0], index as u64);
            let native = data[which + 1];
            assert_eq!(native, if which == 0 { 0 } else { data[0] & 1 });
            let input = BTreeMap::from([(Rcx, data[0]), (Rsp, 0x2000)]);
            let (run, _) = f.run_checked(&opt, &input, &mem, 1000).unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(native));
            let trips = u8::try_from(run.visits[&header] - 1).unwrap();
            seen.insert(trips);
            assert!(case.terminals.iter().any(|t| {
                graph.visits[t.state]
                    .return_rax
                    .unwrap()
                    .concrete(Type::I64)
                    == Some(native)
            }));
        }
        let allowed = (bounds[0]..=bounds[1])
            .filter(|n| {
                !case
                    .excluded_counts
                    .get(&header)
                    .is_some_and(|holes| holes.contains(n))
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(allowed, seen);
        if which == 0 {
            assert_eq!(bounds, [0, 1]);
            assert_eq!(case.return_rax.unwrap().concrete(Type::I64), Some(0));
        } else {
            assert_eq!(bounds, [0, 9]);
            assert_eq!(case.excluded_counts[&header], [2, 3, 4, 5, 6, 7, 8]);
            assert_eq!(case.return_rax.unwrap().known, !1u64);
            assert_eq!(case.terminals.len(), 3);
        }
        println!("{name} matched all 256 native inputs with loop counts {allowed:?}");
    }
    for name in [
        "carry_sum",
        "stack_sum",
        "scaled_sum",
        "scaled_error",
        "bad_entry",
        "bad_back",
        "bad_sum",
        "stuck",
        "partial",
        "low_sum",
        "other_return",
    ] {
        let (&rva, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, v)| v.iter().any(|n| n == name))
            .unwrap();
        let report = investigate(&a, rva, "rax", None, None, 2000).unwrap();
        let analysis = &report.full["cross_block"]["iterations"];
        let visits = analysis["visits"].as_array().unwrap();
        if !matches!(name, "low_sum" | "scaled_error") {
            assert_eq!(analysis["limited"], false, "{name} {analysis}");
        }
        if matches!(name, "bad_entry" | "bad_back") {
            assert!(visits.is_empty(), "{name} {analysis}");
            assert_eq!(analysis["skipped"], 1);
            continue;
        }
        assert_eq!(visits.len(), 1, "{name} {analysis}");
        let visit = &visits[0];
        let stats = &visit["simplification"];
        assert!(stats["slice_ops"].as_u64().unwrap() >= stats["reduced_ops"].as_u64().unwrap());
        assert_eq!(visit["omitted_expressions"], 0);
        if name == "scaled_sum" {
            assert!(stats["algebraic"].as_u64().unwrap() > 0, "{stats}");
            assert!(stats["slice_ops"].as_u64().unwrap() > stats["reduced_ops"].as_u64().unwrap());
            assert!(
                !visit["expressions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["op"]["kind"] == "mul")
            );
        }
        let header = visit["header"].as_u64().unwrap() as u32;
        assert_eq!(visit["register"], "rdx");
        assert_eq!(visit["mirror"].is_null(), name == "carry_sum");
        let words: Vec<_> = visit["words"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|w| w["is_mirror"] == false)
            .collect();
        if name == "partial" {
            assert!(words.is_empty(), "{analysis}");
            continue;
        }
        assert_eq!(words.len(), 1, "{name} {analysis}");
        let carry = matches!(
            name,
            "carry_sum" | "stack_sum" | "scaled_sum" | "other_return"
        );
        assert_eq!(words[0]["carry_add"], carry, "{name} {visit}");
        assert!(
            visit["words"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|w| w["is_mirror"] == true)
                .all(|w| w["carry_add"] == false)
        );
        let headers = report.compact["iterations"]["carry_add_headers"]
            .as_array()
            .unwrap();
        assert_eq!(headers.len(), usize::from(carry));
        if carry {
            assert_eq!(headers[0], format!("{header:#x}"));
        }
        if name == "stuck" {
            assert!(visit["shift_bound"].is_null());
            assert_eq!(words[0]["sum_check"], "inconclusive");
            assert!(words[0]["exit_value"].is_null());
            continue;
        }
        assert_eq!(visit["shift_bound"], 64, "{name} {analysis}");
        if name == "scaled_error" {
            assert_ne!(words[0]["sum_check"], "proved");
            assert!(words[0]["exit_value"].is_null());
            continue;
        }
        if name == "bad_sum" {
            assert_eq!(words[0]["sum_check"], "inconclusive");
            assert!(words[0]["exit_value"].is_null());
            continue;
        }
        if name == "low_sum" {
            assert_eq!(words[0]["sum_low_bits"], 4, "{analysis}");
            assert_ne!(words[0]["sum_check"], "proved");
            assert!(words[0]["exit_value"].is_null());
            println!("four low bits proved, full check {}", words[0]["sum_check"]);
            continue;
        }
        assert_eq!(words[0]["sum_check"], "proved", "{name} {analysis}");
        assert_eq!(words[0]["sum_low_bits"], 64);
        assert_eq!(
            words[0]["exit_value"], "u64(entry.rcx + entry.rdx)",
            "{analysis}"
        );
        assert_eq!(words[0]["entry_rsp_offset"], 8, "{analysis}");
        assert_eq!(words[0]["initial_store_rva"], rva);
        let sum = &analysis["composition"]["sums"][0];
        let returned = &analysis["composition"]["consumers"]["boundaries"][0];
        assert_eq!(returned["kind"], "return_rax");
        if name == "other_return" {
            assert!(words[0]["returned_by_rax_at"].is_null());
            assert!(returned["exact_sum"].is_null());
            assert_eq!(returned["value"]["expression"], "0x0");
            continue;
        }
        assert_eq!(returned["exact_sum"], sum["header"]);
        assert_eq!(sum["back_edges"]["min"], 0);
        assert_eq!(sum["back_edges"]["max"], 64);
        assert!(words[0]["returned_by_rax_at"].is_number(), "{analysis}");
        assert_eq!(
            report.compact["iterations"]["examples"][0]["exit_value"], words[0]["exit_value"],
            "{}",
            report.compact
        );
        let f = ir::lift_at(&a, rva).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let mut max_steps = 0;
        for line in trials.lines() {
            let [x, y, plain, stack, scaled, _]: [u64; 6] = line
                .split_whitespace()
                .map(|w| w.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            let native = match name {
                "carry_sum" => plain,
                "stack_sum" => stack,
                "scaled_sum" => scaled,
                _ => unreachable!(),
            };
            assert_eq!(native, x.wrapping_add(y));
            let state = BTreeMap::from([(Rsp, 0x2000), (Rcx, x), (Rdx, y)]);
            let (run, _) = f.run_checked(&opt, &state, &mem, 200_000).unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(native));
            let steps = run.visits[&header] - 1;
            assert!(steps <= 64);
            assert_eq!(steps == 0, y == 0);
            max_steps = max_steps.max(steps);
        }
        assert_eq!(max_steps, 64);
        println!("{name} matched 260 native results with up to {max_steps} iterations");
    }
    for name in ["chain_sum", "chain_clobber", "chain_partial"] {
        let (&rva, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap();
        let report = investigate(&a, rva, "rax", None, None, 2000).unwrap();
        let composition = &report.full["cross_block"]["iterations"]["composition"];
        let sums = composition["sums"].as_array().unwrap();
        assert_eq!(sums.len(), 3, "{name} {composition}");
        assert_eq!(
            sums[1]["result"]["entry_rsp_offset"], 24,
            "{name} {}",
            sums[1]
        );
        let read = &sums[2]["reads"][0];
        assert_eq!(read["address_sum"], sums[1]["header"], "{name} {}", sums[2]);
        assert_eq!(read["entry_rsp_offset"], 24);
        assert_eq!(read["bytes"], 8);
        assert_eq!(sums[2]["register"]["read_inputs"][0], read["ssa"]);
        let word = &sums[2]["memory"];
        let consumers = &composition["consumers"];
        assert_eq!(consumers["boundaries"][0]["exact_sum"], sums[2]["header"]);
        let middle = &consumers["words"][sums[1]["header"].to_string()];
        assert_eq!(
            middle["load_addresses"][read["ssa"].to_string()],
            read["site"]
        );
        assert_eq!(sums[1]["back_edges"]["min"], 1);
        assert_eq!(sums[1]["back_edges"]["max"], 59);
        if name != "chain_sum" {
            assert!(word["exact_sum"].is_null(), "{name} {word}");
            assert!(word["sum_inputs"].as_array().unwrap().is_empty());
            assert!(sums[2]["linked"].is_null(), "{name} {}", sums[2]);
            continue;
        }
        assert_eq!(word["exact_sum"], sums[0]["header"]);
        let projection = &composition["lineage"]["words"][sums[2]["header"].to_string()];
        // The recovered read is x. Hence 2*x + y discards the top bit
        // of x, even though each separate use depends on all 64 bits.
        assert_eq!(
            projection["value_inputs"]["entry.rcx"],
            "0x7fffffffffffffff"
        );
        assert_eq!(
            projection["value_inputs"]["entry.rdx"],
            "0xffffffffffffffff"
        );
        let arms = projection["partition"].as_array().unwrap();
        assert_eq!(arms.len(), 3);
        assert_eq!(arms[0]["ran"], sums[2]["header"]);
        assert_eq!(arms[1]["ran"], sums[0]["header"]);
        assert!(arms[2]["ran"].is_null());
        assert!(arms.iter().all(|arm| arm["excluded"] == false));
        assert_eq!(
            report.full["cross_block"]["behavior"]["boundaries"][0]["value"]["value_inputs"],
            projection["value_inputs"]
        );
        let first = &consumers["words"][sums[0]["header"].to_string()];
        assert!(
            first["uses"]
                .as_array()
                .unwrap()
                .iter()
                .any(|u| u["header"] == sums[2]["header"]
                    && u["operand"] == "memory"
                    && u["relation"] == "equal")
        );
        let linked = &sums[2]["linked"];
        assert_eq!(linked["via"], serde_json::json!([sums[0]["header"]]));
        let case = &sums[2]["influence"][0];
        assert_eq!(case["linked"], true);
        assert_eq!(case["zero_low_image_bits"], 0);
        assert!(case.get("limit").is_none());
        let proof = &case["proof"];
        assert_eq!(proof["skip"]["kind"], "masked_equality");
        assert_eq!(proof["skip"]["ssa"], read["ssa"]);
        assert_eq!(proof["skip"]["value"], "0x0");
        let usage = &proof["reads"][0];
        assert_eq!(usage["site"], read["site"]);
        assert_eq!(usage["memory"], "0x0");
        for name in ["register", "skip", "result", "trip_count"] {
            assert_eq!(usage[name], "0xffffffffffffffff", "{name} {proof}");
        }
        assert!(consumers["boundaries"][0].get("last_writer").is_none());
        let expression = linked["result"]["expression"].as_str().unwrap();
        for input in ["entry.rcx", "entry.rdx", "read@"] {
            assert!(expression.contains(input), "{expression}");
        }
        assert!(!expression.contains("sum("));
        let f = ir::lift_at(&a, rva).unwrap();
        let (opt, _) = f.optimize().unwrap();
        for line in trials.lines() {
            let [x, y, _, _, _, native]: [u64; 6] = line
                .split_whitespace()
                .map(|w| w.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            assert_eq!(native, x.wrapping_add(y).wrapping_add(x));
            let state = BTreeMap::from([(Rsp, 0x2000), (Rcx, x), (Rdx, y)]);
            let (run, _) = f.run_checked(&opt, &state, &mem, 200_000).unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(native));
            let entered = |h: &serde_json::Value| run.visits[&(h.as_u64().unwrap() as u32)] > 1;
            let choices = arms
                .iter()
                .enumerate()
                .filter(|(_, arm)| {
                    (arm["ran"].is_null() || entered(&arm["ran"]))
                        && arm["skipped"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .all(|h| !entered(h))
                })
                .map(|(i, _)| i)
                .collect::<Vec<_>>();
            assert_eq!(
                choices,
                [if x != 0 {
                    0
                } else if y != 0 {
                    1
                } else {
                    2
                }]
            );
            for sum in sums {
                let n = run.visits[&(sum["header"].as_u64().unwrap() as u32)] - 1;
                let b = &sum["back_edges"];
                assert!(b["min"].as_u64().unwrap() <= n && n <= b["max"].as_u64().unwrap());
            }
        }
        println!("{name} matched 260 native results across three composed loops");
    }
    for name in [
        "word_operand",
        "word_overwrite",
        "word_copy",
        "word_register",
        "word_forced",
        "word_forced_copy",
    ] {
        let (&rva, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == name))
            .unwrap();
        // The jump ends this path. Select the entry store for the
        // investigation instead of requiring a return instruction.
        let report = investigate(&a, rva, &format!("write:{rva:x}"), None, None, 2000).unwrap();
        let c = &report.full["cross_block"]["iterations"]["composition"];
        let header = &c["sums"][0]["header"];
        let boundary = &c["consumers"]["boundaries"][0];
        let views = c["consumers"]["words"][header.to_string()]["narrow_loads"]
            .as_object()
            .unwrap();
        assert_eq!(views.len(), 1);
        let part = views.values().next().unwrap();
        assert_eq!(part["byte_offset"], 2);
        assert_eq!(part["bytes"], 2);
        let expected = if name == "word_register" {
            "indirect_register_operand"
        } else {
            "indirect_memory_operand"
        };
        assert_eq!(boundary["kind"], expected, "{name} {c}");
        let outcome = &report.full["cross_block"]["behavior"]["boundaries"][0];
        assert_eq!(outcome["target_verified"], false);
        assert_eq!(outcome["operand"].is_object(), name != "word_overwrite");
        let exact_slot = matches!(name, "word_operand" | "word_forced");
        assert_eq!(boundary["exact_slot"].is_number(), exact_slot);
        assert_eq!(
            outcome["operand"]["last_writer"].is_object(),
            exact_slot,
            "{name} {outcome}"
        );
        if name == "word_forced" {
            assert_eq!(
                outcome["operand"]["last_writer"]["cases"][1]["excluded"],
                true
            );
        }
        if name == "word_forced" {
            let last = &boundary["last_writer"];
            let visits = &report.full["cross_block"]["iterations"]["visits"];
            let word = &visits[0]["words"][0];
            assert_eq!(last["zero_low_image_bits"], 0);
            assert_eq!(last["site"], word["store_rva"]);
            assert_eq!(last["store"], word["store"]);
        } else {
            assert!(boundary.get("last_writer").is_none(), "{name} {boundary}");
        }
        if name == "word_overwrite" {
            assert!(boundary["exact_sum"].is_null());
            assert_eq!(boundary["projected_bytes"][2]["kind"], "store");
        } else {
            assert_eq!(boundary["exact_sum"], *header, "{name} {c}");
        }
    }
}
