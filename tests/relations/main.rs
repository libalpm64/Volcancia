//! Run only the source-built, self-contained reference functions below.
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

mod evolution;

fn native<const N: usize>(fixture: &str) -> (Vec<u8>, Vec<[u64; N]>) {
    let tmp = tempfile::tempdir().unwrap();
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    let exe = tmp.path().join(format!("{fixture}.exe"));
    assert!(
        Command::new("g++")
            .current_dir(tmp.path())
            .args(["-static", "-std=c++17", "-O2"])
            .arg(src.join(format!("{fixture}.cpp")))
            .arg(src.join(format!("{fixture}.S")))
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap()
            .success()
    );
    let bytes = fs::read(&exe).unwrap();
    let output = Command::new(&exe).current_dir(tmp.path()).output().unwrap();
    assert!(output.status.success());
    let rows = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|line| {
            line.split_whitespace()
                .map(|word| word.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap()
        })
        .collect();
    (bytes, rows)
}

#[test]
fn saturation_proves_products_and_keeps_distinct_lanes_and_carries() {
    let (image, rows) = native::<11>("saturation");
    assert_eq!(rows.len(), 1024);
    let a = Analyzer::new(&image).unwrap();
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x2008, 40).unwrap();
    let names = [
        "product_join",
        "product_changed",
        "mask_merge",
        "mask_gap",
        "swap_product",
        "square",
        "low_product",
        "carry_overlap",
    ];
    for (i, name) in names.into_iter().enumerate() {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, exports)| exports.iter().any(|e| e == name))
            .unwrap();
        let f = ir::lift_at(&a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let states = f.visit_states().unwrap();
        let bits = states.return_rax.unwrap();
        let doc = investigate(&a, entry, "rax", None, None, 2000).unwrap();
        let fb = &doc.full["cross_block"]["feedback"];
        assert_eq!(fb["converged"], true, "{name}");
        assert!(fb["saturation"]["limit"].is_null(), "{name}");
        let passes = fb["saturation"]["passes"].as_array().unwrap();
        assert!(!passes.is_empty() && passes.iter().all(|p| p["saturated"] == true));
        let returns = rows.iter().map(|r| r[i + 3]).collect::<BTreeSet<_>>();
        match name {
            "product_join" => {
                assert_eq!(bits.concrete(Type::I64), Some(71));
                assert_eq!(fb["new_unreachable_edges"].as_array().unwrap().len(), 1);
                assert!(passes[0]["merges"]["word_polynomial"].as_u64().unwrap() > 0);
                assert!(passes[0]["merged_numbers"].as_u64().unwrap() > 0);
            }
            "product_changed" => {
                assert_eq!(returns, BTreeSet::from([19, 71]));
                assert!(fb["new_unreachable_edges"].as_array().unwrap().is_empty());
            }
            "mask_merge" | "swap_product" => {
                assert_eq!(bits.concrete(Type::I64), Some(0));
                assert!(fb["sources"]["saturation"].as_u64().unwrap() > 0);
            }
            "mask_gap" => {
                assert_eq!(returns, BTreeSet::from([0, 1]));
                assert_eq!(bits.known, !1);
                let expr = doc.full["cross_block"]["reduced_expressions"]
                    .as_object()
                    .unwrap();
                let (site, view) = expr.iter().next().unwrap();
                assert_eq!(view["form"], "u64(((entry.rcx * entry.rdx) & 0x1))");
                assert_eq!(view["unexpanded"].as_array().unwrap().len(), 0);
                assert_eq!(doc.compact["reduced_forms"][site], view["form"]);
            }
            _ => assert!(
                returns.len() > 1 && bits.concrete(Type::I64).is_none(),
                "{name}"
            ),
        }
        for row in &rows {
            let args = BTreeMap::from([(Rcx, row[0]), (Rdx, row[1]), (R8, row[2]), (Rsp, 0x2008)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 5000).unwrap();
            let result = row[i + 3];
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(result),
                "{name} {args:?}"
            );
            assert_eq!(result & bits.known, bits.value, "{name} {args:?}");
        }
    }
    eprintln!(
        "{} native saturation comparisons across {} functions",
        rows.len() * names.len(),
        names.len()
    );
}

#[test]
fn automatic_feedback_reaches_later_guards_and_respects_divergent_inputs() {
    let (image, rows) = native::<10>("feedback");
    let a = Analyzer::new(&image).unwrap();
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x2008, 40).unwrap();
    let names = [
        "cascade",
        "near_miss",
        "byte_changed",
        "through_register",
        "reassociated",
        "other_input",
        "narrow_result",
    ];
    assert_eq!(rows.len(), 512);
    for (i, name) in names.into_iter().enumerate() {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, exports)| exports.iter().any(|n| n == name))
            .unwrap();
        let f = ir::lift_at(&a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let states = f.visit_states().unwrap();
        assert_eq!(states.limit, None, "{name}");
        let bits = states.return_rax.unwrap();
        let doc = investigate(&a, entry, "rax", None, None, 2000).unwrap();
        let cross = &doc.full["cross_block"];
        let report = &cross["feedback"];
        assert_eq!(report["converged"], true);
        let exclusions = report["new_unreachable_edges"].as_array().unwrap();
        let results = rows.iter().map(|r| r[i + 3]).collect::<BTreeSet<_>>();
        match name {
            "cascade" | "through_register" => {
                assert_eq!(bits.concrete(Type::I64), Some(49));
                assert_eq!(exclusions.len(), 3, "{name}");
                assert!(report["control_rounds"].as_u64().unwrap() >= 2);
                assert!(report["sources"]["memory"].as_u64().unwrap() > 0);
                assert!(report["sources"]["same_expression"].as_u64().unwrap() > 0);
                assert_eq!(cross["excluded_sites"].as_array().unwrap().len(), 1);
                assert_eq!(cross["known_bits"].as_object().unwrap().len(), 1);
                assert_eq!(doc.compact["cross_block"]["feedback"]["excluded_edges"], 3);
                for case in doc.full["cases"].as_array().unwrap() {
                    if case["status"] != "contradicted" {
                        assert_eq!(case["known_bits"]["value"], 49);
                        assert_eq!(case["known_bits"]["known"], u64::MAX);
                    }
                }
                assert!(
                    states
                        .visits
                        .iter()
                        .flat_map(|v| &v.next)
                        .all(|e| !exclusions.iter().any(|x| x == e.edge))
                );
            }
            "reassociated" => {
                assert_eq!(bits.concrete(Type::I64), Some(0));
                assert_eq!(doc.full["cases"][0]["known_bits"]["known"], u64::MAX);
            }
            _ => {
                assert!(exclusions.is_empty(), "{name}");
                assert!(bits.concrete(Type::I64).is_none());
                assert!(results.len() >= 2);
                if matches!(name, "near_miss" | "byte_changed") {
                    assert_eq!(results, BTreeSet::from([49, 82]));
                }
            }
        }
        for row in &rows {
            let args = BTreeMap::from([(Rcx, row[0]), (Rdx, row[1]), (R8, row[2]), (Rsp, 0x2008)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 5000).unwrap();
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(row[i + 3]),
                "{name} {args:?}"
            );
            assert_eq!(bits.value, bits.known & row[i + 3], "{name} {args:?}");
        }
    }
    eprintln!(
        "{} native feedback comparisons across {} functions",
        rows.len() * names.len(),
        names.len()
    );
}

#[test]
fn recovered_formulas_survive_only_agreeing_bytes_and_iterations() {
    let (image, rows) = native::<15>("propagation");
    let a = Analyzer::new(&image).unwrap();
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x2008, 40).unwrap();
    let names = [
        "split_word",
        "split_changed",
        "two_writers",
        "arm_differs",
        "stable_word",
        "changing_word",
        "stable_register",
        "moving_register",
        "masked_choice",
        "byte_order",
        "fenced_word",
        "wide_sum",
    ];
    assert_eq!(rows.len(), 512);
    for (i, name) in names.into_iter().enumerate() {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, exports)| exports.iter().any(|n| n == name))
            .unwrap();
        let f = ir::lift_at(&a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let graph = f.visit_states().unwrap();
        assert_eq!(graph.limit, None, "{name}");
        let bits = graph.return_rax.unwrap();
        let doc = investigate(&a, entry, "rax", None, None, 2000).unwrap();
        let r = &doc.full["cross_block"]["relations"];
        let scan = &r["arithmetic"];
        let p = &scan["propagation"];
        assert_eq!(p["limited"], false, "{name}");
        assert_eq!(scan["limited"], false, "{name}");
        let runs = p["values"]
            .as_object()
            .unwrap()
            .values()
            .flat_map(|t| t.as_array().unwrap())
            .collect::<Vec<_>>();
        let slots = p["loop_slots"].as_array().unwrap();
        let varied = rows.iter().map(|row| row[i + 3]).collect::<BTreeSet<_>>();
        match name {
            "split_word" | "two_writers" | "stable_word" | "stable_register" | "masked_choice"
            | "wide_sum" => {
                assert_eq!(bits.concrete(Type::I64), Some(0), "{name}");
                assert!(
                    r["proofs"]
                        .as_object()
                        .unwrap()
                        .values()
                        .any(|p| p["arithmetic"]["transfers"].is_array()
                            && p["result"]["known"] == u64::MAX),
                    "{name}"
                );
                if name == "stable_word" {
                    let slot = &slots[0];
                    assert_eq!(slot["form"], "u64(entry.rcx ^ entry.rdx)");
                    assert!(p["loop_inputs"].as_array().unwrap().is_empty());
                    assert_eq!(p["complete_loads"], 1);
                    assert_eq!(slot["entry_rsp_offset"], 8);
                    assert_eq!(slot["bytes"], 8);
                    assert_eq!(slot["versions"].as_array().unwrap().len(), 8);
                    assert_eq!(slot["back_edges"].as_array().unwrap().len(), 1);
                }
                if name == "two_writers" || name == "masked_choice" {
                    assert!(runs.iter().any(|t|t["bytes"]==8 && t["sources"].as_array().unwrap().len()==2));
                }
                if name == "split_word" {
                    assert!(scan["strengthened"].as_u64().unwrap() > 0);
                    assert!(
                        runs.iter()
                            .any(|t| t["bytes"] == 8 && t["stores"].as_array().unwrap().len() == 2)
                    );
                }
            }
            "fenced_word" => {
                assert!(
                    runs.iter()
                        .all(|t| t["loads"].as_array().unwrap().is_empty())
                );
                assert_eq!(bits.known, 0);
            }
            _ => {
                assert!(
                    varied.len() > 1 && bits.concrete(Type::I64).is_none(),
                    "{name}"
                );
                if name == "split_changed" {
                    // Five consecutive bytes agree, including one from
                    // the second writer. The next byte comes from R8.
                    assert_eq!(bits.known, 0xff_ffff_ffff);
                    assert!(scan["strengthened"].as_u64().unwrap() > 0);
                }
                if name == "changing_word" {
                    assert_eq!(bits.known, 0xff_ffff);
                    let first = &p["loop_inputs"][0];
                    assert_eq!(first["entry_rsp_offset"], 11);
                    assert_eq!(first["form"], "extract(u64(entry.rcx ^ entry.rdx),24,8)");
                    let incoming = first["edge"].as_u64().unwrap() as usize;
                    assert_eq!(doc.full["control"]["edges"][incoming]["back_edge"], false);
                    assert_eq!(p["complete_loads"], 0);
                    assert_eq!(
                        slots
                            .iter()
                            .map(|s| (
                                s["entry_rsp_offset"].as_i64().unwrap(),
                                s["bytes"].as_u64().unwrap()
                            ))
                            .collect::<Vec<_>>(),
                        vec![(8, 3), (12, 4)]
                    );
                }
            }
        }
        for row in &rows {
            let args = BTreeMap::from([(Rcx, row[0]), (Rdx, row[1]), (R8, row[2]), (Rsp, 0x2008)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 5000).unwrap();
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(row[i + 3]),
                "{name} {args:?}"
            );
            assert_eq!(bits.value, bits.known & row[i + 3], "{name} {args:?}");
        }
    }
    eprintln!(
        "{} native propagation comparisons across {} functions",
        rows.len() * names.len(),
        names.len()
    );
}

#[test]
fn weighted_expressions_match_native_at_the_proved_width() {
    let (bytes, rows) = native::<26>("arithmetic");
    let a = Analyzer::new(&bytes).unwrap();
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x2008, 40).unwrap();
    assert_eq!(rows.len(), 512);
    let names = [
        "weighted",
        "disagree",
        "stride",
        "drift",
        "mixed",
        "negated",
        "wrapped",
        "widened",
        "borrow",
        "carry_mask",
        "masked",
        "through_bytes",
        "known_scale",
        "folded_xor",
        "inclusion",
        "compose_chain",
        "compose_branch",
        "compose_carry",
        "compose_lane",
        "compose_overwrite",
        "compose_loop",
        "compose_ones",
        "compose_carry_lane",
    ];
    for (i, name) in names.into_iter().enumerate() {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, exports)| exports.iter().any(|n| n == name))
            .unwrap();
        let f = ir::lift_at(&a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let graph = f.visit_states().unwrap();
        assert_eq!(graph.limit, None, "{name}");
        let bits = graph.return_rax.unwrap();
        let report = investigate(&a, entry, "rax", None, None, 2000).unwrap();
        let r = &report.full["cross_block"]["relations"];
        let proofs: Vec<_> = r["proofs"]
            .as_object()
            .into_iter()
            .flat_map(|o| o.values())
            .filter(|p| p["arithmetic"].is_object())
            .collect();
        let values = rows.iter().map(|row| row[i + 3]).collect::<BTreeSet<_>>();
        let expressions = r["arithmetic"]["expressions"].as_object().unwrap();
        for proof in proofs.iter().copied().chain(expressions.values()) {
            let derivation = &proof["arithmetic"];
            if let Some(sources) = derivation["substitutions"].as_array() {
                for id in sources {
                    let source = &expressions[&id.to_string()]["arithmetic"];
                    assert!(
                        source["round"].as_u64().unwrap() < derivation["round"].as_u64().unwrap(),
                        "{name}"
                    );
                }
            }
        }
        if !proofs.is_empty() {
            assert_eq!(r["arithmetic"]["proved"], proofs.len());
            assert_eq!(r["arithmetic"]["query_limits"], 0, "{name}");
        }
        match name {
            "weighted" => {
                assert_eq!(bits.concrete(Type::I64), Some(37));
                assert_eq!(proofs[0]["edges"].as_array().unwrap().len(), 2);
                assert_eq!(
                    proofs[0]["arithmetic"]["witnesses"]
                        .as_array()
                        .unwrap()
                        .len(),
                    2
                );
            }
            "stride" => {
                assert_eq!(bits.concrete(Type::I64), Some(13));
                assert_eq!(proofs[0]["back_edges"].as_array().unwrap().len(), 1);
            }
            "mixed" | "masked" => {
                assert_eq!(bits.concrete(Type::I64), Some(0));
                let w = &proofs[0]["arithmetic"]["witnesses"][0];
                assert_eq!(w["lhs"], w["rhs"]);
                assert!(w["lhs"].as_str().unwrap().contains("entry.rcx"));
                if name == "mixed" {
                    assert_eq!(proofs[0]["operation"], "xor");
                }
            }
            "negated" => assert_eq!(bits.concrete(Type::I64), Some(u64::MAX)),
            "wrapped" => assert_eq!(bits.concrete(Type::I64), Some(9)),
            "widened" | "through_bytes" => {
                let expected = if name == "widened" {
                    (0xffff_ffff, 9)
                } else {
                    (0xff_ffff, 23)
                };
                assert_eq!((bits.known, bits.value), expected, "{name}");
                assert!(values.len() > 1);
                assert_eq!(r["arithmetic"]["partial"], 1);
            }
            "borrow" => {
                assert_eq!(values, BTreeSet::from([0, 1]));
                assert_eq!(bits.known, !1);
                assert!(proofs.iter().all(|p| p["operation"] != "ult"));
            }
            "known_scale" => {
                assert_eq!(bits.concrete(Type::I64), Some(41));
                assert!(
                    proofs[0]["arithmetic"]["known_inputs"]
                        .as_object()
                        .unwrap()
                        .values()
                        .any(|v| v == 7)
                );
            }
            "folded_xor" => {
                assert!(bits.concrete(Type::I64).is_none());
                assert!(rows.iter().all(|row| row[i + 3] == (row[0] ^ row[1])));
                let expr = r["arithmetic"]["expressions"]
                    .as_object()
                    .unwrap()
                    .values()
                    .find(|x| x["operation"] == "sub")
                    .unwrap();
                assert_eq!(expr["form"], "u64(entry.rcx ^ entry.rdx)");
                assert_eq!(expr["edges"].as_array().unwrap().len(), 1);
                assert_eq!(expr["stores"].as_array().unwrap().len(), 1);
            }
            "inclusion" => {
                assert_eq!(bits.concrete(Type::I64), Some(0));
                assert!(
                    proofs
                        .iter()
                        .any(|p| p["operation"] == "ult" && p["result"]["value"] == 0)
                );
            }
            "disagree" | "drift" | "carry_mask" => {
                assert!(values.len() > 1);
                assert!(bits.concrete(Type::I64).is_none());
                assert!(proofs.is_empty(), "{name}");
            }
            "compose_chain" | "compose_lane" | "compose_loop" => {
                assert_eq!(bits.concrete(Type::I64), Some(0), "{name} {r}");
                let p = proofs
                    .iter()
                    .find(|p| {
                        p["operation"] == "sub" && p["arithmetic"]["substitutions"].is_array()
                    })
                    .unwrap_or_else(|| panic!("{name} {r}"));
                match name {
                    "compose_chain" => {
                        assert!(p["arithmetic"]["round"].as_u64().unwrap() >= 3, "{r}")
                    }
                    "compose_lane" => assert_eq!(p["operand_bits"], 8),
                    _ => assert!(!p["back_edges"].as_array().unwrap().is_empty()),
                }
            }
            "compose_ones" => {
                assert_eq!(bits.concrete(Type::I64), Some(u64::MAX), "{r}");
                assert!(
                    proofs
                        .iter()
                        .any(|p| p["operation"] == "or"
                            && p["arithmetic"]["substitutions"].is_array())
                );
            }
            "compose_branch" | "compose_carry" | "compose_overwrite" | "compose_carry_lane" => {
                assert!(values.len() > 1);
                assert!(bits.concrete(Type::I64).is_none(), "{name}");
                if name == "compose_overwrite" {
                    assert_eq!(bits.known, 0xff_ffff);
                }
            }
            _ => unreachable!(),
        }
        for row in &rows {
            let args = BTreeMap::from([(Rcx, row[0]), (Rdx, row[1]), (R8, row[2]), (Rsp, 0x2008)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 5000).unwrap();
            let native = row[i + 3];
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(native),
                "{name} {args:?}"
            );
            assert_eq!(native & bits.known, bits.value, "{name} {args:?}");
        }
    }
    eprintln!(
        "{} native arithmetic comparisons across {} functions",
        rows.len() * names.len(),
        names.len()
    );
}

#[test]
fn synchronized_incoming_values_agree_with_native_results() {
    let (bytes, rows) = native::<19>("relations");
    let a = Analyzer::new(&bytes).unwrap();
    assert_eq!(rows.len(), 256);
    let mut mem = ir::Snapshot::default();
    mem.scratch(0x1fc0, 112).unwrap();
    let names = [
        "rel_join",
        "rel_split",
        "rel_loop",
        "rel_drift",
        "rel_xor",
        "rel_partial",
        "rel_barrier",
        "rel_other",
        "rel_low",
        "rel_slot",
        "rel_equal",
        "rel_borrow",
        "rel_alias",
        "rel_capture",
        "rel_call",
        "rel_clobber",
    ];
    for (i, name) in names.into_iter().enumerate() {
        let (&entry, _) = a
            .map()
            .exports
            .iter()
            .find(|(_, exports)| exports.iter().any(|e| e == name))
            .unwrap();
        let f = ir::lift_at(&a, entry).unwrap();
        let (opt, _) = f.optimize().unwrap();
        let graph = f.visit_states().unwrap();
        assert_eq!(graph.limit, None, "{name}");
        let bits = graph.return_rax.unwrap();
        let returns = graph
            .visits
            .iter()
            .filter(|v| v.return_rax.is_some())
            .count();
        let report = investigate(&a, entry, "rax", None, None, 2000).unwrap();
        let cross = &report.full["cross_block"];
        let evidence = &cross["relations"];
        let short = &report.compact["cross_block"]["relations"];
        let pair = &evidence["stack"]["pairs"][0];
        let proofs: Vec<_> = evidence["proofs"]
            .as_object()
            .into_iter()
            .flat_map(|o| o.values())
            .collect();
        let values = rows.iter().map(|r| r[i + 3]).collect::<BTreeSet<_>>();
        match name {
            "rel_join" | "rel_loop" => {
                assert_eq!(bits.concrete(Type::I64), Some(37));
                assert_eq!(returns, 1);
                assert_eq!(proofs.len(), 1);
                let p = proofs[0];
                assert_eq!(p["stores"].as_array().unwrap().len(), 2);
                assert_eq!(
                    p["loads"].as_array().unwrap().len(),
                    if name == "rel_loop" { 2 } else { 1 }
                );
                assert_eq!(p["operation"], "sub");
                assert_eq!(pair["register"], "rax");
                assert_eq!(pair["register_block"], pair["block"]);
                assert_eq!(pair["entry_rsp_offset"], 8);
                assert_eq!(pair["versions"].as_array().unwrap().len(), 8);
                assert_eq!(pair["constant"], 37);
                assert_eq!(short["pair"]["slot_form"], pair["slot_form"]);
                assert!(
                    pair["slot_form"]
                        .as_str()
                        .unwrap()
                        .ends_with(".rax - 0x25)")
                );
                assert_eq!(short["example"]["result"]["value"], 37);
                if name == "rel_join" {
                    assert_eq!(cross["unreachable_edges"].as_array().unwrap().len(), 1);
                    let inputs = p["shared_parameters"]
                        .as_object()
                        .unwrap()
                        .values()
                        .map(|s| s["register"].as_str().unwrap())
                        .collect::<BTreeSet<_>>();
                    assert_eq!(inputs, BTreeSet::from(["rcx", "rdx"]));
                    assert_eq!(evidence["stack"]["pairs"].as_array().unwrap().len(), 1);
                } else {
                    assert_eq!(p["back_edges"].as_array().unwrap().len(), 1);
                    assert_eq!(pair["back_edges"], p["back_edges"]);
                }
            }
            "rel_split" | "rel_drift" | "rel_other" | "rel_alias" | "rel_barrier"
            | "rel_clobber" => {
                assert!(pair.is_null() && proofs.is_empty(), "{name}");
                assert_eq!(bits.known, 0, "{name}");
                if name == "rel_split" {
                    assert_eq!(returns, 2);
                    assert_eq!(values, BTreeSet::from([37, 99]));
                }
            }
            "rel_partial" => {
                assert_eq!(bits.known, !(255u64 << 24));
                assert_eq!(bits.value, 0x02146638 & bits.known);
                assert_eq!(proofs[0]["result"]["known"], bits.known);
            }
            "rel_xor" => assert_eq!(bits.concrete(Type::I64), Some(0x02146638)),
            "rel_low" => assert_eq!(bits.concrete(Type::I64), Some(15)),
            "rel_equal" => {
                assert_eq!(bits.concrete(Type::I64), Some(1));
                assert!(
                    proofs
                        .iter()
                        .any(|p| p["operation"] == "ult" && p["result"]["value"] == 0)
                );
            }
            "rel_borrow" => {
                assert_eq!(bits.known, !1);
                assert_eq!(values, BTreeSet::from([0, 1]));
                assert!(proofs.iter().all(|p| p["operation"] != "ult"));
            }
            "rel_slot" => {
                assert_eq!(pair["operation"], "xor");
                assert_eq!(pair["constant"], 124);
                assert_eq!(bits.known, 0);
            }
            "rel_capture" => {
                assert_eq!(pair["register"], "rcx");
                assert_eq!(pair["register_block"], entry);
                assert_ne!(pair["block"], entry);
                assert_eq!(pair["constant"], 0u64.wrapping_sub(17));
                assert_eq!(pair["slot_form"], "u64(entry.rcx + 0x11)");
            }
            "rel_call" => {
                assert_eq!(bits.concrete(Type::I64), Some(23));
                assert_eq!(proofs[0]["summarized_calls"].as_array().unwrap().len(), 1);
            }
            _ => unreachable!(),
        }
        for row in &rows {
            let args = BTreeMap::from([
                (Rcx, row[0]),
                (Rdx, row[1]),
                (R8, row[2]),
                (Rsp, 0x2008),
                (ImageBase, a.map().headers.preferred_base),
            ]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 5000).unwrap();
            let native = row[i + 3];
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(native),
                "{name} {args:?}"
            );
            assert_eq!(bits.value, native & bits.known, "{name} {args:?}");
        }
    }
    eprintln!(
        "{} native relation comparisons across {} functions",
        rows.len() * names.len(),
        names.len()
    );
}
