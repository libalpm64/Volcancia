//! Execute only the freshly built, repository-owned oracle.
#![cfg(all(target_os = "windows", target_arch = "x86_64"))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};
use volcanica::{
    cfg::Analyzer,
    ir::{self, Function, Location::*, Op, Rule, Type},
};

#[test]
fn native_rewrite_oracle() {
    let dir = tempfile::tempdir().unwrap();
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    let exe = dir.path().join("characterize.exe");
    assert!(
        Command::new("g++")
            .current_dir(dir.path())
            .args(["-O2", "-std=c++17", "-static", "-Wall", "-Wextra"])
            .arg(src.join("characterize.cpp"))
            .arg(src.join("characterize.S"))
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap()
            .success()
    );
    let bytes = fs::read(&exe).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let mut functions = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for (&rva, names) in &a.map().exports {
        let name = names[0].as_str();
        let graph = a.at(rva).unwrap();
        let f = ir::lift_at(&a, rva).unwrap_or_else(|e| panic!("{name} {e:#}"));
        let (folded, stats) = f
            .optimize_rewrites(&graph)
            .unwrap_or_else(|e| panic!("{name} {e:#}"));
        if matches!(
            name,
            "argument" | "rr_capture" | "rr_clobber_slot" | "fg_one"
        ) {
            let row = ir::characterize::characterize(&a, rva).unwrap();
            let slots = row["slots"].as_array().unwrap();
            let slot = |off: i64| slots.iter().find(|s| s["offset"] == off).unwrap();
            match name {
                "argument" => assert!(slot(16)["stores"]["arg5:64"].is_number()),
                "rr_capture" => {
                    assert!(slot(8)["loads"]["entry.rcx"].is_number());
                    assert!(slot(16)["stores"]["entry.rcx"].is_number());
                }
                "rr_clobber_slot" => assert!(slot(8)["loads"]["unresolved"].is_number()),
                "fg_one" => assert!(slot(8)["stores"]["bits8(entry.rdx,0)"].is_number()),
                _ => unreachable!(),
            }
        }
        if name.ends_with("_slots") {
            let row = ir::characterize::characterize(&a, rva).unwrap();
            let slots = row["slots"].as_array().unwrap();
            match name {
                "loop_slots" => assert!(
                    slots
                        .iter()
                        .any(|slot| slot["offset"] == 18 && slot["subrange_reads"] == 1)
                ),
                "call_slots" => {
                    let s = slots.iter().find(|slot| slot["offset"] == 8).unwrap();
                    assert_eq!(s["forwarded_reads"], 0);
                    assert_eq!(s["abi_conditional_accesses"], 1);
                    assert!(s["loads"]["unresolved"].is_number());
                }
                "skewed_slots" => assert!(slots.is_empty()),
                _ => unreachable!(),
            }
        }
        if name.starts_with("cf_") {
            let bundle = ir::investigation::investigate(&a, rva, "cf", None, None, 2000).unwrap();
            let audit = bundle.carry.unwrap();
            let restore = &audit["restores"][0];
            assert_eq!(audit["summary"]["projected"], 1);
            assert_eq!(
                restore["kind"],
                if name == "cf_bytes" {
                    "stored_cf"
                } else {
                    "saved_cf"
                }
            );
            if name == "cf_aux" {
                assert_eq!(audit["bit_tests"][0]["terms"][0]["flag"], "AF");
            }
            if name == "cf_lane" {
                assert_eq!(restore["loads"][0]["bit"], 6);
                assert_eq!(restore["loads"][0]["effect"], "zero above bit 0");
            }
        }
        if name.starts_with("fg_") {
            assert_eq!(ir::flag_gadgets(&graph).len(), 1);
            let packed = |f: &Function| {
                f.blocks
                    .values()
                    .flat_map(|b| &b.definitions)
                    .filter(|d| {
                        matches!(
                            d.op,
                            Op::FlagPreserve {
                                slot: 8,
                                save_slot: Some(9),
                                ..
                            }
                        )
                    })
                    .count()
            };
            assert_eq!(packed(&f), 1);
            assert_eq!(packed(&folded), usize::from(name != "fg_dead"));
            assert_eq!(
                folded.blocks[&rva]
                    .definitions
                    .iter()
                    .filter(|d| matches!(d.op, Op::Store { .. }))
                    .count(),
                3
            );
        }
        if name == "rr_overlap" {
            assert!(stats.select_pairs.is_empty());
        }
        if matches!(name, "rr_choices" | "rr_wide_choices") {
            assert_eq!(stats.select_pairs.len(), 1, "{name}");
            let defs = &folded.blocks[&rva].definitions;
            assert!(defs.iter().any(|d|matches!(d.op,Op::Select{no,..} if defs.iter().any(|n|n.value==no && matches!(n.op,Op::Select{..})))));
        }
        if let Some(index) = [
            "rr_or_add",
            "rr_ones_swap",
            "rr_swap_pair",
            "rr_rotate_pair",
            "rr_inverse_pair",
            "rr_xor_self",
            "rr_or_self",
            "rr_and_self",
            "rr_add_zero",
            "rr_mul_one",
            "rr_xor_zero",
            "rr_or_zero",
            "rr_and_full",
            "rr_double_not",
            "rr_choices",
        ]
        .iter()
        .position(|s| *s == name)
        {
            assert!(
                stats
                    .rules
                    .get(&Rule::ALL[index])
                    .is_some_and(|r| r.fires > 0),
                "{name} {stats:?}"
            );
        }
        if name.starts_with("rr_") {
            seen.extend(stats.rules.keys().copied());
        }
        functions.insert(name, (f, folded));
    }
    assert_eq!(seen, Rule::ALL.into_iter().collect());
    let out = Command::new(&exe).output().unwrap();
    assert!(out.status.success());
    let flags = [(Cf, 0), (Pf, 2), (Af, 4), (Zf, 6), (Sf, 7), (Of, 11)];
    let mut memory = ir::Snapshot::default();
    memory.scratch(0x3810, 32).unwrap();
    // An unknown PF survives an OR with zero. A saved one forces it
    // known. The mask clears the missing incoming CF in both cases.
    let (one, folded) = &functions["fg_one"];
    for (saved, pf) in [(0, None), (4, Some(1))] {
        let state = BTreeMap::from([
            (Rax, 0x1234),
            (Rsp, 0x3808),
            (Rcx, 0),
            (Rdx, saved),
            (Of, 0),
        ]);
        let (run, _) = one.run_checked(folded, &state, &memory, 2000).unwrap();
        assert_eq!(run.outputs[&Pf].concrete(Type::I1), pf);
        assert_eq!(run.outputs[&Cf].concrete(Type::I1), Some(0));
    }
    let mut carry_cases = 0;
    let (mut cases, mut expressions, mut checks) = (0, 0, 0);
    for line in std::str::from_utf8(&out.stdout).unwrap().lines() {
        let mut fields = line.split_ascii_whitespace();
        let name = fields.next().unwrap();
        let [x, y, expected]: [u64; 3] =
            std::array::from_fn(|_| u64::from_str_radix(fields.next().unwrap(), 16).unwrap());
        let (f, folded) = &functions[name];
        let mut inputs =
            BTreeMap::from([(Rax, 0x1234), (Rsp, 0x3808), (Rcx, x), (Rdx, y), (Df, 0)]);
        if name.starts_with("fg_") || name.starts_with("cf_") {
            for (loc, bit) in flags {
                inputs.insert(loc, x >> bit & 1);
            }
        }
        let (run, _) = f
            .run_checked(folded, &inputs, &memory, 2000)
            .unwrap_or_else(|e| panic!("{line} {e:#}"));
        if name.starts_with("cf_") {
            carry_cases += 1;
            for (loc, bit) in flags {
                if loc == Of {
                    continue;
                }
                let actual = run.outputs[&loc].concrete(Type::I1);
                if name == "cf_bytes" && loc == Af {
                    assert_eq!(actual, None, "TEST leaves AF undefined");
                } else {
                    assert_eq!(actual, Some(expected >> bit & 1), "{line} {loc}");
                }
            }
            let byte = run.written[&0x3810].concrete(Type::I8).unwrap();
            assert_eq!(byte, (expected >> 16) & 255);
            let bit = match name {
                "cf_aux" => 4,
                "cf_lane" => 2,
                _ => 0,
            };
            assert_eq!(byte, x >> bit & 1);
            assert_eq!(run.outputs[&Cf].concrete(Type::I1), Some(x & 1));
        } else if name.starts_with("fg_") {
            cases += 1;
            for (loc, bit) in flags {
                assert_eq!(
                    run.outputs[&loc].concrete(Type::I1),
                    Some(expected >> bit & 1),
                    "{line} {loc}"
                );
                checks += 1;
            }
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(0x1234));
            assert_eq!(run.outputs[&Rcx].concrete(Type::I64), Some(x));
        } else {
            expressions += 1;
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(expected),
                "{line}"
            );
        }
    }
    assert_eq!(carry_cases, 3 * 64 * 4);
    println!(
        "{carry_cases} carry comparisons, native low flags and stored bytes agree, undefined AF remained unknown"
    );
    assert_eq!(cases, 3 * 64 * 256);
    assert_eq!(expressions, 19 * 512);
    println!(
        "gadget native comparisons {cases}, {checks} defined checks, disagreements/overdefined/missing 0/0/0 (all six outputs defined). {expressions} rewrite/control native comparisons, all {} rules exercised, zero wrong results",
        seen.len()
    );
}

#[test]
fn checkout_entry_slots() {
    let dir = tempfile::tempdir().unwrap();
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native/pricing.cpp");
    let dll = dir.path().join("pricing.dll");
    assert!(
        Command::new("g++")
            .current_dir(dir.path())
            .args([
                "-std=c++17",
                "-O0",
                "-static",
                "-shared",
                "-fno-optimize-sibling-calls"
            ])
            .arg(src)
            .arg("-o")
            .arg(&dll)
            .status()
            .unwrap()
            .success()
    );
    let bytes = fs::read(dll).unwrap();
    let a = Analyzer::new(&bytes).unwrap();
    let (&entry, _) = a
        .map()
        .exports
        .iter()
        .find(|(_, names)| names.iter().any(|n| n == "total"))
        .unwrap();
    let row = ir::characterize::characterize(&a, entry).unwrap();
    let slots = row["slots"].as_array().unwrap();
    let home = slots
        .iter()
        .find(|s| s["offset"] == 8 && s["bytes"] == 8)
        .unwrap();
    assert!(
        home["stores"]["entry.rcx"].is_number() && home["loads"]["entry.rcx"].is_number(),
        "{home}"
    );
    println!(
        "checkout pricing!total {entry:#x} entry.rsp+8 store and reload attributed to entry.rcx"
    );
}
