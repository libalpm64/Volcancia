//! Only the repository's own freshly built arithmetic fixture runs natively.
#![cfg(all(target_os = "windows", target_arch = "x86_64"))]

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use volcanica::{
    cfg::{Analyzer, Origin},
    ir::{self, Location, Location::*, Type},
};

fn counted(name: &str) -> bool {
    matches!(
        name,
        "shl64"
            | "shr32"
            | "sar16"
            | "shl8"
            | "shr8"
            | "rol8"
            | "ror64"
            | "rcl8"
            | "rcr16"
            | "rcl64"
            | "rcr32"
    )
}

// Only compare architecturally defined flags against the CPU. For every
// other flag require the interpreter to report an unknown bit.
fn defined_flag(name: &str, b: u64, flag: Location) -> bool {
    match name {
        name if name.starts_with("div") || name.starts_with("idiv") => flag == Df,
        "bsf64" | "bsr64" => matches!(flag, Zf | Df),
        "tzcnt32" | "lzcnt64" => matches!(flag, Cf | Zf | Df),
        name if name.starts_with("bt") => matches!(flag, Cf | Zf | Df),
        "logical" | "parity8" => flag != Af,
        "countdown" if b & 7 == 0 => flag != Af,
        "imul64" | "imul16" | "imul8" | "mul_high" | "imul_high" => matches!(flag, Cf | Of | Df),
        "rol8" | "ror64" | "rcl8" | "rcr16" | "rcl64" | "rcr32" => {
            let n = b & if name.ends_with("64") { 63 } else { 31 };
            flag != Of || n <= 1
        }
        "shl64" | "shr32" | "sar16" | "shl8" | "shr8" => {
            let n = b & if name == "shl64" { 63 } else { 31 };
            match flag {
                Af => n == 0,
                Of => n <= 1,
                Cf if matches!(name, "shl8" | "shr8") => n < 8,
                _ => true,
            }
        }
        _ => true,
    }
}

#[test]
fn compare_native_integer_results_and_defined_flags() {
    let dir = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/native");
    let exe = dir.path().join("integer.exe");
    assert!(
        Command::new("g++")
            .current_dir(dir.path())
            .args(["-std=c++17", "-O2", "-static", "-Wall", "-Wextra"])
            .arg(root.join("integer.cpp"))
            .arg(root.join("integer.S"))
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap()
            .success()
    );
    let bytes = fs::read(&exe).unwrap();
    let analyzer = Analyzer::new(&bytes).unwrap();
    let mut functions = BTreeMap::new();
    for name in [
        "sum64",
        "diff32",
        "diff16",
        "high8",
        "choose",
        "diamond",
        "countdown",
        "negate",
        "logical",
        "parity8",
        "read16",
        "folded",
        "frame_io",
        "write16",
        "nested_sum",
        "shl64",
        "shr32",
        "sar16",
        "shl8",
        "shr8",
        "rol8",
        "ror64",
        "rcl8",
        "rcr16",
        "rcl64",
        "rcr32",
        "adc_chain",
        "sbb_chain",
        "adc64",
        "sbb16",
        "borrow_mask",
        "imul64",
        "imul16",
        "imul8",
        "mul_high",
        "imul_high",
        "extend8",
        "extend16",
        "extend32",
        "sign16",
        "sign32",
        "sign64",
        "bt_reg",
        "bts_reg",
        "btr_reg",
        "btc_reg",
        "bt_imm",
        "bts_imm",
        "btr_imm",
        "btc_imm",
        "btc_mem",
        "bsf64",
        "bsr64",
        "tzcnt32",
        "lzcnt64",
        "popcnt16",
        "exchange_slot",
        "packed_io",
        "scalar_io",
        "atomic_xadd",
        "atomic_cmp",
        "div8",
        "idiv8",
        "div16",
        "idiv16",
        "div32",
        "idiv32",
        "div64",
        "idiv64",
        "shift_xmm",
        "zero_xmm",
    ] {
        let supported = match name {
            "tzcnt32" => is_x86_feature_detected!("bmi1"),
            "lzcnt64" => is_x86_feature_detected!("lzcnt"),
            "popcnt16" => is_x86_feature_detected!("popcnt"),
            _ => true,
        };
        if !supported {
            println!("Skipping {name}: CPU feature unavailable");
            continue;
        }
        let (&rva, _) = analyzer
            .map()
            .exports
            .iter()
            .find(|(_, aliases)| aliases.iter().any(|s| s == name))
            .unwrap();
        let graph = analyzer.at(rva).unwrap();
        assert_eq!(graph.origin, Origin::Runtime);
        let f = ir::lift_at(&analyzer, rva).unwrap_or_else(|err| panic!("{name}: {err:#}"));
        f.verify().unwrap();
        let (optimized, stats) = f.optimize().unwrap();
        if name == "nested_sum" {
            assert_eq!(stats.callees.len(), 2);
            assert!(stats.callees.values().all(|s| s.callees.len() == 1));
            assert!(!ir::lift(&graph).unwrap().frontier_counts().is_empty());
        }
        assert!(
            f.frontier_counts().is_empty() && f.finding_counts().is_empty(),
            "partial native fixture {name}"
        );
        assert!(stats.values_after <= stats.values_before);
        if name == "folded" {
            assert_eq!(stats.folded_branches, 1);
            assert!(stats.constant_parameters > 0);
            assert_eq!(stats.blocks_before, stats.blocks_after + 1);
        }
        let (again, stable) = optimized.optimize().unwrap();
        assert_eq!(stable.rounds, 1);
        assert_eq!(again.to_string(), optimized.to_string());
        let (characterized, _) = f.optimize_rewrites(&graph).unwrap();
        // Independent lifting stops at calls. Keep the linked nested fixture
        // in the original oracle and compare all other fixtures both ways.
        let bundled = (name != "nested_sum").then(|| {
            let body = ir::lift_independent(&graph).unwrap();
            assert!(body.frontier_counts().is_empty() && body.finding_counts().is_empty());
            let (optimized, _) = body.optimize().unwrap();
            (body, optimized)
        });
        functions.insert(name, (f, optimized, characterized, bundled));
    }

    let path = dir.path().join("observed.txt");
    let mut child = Command::new(&exe)
        .current_dir(dir.path())
        .stdin(Stdio::null())
        .stdout(fs::File::create(&path).unwrap())
        .spawn()
        .unwrap();
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert!(status.success());
            break;
        }
        if start.elapsed() > Duration::from_secs(5) {
            let _ = child.kill();
            let _ = child.wait();
            panic!("integer fixture timed out");
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    assert!(fs::metadata(&path).unwrap().len() < 8 * 1024 * 1024);
    let samples = fs::read_to_string(path).unwrap();
    let mut counts = BTreeMap::new();
    let mut bundle_cases = 0usize;
    let mut checks = 0;
    let mut undefined = 0;
    let mut disagreements = 0;
    let mut overdefined = 0;
    let mut missing = 0;
    let mut undefined_destinations = 0;
    let mut failures = Vec::new();
    for line in samples.lines() {
        let mut fields = line.split_ascii_whitespace();
        let name = fields.next().unwrap();
        let [a, b, result, flags]: [u64; 4] =
            std::array::from_fn(|_| u64::from_str_radix(fields.next().unwrap(), 16).unwrap());
        assert!(fields.next().is_none());
        *counts.entry(name).or_insert(0) += 1;
        let mut inputs = BTreeMap::from([(Rcx, a), (Rdx, b), (Df, 0)]);
        let mut memory = ir::Snapshot::default();
        if name == "read16" {
            inputs.insert(Rcx, 0x1000);
            memory.insert(0x1000, &a.to_le_bytes()).unwrap();
        } else if name == "write16" {
            inputs.insert(Rcx, 0x1000);
            memory.insert_writable(0x1000, &a.to_le_bytes()).unwrap();
        } else if matches!(
            name,
            "btc_mem"
                | "exchange_slot"
                | "packed_io"
                | "scalar_io"
                | "atomic_cmp"
                | "atomic_xadd"
                | "shift_xmm"
        ) {
            inputs.insert(Rsp, 0x2008);
            memory.scratch(0x2010, 32).unwrap();
        } else if name == "frame_io" {
            inputs.insert(Rsp, 0x2018);
            inputs.insert(Rbp, 0x3010);
            memory.scratch(0x2000, 24).unwrap();
        } else if name == "nested_sum" {
            inputs.insert(Rsp, 0x4018);
            inputs.insert(Rbp, 0x5010);
            inputs.insert(ImageBase, analyzer.map().headers.preferred_base);
            memory.scratch(0x3e00, 0x218).unwrap();
        }
        let (original, optimized, characterized, bundled) = &functions[name];
        original
            .run_checked(characterized, &inputs, &memory, 1_000)
            .unwrap_or_else(|e| panic!("characterization {line}: {e:#}"));
        let (run, check) = original
            .run_checked(optimized, &inputs, &memory, 1_000)
            .unwrap_or_else(|e| panic!("{line}: {e:#}"));
        assert!(check.optimized_steps <= check.original_steps);
        if let Some((body, opt)) = bundled {
            let (compact, _) = body
                .run_checked(opt, &inputs, &memory, 1_000)
                .unwrap_or_else(|e| panic!("bundled {line}: {e:#}"));
            for loc in ir::Location::FLAGS.into_iter().chain([Rax]) {
                assert_eq!(run.outputs[&loc], compact.outputs[&loc], "{loc} {line}");
            }
            assert_eq!(run.written, compact.written, "{line}");
            bundle_cases += 1;
        }
        let expected_effects = match name {
            "read16" => (3, 0, 0),
            "frame_io" => (3, 4, 16),
            "write16" => (2, 2, 3),
            "nested_sum" => (11, 11, 48),
            "btc_mem" => (3, 3, 16),
            "exchange_slot" | "atomic_cmp" | "atomic_xadd" => (2, 2, 8),
            "shift_xmm" => (2, 2, 16),
            "packed_io" => (5, 6, 17),
            "scalar_io" => (1, 1, 8),
            _ => (0, 0, 0),
        };
        assert_eq!(
            (run.loads, run.stores, run.written.len()),
            expected_effects,
            "{line}"
        );
        if name == "nested_sum" {
            assert_eq!(run.calls.len(), 3);
            assert_eq!(run.calls.values().sum::<u64>(), 4);
            assert_eq!(result, a.wrapping_add(b).wrapping_add(b));
            assert_eq!(run.outputs[&Rsp].value, inputs[&Rsp]);
            assert_eq!(run.outputs[&Rbp].value, inputs[&Rbp]);
        } else if name == "frame_io" {
            for loc in [Rsp, Rbp] {
                assert_eq!(run.outputs[&loc].concrete(Type::I64), Some(inputs[&loc]));
            }
            for (i, byte) in result.to_le_bytes().iter().enumerate() {
                assert_eq!(
                    run.written[&(0x2008 + i as u64)].concrete(Type::I8),
                    Some(u64::from(*byte))
                );
            }
        } else if name == "write16" {
            let mut cell = a.to_le_bytes();
            for (&addr, byte) in &run.written {
                cell[(addr - 0x1000) as usize] = byte.concrete(Type::I8).unwrap() as u8;
            }
            assert_eq!(u64::from_le_bytes(cell), result);
        }
        if matches!(name, "bsf64" | "bsr64") && a == 0 {
            undefined_destinations += 1;
            assert_eq!(run.outputs[&Rax].known, 0, "{line}");
        } else {
            assert_eq!(
                run.outputs[&Rax].concrete(Type::I64),
                Some(result),
                "{line}"
            );
        }
        if name == "countdown" {
            assert_eq!(run.outputs[&Rdx].concrete(Type::I64), Some(0));
            assert_eq!(run.blocks_executed, 2 + (b & 7));
        }
        for (flag, bit) in [
            (Cf, 0),
            (Pf, 2),
            (Af, 4),
            (Zf, 6),
            (Sf, 7),
            (Df, 10),
            (Of, 11),
        ] {
            let expected = defined_flag(name, b, flag).then(|| {
                checks += 1;
                (flags >> bit) & 1
            });
            undefined += usize::from(expected.is_none());
            let observed = run.outputs[&flag].concrete(Type::I1);
            if observed != expected {
                match (observed, expected) {
                    (Some(_), Some(_)) => disagreements += 1,
                    (Some(_), None) => overdefined += 1,
                    _ => missing += 1,
                }
                if failures.len() < 8 {
                    failures.push(format!(
                        "{line} {flag}: expected {expected:?}, got {observed:?}"
                    ));
                }
            }
        }
    }
    println!("{bundle_cases} bundled/optimized comparisons against native fixture cases");
    for name in functions.keys() {
        assert_eq!(
            counts[name],
            21 * 21 + 256 + if counted(name) { 512 } else { 0 },
            "{name}"
        );
    }
    println!(
        "{} original/optimized IR and native comparisons, {checks} defined flag checks",
        samples.lines().count()
    );
    println!("{undefined} architecturally undefined flag checks");
    println!("{undefined_destinations} architecturally undefined destinations checked");
    println!("Defined IR/native disagreements: {disagreements}");
    println!("IR defined on architecturally undefined flags: {overdefined}");
    println!("IR unknown on defined flags: {missing}");
    assert!(failures.is_empty(), "{failures:#?}");

    let output = Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .arg("ir")
        .arg(&exe)
        .args([
            "countdown",
            "--optimize",
            "--run",
            "--strict",
            "--json",
            "--set",
            "rcx=2a",
            "--set",
            "rdx=3",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["execution"]["outputs"]["rax"]["value"], 0x30);
    assert_eq!(report["execution"]["blocks_executed"], 5);
    let diff = &report["differential"];
    assert_eq!(diff["optimized_steps"], report["execution"]["steps"]);
    assert!(diff["original_steps"].as_u64().unwrap() > diff["optimized_steps"].as_u64().unwrap());
    assert_eq!(diff["trace_sha256"].as_str().unwrap().len(), 64);
    assert!(report["optimization"]["dead_definitions"].as_u64().unwrap() > 0);
    assert_eq!(report["function"]["origin"], "runtime");
    assert_eq!(report["sha256"], volcanica::sha256(&bytes));
}
