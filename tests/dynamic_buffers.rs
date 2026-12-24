use std::process::Command;
use volcanica::{
    ir,
    lang::{self, program::VerificationBudget},
    program,
};
const COPY: &str = include_str!("../examples/programs/dynamic_copy.vc");
const BYTE: &str = include_str!("../examples/programs/sparse_byte.vc");

#[test]
fn dynamic_copy_checks_each_offset_and_the_budget_boundary() {
    let p = lang::compile_program(COPY).unwrap();
    let body = program::compile_optimized(&p, None, Default::default()).unwrap();
    let checked = body.check(&p).unwrap();
    let n = 8193;
    let args = [0x30000, 0x30000 + n, n];
    let limits = VerificationBudget {
        memory_bytes: n * 2,
        ..Default::default()
    };
    let trial = checked.compare_with_budget(&args, limits).unwrap();
    assert_eq!(trial.result, n);
    assert_eq!(trial.array_checks, 2 * n as usize);
    assert_eq!(trial.bounds_checks, trial.array_checks);
    assert_eq!(trial.buffer_bytes, trial.array_checks);
    let stop = checked
        .compare_with_budget(
            &args,
            VerificationBudget {
                memory_bytes: 2 * n - 1,
                ..limits
            },
        )
        .unwrap_err();
    assert_eq!(
        stop.downcast_ref::<ir::BudgetExceeded>().unwrap().resource,
        "buffer bytes"
    );
    for args in [[0x30000, 0x30000 + n - 1, n], [u64::MAX, 0x40000, 2]] {
        assert!(
            checked
                .compare_with_budget(&args, limits)
                .unwrap_err()
                .is::<lang::program::OutsideDomain>()
        );
    }
    assert_eq!(
        checked
            .compare_with_budget(
                &[0, 0, 0],
                VerificationBudget {
                    memory_bytes: 0,
                    ..limits
                }
            )
            .unwrap()
            .result,
        0
    );
}

#[test]
fn sparse_high_offsets_and_checked_underflow() {
    let n = 1u64 << 40;
    let limits = VerificationBudget {
        memory_bytes: 1,
        ..Default::default()
    };
    let last = BYTE
        .replace("index < n", "n > 0")
        .replace("data[index]", "data[n - 1]");
    let literal = BYTE
        .replace("index < n", "n >= 4294967298")
        .replace("data[index]", "data[4294967297]");
    for (source, offset) in [
        (BYTE, n - 1),
        (last.as_str(), n - 1),
        (literal.as_str(), 4294967297),
    ] {
        let p = lang::compile_program(source).unwrap();
        assert!(p.prove_bounds().accesses[0].proven);
        let body = program::compile(&p, None).unwrap();
        let trial = body
            .check(&p)
            .unwrap()
            .compare_with_budget(&[0x30000, n, offset], limits)
            .unwrap();
        assert_eq!(trial.buffer_bytes, 1);
        assert_eq!(trial.result, ((offset * 37 + 13) & 255));
    }
    let unguarded = lang::compile_program(&last.replace("@require(n > 0)\n", "")).unwrap();
    assert!(!unguarded.prove_bounds().accesses[0].proven);
    assert!(
        unguarded
            .run(&[0, 0, 0], 256)
            .unwrap_err()
            .to_string()
            .contains("out of bounds")
    );
}

#[test]
fn loops_need_both_a_valid_base_case_and_an_inductive_step() {
    for source in [COPY, include_str!("../examples/programs/custom_copy.vc")] {
        let proof = lang::compile_program(source).unwrap().prove_bounds();
        assert_eq!(proof.loops.len(), 1);
        assert!(proof.loops[0].proven);
        assert_eq!(proof.loops[0].invariant.as_deref(), Some("0 <= i <= n"));
        assert_eq!(proof.accesses.len(), 2);
        assert!(proof.accesses.iter().all(|a| a.proven));
    }
    let source = include_str!("../examples/programs/custom_copy.vc");
    for bad in [
        source.replace("i < n", "i <= n"),
        source.replace("i + 1", "i + 2"),
        source.replace("i: u64 = 0", "i: u64 = 2"),
    ] {
        let p = lang::compile_program(&bad).unwrap();
        assert!(!p.prove_bounds().loops[0].proven);
    }
    let off = lang::compile_program(&source.replace("i < n", "i <= n")).unwrap();
    assert!(off.prove_bounds().accesses.iter().all(|a| !a.proven));
    let stale = source.replace("dst[i] = src[i]", "i = n\n        dst[i] = src[i]");
    let proof = lang::compile_program(&stale).unwrap().prove_bounds();
    assert!(!proof.loops[0].proven && proof.accesses.iter().all(|a| !a.proven));
}

#[test]
fn bounds_must_hold_on_both_incoming_paths() {
    let source = "def get(data: buf[u8, n], n: u64, index: u64) -> u64:
    i: u64 = index
    if i < n:
        if index == 0:
            i = n
        b: u8 = data[i]
    return n";
    let p = lang::compile_program(source).unwrap();
    assert!(!p.prove_bounds().accesses[0].proven);
    assert!(p.run(&[0x30000, 9, 0], 128).is_err());
}

#[test]
fn separate_stops_are_incomplete_and_do_not_publish() {
    let tmp = tempfile::tempdir().unwrap();
    let obj = tmp.path().join("out.obj");
    for (option, resource) in [
        ("--memory-budget", "buffer bytes"),
        ("--step-budget", "statement budget"),
        ("--ir-step-budget", "IR step limit"),
    ] {
        let r = Command::new(env!("CARGO_BIN_EXE_volcanica"))
            .args([
                "compile",
                "examples/programs/dynamic_copy.vc",
                "--json",
                "--args",
                "10",
                option,
                "1",
                "--out",
            ])
            .arg(&obj)
            .output()
            .unwrap();
        assert_eq!(r.status.code(), Some(3), "{r:?}");
        let j: serde_json::Value = serde_json::from_slice(&r.stderr).unwrap();
        assert_eq!(j["status"], "incomplete");
        assert_eq!(j["reason"], "budget_exceeded");
        assert_eq!(j["budget"]["resource"], resource);
        assert!(!obj.exists());
    }
    let r = Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .args([
            "verify",
            "examples/programs/sparse_byte.vc",
            "--args",
            "1099511627776,1099511627775",
            "--memory-budget",
            "1",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(r.status.success(), "{r:?}");
    let j: serde_json::Value = serde_json::from_slice(&r.stdout).unwrap();
    assert_eq!(j["execution"]["buffer_bytes"], 1);
    assert_eq!(j["symbolic_bounds"]["accesses"][0]["proven"], true);
}

#[test]
fn sparse_reservations_detect_overlap_in_either_direction() {
    let bytes = ir::BytePattern { seed: 0, stride: 1 };
    let mut m = ir::Snapshot::with_sparse_budget(2);
    m.map_pattern(0x100000, 1 << 40, bytes).unwrap();
    assert!(m.scratch(0x100000 + 50000000, 8).is_err());
    assert!(m.map_pattern(0x100000 - 1, 2, bytes).is_err());
    assert!(m.map_pattern(u64::MAX, 2, bytes).is_err());
    m.scratch(0x100000 - 8, 8).unwrap();
    assert!(m.map_pattern(0x100000 - 9, 2, bytes).is_err());
}

#[test]
fn repeated_writes_only_charge_once_and_reads_observe_writes() {
    let src = "def change(data: buf[u8, n], n: u64) -> u64:
    data[5000] = 1
    data[5000] = 87
    b: u8 = data[5000]
    return zext(b, u64)";
    let p = lang::compile_program(src).unwrap();
    let body = program::compile(&p, None).unwrap();
    let limits = VerificationBudget {
        memory_bytes: 1,
        ..Default::default()
    };
    let result = body
        .check(&p)
        .unwrap()
        .compare_with_budget(&[0x30000, 5001], limits)
        .unwrap();
    assert_eq!(
        (result.result, result.buffer_bytes, result.bounds_checks),
        (87, 1, 3)
    );
    assert!(
        p.run(&[0x30000, 5000], 256)
            .unwrap_err()
            .to_string()
            .contains("out of bounds")
    );
}
