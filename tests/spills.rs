//! Check spill lifetimes, frame isolation and the unchanged strict contract.
use std::{collections::BTreeMap, process::Command};
use volcanica::{
    codegen::scalar::{self, SpillPolicy, SpillRequired},
    ir::{self, Location, Type},
    lang, program,
};

const EXAMPLE: &str = include_str!("../examples/queries/spill.vc");
const ALLOW: SpillPolicy = SpillPolicy::Allow;

fn tree(mut nodes: Vec<String>, op: &str) -> String {
    while nodes.len() > 1 {
        nodes = nodes
            .chunks(2)
            .map(|pair| match pair {
                [x, y] => format!("({x} {op} {y})"),
                [x] => x.clone(),
                _ => unreachable!(),
            })
            .collect();
    }
    nodes.pop().unwrap()
}

fn reduction(n: usize) -> String {
    tree((1..=n).map(|i| format!("(a + {i})")).collect(), "^")
}

fn chain(n: usize) -> String {
    let mut script = String::from("let x=symbolic<u64>(\"x\")\nlet v0=x+1\n");
    for i in 1..n {
        script.push_str(&format!("let v{i}=v{}+{}\n", i - 1, i + 1));
    }
    let expr = tree((0..n).rev().map(|i| format!("~~v{i}")).collect(), "-");
    format!("{script}emit {{result:{expr}}}")
}

fn function(source: &str) -> ir::Function {
    lang::compile_formula(source)
        .unwrap()
        .lower_scalar(None)
        .unwrap()
        .function
}

#[test]
fn old_pressure_rejection_and_deterministic_slot_reuse() {
    let f = function(EXAMPLE);
    assert!(scalar::compile(&f).unwrap_err().is::<SpillRequired>());
    let body = scalar::compile_with_policy(&f, ALLOW).unwrap();
    let stats = &body.allocation.spills;
    assert_eq!((stats.slots, stats.stores, stats.reloads), (1, 2, 2));
    assert_eq!(body.frame_bytes, 8);
    assert_eq!(
        body.bytes,
        scalar::compile_with_policy(&f, ALLOW).unwrap().bytes
    );
    let small = function(r#"let x=symbolic<u64>("x") emit{result:x+9}"#);
    let clean = scalar::compile_with_policy(&small, ALLOW).unwrap();
    assert_eq!(clean.bytes, scalar::compile(&small).unwrap().bytes);
    assert_eq!((clean.frame_bytes, clean.allocation.spills.slots), (0, 0));
}

fn verify(script: &str, word: bool) -> scalar::Body {
    let formula = lang::compile_formula(script).unwrap();
    let f = formula.lower_scalar(None).unwrap().function;
    let body = scalar::compile_with_policy(&f, ALLOW).unwrap();
    let g = body.relift().unwrap();
    let stats = &body.allocation.spills;
    assert!(stats.slots > 0);
    assert_eq!(stats.stores, stats.reloads);
    assert_eq!(body.frame_bytes % 16, 8);
    let sp = 0x10008;
    let mut memory = ir::Snapshot::default();
    memory
        .scratch(sp - u64::from(body.frame_bytes), 8 * stats.slots)
        .unwrap();
    let mut seed = 0x789abcddcbeef123u64;
    for i in 0..64 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let raw = match i {
            0 => 0,
            1 => u64::MAX,
            2 => 1 << 63,
            3 => 1 << 31,
            _ => seed,
        };
        let regs = BTreeMap::from([(Location::Rcx, raw), (Location::Rsp, sp)]);
        let x = if word { raw & 0xffff_ffff } else { raw };
        let expected = formula
            .evaluate_output("result", &BTreeMap::from([("x".to_string(), x.into())]))
            .unwrap()
            .as_u64()
            .unwrap();
        let end = g.run_with_memory(&regs, &memory, 2_000_000).unwrap();
        assert_eq!(
            end.outputs[&Location::Rax].concrete(Type::I64),
            Some(expected)
        );
        assert_eq!(end.outputs[&Location::Rsp].concrete(Type::I64), Some(sp));
        assert_eq!(end.written.len(), stats.slots * 8);
        assert_eq!(
            (end.loads, end.stores),
            (stats.reloads as u64, stats.stores as u64)
        );
    }
    body
}

#[test]
fn narrow_values_wide_slots_and_noncommutative_uses() {
    for ty in ["u32", "u64"] {
        let expr = tree((1..=256).map(|n| format!("(x * {n})")).collect(), "-");
        let script = format!(r#"let x=symbolic<{ty}>("x") emit{{ result: u64({expr}) }}"#);
        let body = verify(&script, ty == "u32");
        assert!(body.allocation.spills.slots >= 2);
    }
    let large = verify(&chain(39), false);
    assert_eq!(large.allocation.spills.slots, scalar::MAX_SPILL_SLOTS);
    assert_eq!(large.frame_bytes, 264);
    let e = scalar::compile_with_policy(&function(&chain(40)), ALLOW).unwrap_err();
    assert!(e.to_string().contains("exceeds 32 slots"), "{e}");
}

fn module() -> String {
    let x = reduction(128);
    let y = reduction(256);
    format!(
        "fn reduce(a:u64)->u64{{return {y}}}
        fn main(a:u64)->u64{{
          var n:u32=0
          var total=a
          while n<2 {{
            let t={x}
            let q=reduce(total)
            total=total + q + t
            n=n+1
          }}
          let tail={x}
          return total+tail
        }}"
    )
}

fn fold(x: u64, n: u64) -> u64 {
    (1..=n).fold(0, |result, i| result ^ x.wrapping_add(i))
}

#[test]
fn separate_spill_area_per_frame_reused_across_statements() {
    let p = lang::compile_program(&module()).unwrap();
    assert!(
        program::compile(&p, None)
            .unwrap_err()
            .is::<SpillRequired>()
    );
    let body = program::compile_with_policy(&p, None, ALLOW).unwrap();
    let (callee, caller) = (&body.functions[0], &body.functions[1]);
    assert_eq!(caller.shadow_bytes, 32);
    assert_eq!((callee.spills.slots, caller.spills.slots), (2, 1));
    for f in &body.functions {
        assert_eq!(f.spill_offset, f.shadow_bytes + 8 * f.slots.len() as u32);
        assert!(f.spill_offset + 8 * f.spills.slots as u32 <= f.frame_bytes);
        assert_eq!(f.frame_bytes % 16, 8);
    }
    let checked = body.check(&p).unwrap();
    let optimized = program::compile_optimized(&p, None, ALLOW).unwrap();
    let other = optimized.check(&p).unwrap();
    for a in [0, 1, 100, 0xffffffff, 1 << 63, u64::MAX] {
        let mut t = a;
        for _ in 0..2 {
            t = t.wrapping_add(fold(t, 256)).wrapping_add(fold(a, 128));
        }
        let end = checked.compare(&[a], 100).unwrap();
        assert_eq!(end.result, t.wrapping_add(fold(a, 128)));
        assert_eq!(end.calls, 2);
        assert_eq!(end.result, other.compare(&[a], 100).unwrap().result);
    }
}

#[test]
fn cli_allows_spills_only_when_requested() {
    let temp = tempfile::tempdir().unwrap();
    for (program, text) in [(false, EXAMPLE.to_owned()), (true, module())] {
        let source = temp.path().join("pressure.vc");
        std::fs::write(&source, text).unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_volcanica"));
        cmd.arg("compile")
            .arg(source)
            .args(["--trials", "8", "--json"]);
        if program {
            cmd.arg("--program");
        }
        let refused = cmd.output().unwrap();
        assert!(!refused.status.success() && refused.stdout.is_empty());
        assert!(String::from_utf8_lossy(&refused.stderr).contains("would spill"));
        let run = cmd.arg("--allow-spills").output().unwrap();
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
        let report: serde_json::Value = serde_json::from_slice(&run.stdout).unwrap();
        let stats = if program {
            &report["body"]["functions"][1]["spills"]
        } else {
            &report["body"]["allocation"]["spills"]
        };
        assert_eq!(stats["slots"], 1);
    }
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn native_spills_preserve_results_in_leaf_and_nested_frames() {
    use std::{fmt::Write, fs};
    // Fixed arithmetic only. No input script or external binary is loaded.
    let script = format!(
        r#"let x=symbolic<u32>("x") emit {{result:{}}}"#,
        reduction(256).replace('a', "x")
    );
    let leaf = scalar::compile_with_policy(&function(&script), ALLOW).unwrap();
    let p = lang::compile_program(&module()).unwrap();
    let body = program::compile_with_policy(&p, None, ALLOW).unwrap();
    assert!(leaf.allocation.spills.slots >= 2);
    body.check(&p).unwrap().compare(&[100], 100).unwrap();
    let mut asm = String::from(".text\n.globl leaf_check\nleaf_check:\n");
    for byte in leaf.bytes {
        writeln!(asm, ".byte {byte}").unwrap();
    }
    let start = body.functions.last().unwrap().start as usize;
    for (index, byte) in body.bytes.iter().enumerate() {
        if index == start {
            asm.push_str(".globl frame_check\nframe_check:\n");
        }
        writeln!(asm, ".byte {byte}").unwrap();
    }
    let temp = tempfile::tempdir().unwrap();
    let exe = temp.path().join("verify.exe");
    fs::write(temp.path().join("fixed.s"), asm).unwrap();
    fs::write(
        temp.path().join("verify.cpp"),
        include_str!("native/spills.cpp"),
    )
    .unwrap();
    let build = Command::new("g++")
        .current_dir(temp.path())
        .args([
            "-std=c++17",
            "-O2",
            "-static",
            "fixed.s",
            "verify.cpp",
            "-o",
        ])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(exe).current_dir(temp.path()).output().unwrap();
    assert!(
        run.status.success(),
        "{:?} {}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    println!("32768 native spill return checks passed");
}
