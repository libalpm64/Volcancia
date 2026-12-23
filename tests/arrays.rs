//! Source evaluation, checked x64 address generation and independent native oracles.
use std::{collections::BTreeMap, process::Command};
use volcanica::{
    codegen::scalar::SpillPolicy,
    ir::{FindingKind, Location, Snapshot},
    lang, program,
};

const HIST: &str = include_str!("../examples/programs/histogram.vc");
const MIX: &str = r#"
fn adjust(value:u64, i:u64)->u64 {
    var a:[u64;3]=[value,0x8000000000000000,23]
    a[i]=a[i]+value
    return a[0]^a[1]^a[2]
}
fn main(x:u64,n:u64)->u64 {
    let table:[u32;4]=[2,0,1,2]
    let i=u64(table[n&3])
    var outer:[u64;3]=[x;3]
    let delta=adjust(outer[i],i)
    outer[i]=delta
    return outer[0]+outer[1]+outer[2]
}"#;

fn build(text: &str, opt: bool) -> (lang::program::Program, program::Body) {
    let p = lang::compile_program(text).unwrap();
    let compile = if opt {
        program::compile_optimized
    } else {
        program::compile_with_policy
    };
    let b = compile(&p, None, SpillPolicy::Allow).unwrap();
    (p, b)
}

#[test]
fn packed_words_and_loop_updates() {
    for opt in [false, true] {
        let (p, b) = build(HIST, opt);
        let c = b.check(&p).unwrap();
        for word in [0, 0x12001123, 0xffffffff, 0x9876543210abcdef, u64::MAX] {
            for key in [0, 1, 2, 3, u32::MAX as u64] {
                let t = c.compare(&[word, key], 200).unwrap();
                let count = (0..8).filter(|i| (word >> (4 * i)) & 3 == key & 3).count();
                assert_eq!(t.result, count as u64);
                assert_eq!((t.branches, t.bounds_checks, t.array_checks), (9, 17, 4));
            }
        }
    }
}

#[test]
fn arrays_in_caller_and_callee_are_disjoint() {
    for opt in [false, true] {
        let (p, b) = build(MIX, opt);
        let main = &b.functions[1];
        assert_eq!(main.shadow_bytes, 32);
        assert_eq!(main.arrays[0].stride, 4);
        assert_eq!(main.arrays[1].stride, 8);
        assert_eq!(main.arrays[0].offset + 16, main.arrays[1].offset);
        assert_eq!(main.arrays[1].offset + 24, main.spill_offset);
        let checked = b.check(&p).unwrap();
        for n in [0, 1, 2, 3, u64::MAX] {
            for x in [0, 1, 1 << 63, u64::MAX] {
                let t = checked.compare(&[x, n], 100).unwrap();
                let mut a = [x, 1 << 63, 23];
                let j = [2, 0, 1, 2][(n & 3) as usize];
                a[j] = a[j].wrapping_add(x);
                assert_eq!(
                    t.result,
                    (a[0] ^ a[1] ^ a[2]).wrapping_add(x.wrapping_mul(2))
                );
                assert_eq!((t.bounds_checks, t.array_checks, t.calls), (5, 7, 1));
            }
        }
    }
}

#[test]
fn invalid_dynamic_indices_reach_the_guard_before_the_access() {
    for action in ["a[i]=77 return a[0]", "return a[i]"] {
        for opt in [false, true] {
            let src = format!(
                "fn get(i:u64)->u64{{var a:[u64;2]=[11,22] {action}}} fn main(n:u64)->u64{{return get(n)}}"
            );
            let (p, b) = build(&src, opt);
            let c = b.check(&p).unwrap();
            c.compare(&[1], 50).unwrap();
            for i in [2, 3, 1 << 61, u64::MAX] {
                assert!(
                    p.run(&[i], 50)
                        .unwrap_err()
                        .to_string()
                        .contains("out of bounds")
                );
                // Independently run the re-lifted bytes without the source precheck.
                let sp = 0x20008;
                let mut mem = Snapshot::default();
                mem.scratch(sp - 4096, 4096).unwrap();
                let regs = BTreeMap::from([
                    (Location::ImageBase, 0x140000000),
                    (Location::Rsp, sp),
                    (Location::Rcx, i),
                    (Location::Df, 0),
                ]);
                let end = c.function().run_with_memory(&regs, &mem, 10000).unwrap();
                assert_eq!(end.finding.unwrap().kind, FindingKind::Trap);
                assert!(end.return_rva.is_none());
                assert_eq!(end.callee_stack.len(), 2);
                let a = &b.functions[0];
                let base =
                    sp - u64::from(b.functions[1].frame_bytes) - 8 - u64::from(a.frame_bytes)
                        + u64::from(a.arrays[0].offset);
                assert_eq!(
                    end.written[&base].concrete(volcanica::ir::Type::I8),
                    Some(11)
                );
            }
        }
    }
}

#[test]
fn invalid_literals_shapes_and_scopes_are_rejected() {
    for body in [
        "let a:[u64;2]=[0;2] return a[2]",
        "let a:[u64;2]=[0;2] return a[-1]",
        "let a:[u64;2]=[0;2] a[0]=4 return a[0]",
        "var a:[u64;2]=[0,1] a[2]=4 return a[0]",
        "let a:[u64;1]=[0,1] return 0",
        "let a:[u64;2]=[0] return 0",
        "let a:[u64;2]=[0;3] return 0",
        "let a:[u32;1]=[0x100000000] return 0",
        "let a:[u64;0]=[0;0] return 0",
        "let a:[u64;65]=[0;65] return 0",
        "let a:[u64;64]=[0;64] let y=a[0] return y",
        "let a:[u64;2]=[0;2] let a=7 return a",
        "let x:u64=1 if x==1 {let a:[u64;1]=[0]} return a[0]",
    ] {
        let source = format!("fn main()->u64{{{body}}}");
        assert!(lang::compile_program(&source).is_err(), "{source}");
    }
    let (p, b) = build(
        "fn main()->u32{let a:[u32;128]=[12;128] return a[127]}",
        true,
    );
    let t = b.check(&p).unwrap().compare(&[], 20).unwrap();
    assert_eq!((t.result, t.array_checks, t.bounds_checks), (12, 128, 0));
}

#[test]
fn condition_reads_repeat_and_inner_arrays_reinitialize() {
    let src = r#"fn main(n:u32)->u32{
        var a:[u32;3]=[0,0,0]
        let stop=n&7
        while a[0]<stop {
            var b:[u32;1]=[1]
            b[0]=b[0]+1
            a[1]=a[1]+b[0]
            a[0]=a[0]+1
        }
        return a[1]
    }"#;
    for opt in [true, false] {
        let (p, b) = build(src, opt);
        let c = b.check(&p).unwrap();
        for n in 0..8 {
            let t = c.compare(&[n], 500).unwrap();
            assert_eq!(
                (t.result, t.bounds_checks, t.array_checks),
                (n * 2, 0, 3 + usize::from(n != 0))
            );
        }
    }
}

#[test]
fn cli_reports_array_checks_and_rejects_malformed_guard() {
    let report = Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .args([
            "compile",
            "examples/programs/histogram.vc",
            "--program",
            "--optimize",
            "--args",
            "0x12001123,1",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        report.status.success(),
        "{}",
        String::from_utf8_lossy(&report.stderr)
    );
    let j: serde_json::Value = serde_json::from_slice(&report.stdout).unwrap();
    assert_eq!(j["execution"]["result"], 3);
    assert_eq!(j["bounds_checks"], 17);
    assert_eq!(j["array_checks"], 4);
    let (p, mut b) = build(HIST, true);
    let guard = b
        .instructions
        .iter_mut()
        .find(|x| x.decoded.mnemonic == "jb")
        .unwrap();
    // Keep the listing and bytes in agreement, but change unsigned < to <=.
    guard.decoded.mnemonic = "jbe";
    let bytes = volcanica::x64::encode::encode(&guard.decoded)
        .unwrap()
        .bytes;
    let at = guard.offset as usize;
    b.bytes[at..at + bytes.len()].copy_from_slice(&bytes);
    assert!(
        b.check(&p)
            .err()
            .unwrap()
            .to_string()
            .contains("bounds guard")
    );
}

#[test]
fn array_storage_and_spills_are_disjoint() {
    let mut nodes = (1..=128).map(|i| format!("(x+{i})")).collect::<Vec<_>>();
    while nodes.len() > 1 {
        nodes = nodes
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| format!("({}^{})", p[0], p[1]))
            .collect();
    }
    let src = format!(
        "fn main(x:u64)->u64{{var a:[u64;2]=[x;2] let i=x&1 a[i]={} return a[i]+a[i^1]}}",
        nodes[0]
    );
    for opt in [false, true] {
        let (p, b) = build(&src, opt);
        let f = &b.functions[0];
        assert!(f.spills.slots > 0);
        assert_eq!(f.spill_offset, f.arrays[0].offset + 16);
        let c = b.check(&p).unwrap();
        for x in [0u64, 1, u64::MAX, 1 << 63] {
            let v = (1..=128).fold(0, |v, i| v ^ x.wrapping_add(i));
            assert_eq!(c.compare(&[x], 100).unwrap().result, v.wrapping_add(x));
        }
    }
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn native_array_programs_match_cpp() {
    use std::{fmt::Write, fs};
    let mut asm = String::from(".text\n");
    for (symbol, text, opt) in [
        ("hist", HIST, false),
        ("hist_opt", HIST, true),
        ("mix", MIX, false),
        ("mix_opt", MIX, true),
    ] {
        let (p, b) = build(text, opt);
        b.check(&p).unwrap().compare(&[35, 1], 200).unwrap();
        let start = b.functions.last().unwrap().start as usize;
        for (at, byte) in b.bytes.iter().enumerate() {
            if at == start {
                writeln!(asm, ".globl {symbol}\n{symbol}:").unwrap();
            }
            writeln!(asm, ".byte {byte}").unwrap();
        }
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("fixture.s"), asm).unwrap();
    fs::write(
        dir.path().join("reference.cpp"),
        include_str!("native/arrays.cpp"),
    )
    .unwrap();
    let exe = dir.path().join("arrays.exe");
    let built = Command::new("g++")
        .current_dir(dir.path())
        .args([
            "-std=c++17",
            "-O2",
            "-static",
            "fixture.s",
            "reference.cpp",
            "-o",
        ])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = Command::new(exe).current_dir(dir.path()).output().unwrap();
    assert!(
        run.status.success(),
        "{:?} {}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    println!("65536 native array return checks passed");
}
