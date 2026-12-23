//! Original source visits and emitted control flow must agree even after
//! calls, nested branches and fixed-trip loops disappear.
use std::process::Command;
use volcanica::{
    lang::{self, program::InlineSkip},
    program::{self, Decision},
};

const DISPATCH: &str = include_str!("../examples/programs/dispatch.vc");
const CHECKOUT: &str = include_str!("../examples/programs/checkout.vc");
const NESTED: &str = r#"
fn combine(x:u32,y:u32)->u32{return (x*13) - y}
fn wrapper(x:u32,y:u32)->u32{
    let a=combine(y,x)
    let b=combine(x,x)
    return a+b
}
fn main(x:u32,y:u32)->u64 {
    let first=wrapper(x,y)
    let second=wrapper(x,y)
    return u64(first) + u64(second)
}"#;

fn build(text: &str) -> (lang::program::Program, program::Body) {
    let source = lang::compile_program(text).unwrap();
    let result = program::compile_inlined(&source, None, Default::default()).unwrap();
    (source, result)
}

#[test]
fn constant_result_selects_path_and_unrolls_a_loop() {
    let (p, b) = build(DISPATCH);
    let main = b.functions.last().unwrap();
    assert_eq!(
        (main.call_sites, main.shadow_bytes, main.inline_sites.len()),
        (0, 0, 3)
    );
    assert!(
        b.instructions
            .iter()
            .filter(|x| x.offset >= main.start)
            .all(|x| !matches!(
                x.decoded.flow,
                volcanica::x64::Flow::Conditional
                    | volcanica::x64::Flow::Jump
                    | volcanica::x64::Flow::Call
            ))
    );
    let c = b.check(&p).unwrap();
    for x in [0, 1, 5, 1 << 63, u64::MAX] {
        let t = c.compare(&[x], 100).unwrap();
        assert_eq!(
            (
                t.calls,
                t.branches,
                t.inlined_calls,
                t.folded_branches,
                t.unrolled_iterations
            ),
            (0, 0, 3, 5, 3)
        );
        assert_eq!(
            t.result,
            x.wrapping_add(7).wrapping_mul(27).wrapping_add(13)
        );
    }
    assert_eq!(b.bytes, build(DISPATCH).1.bytes);
}

#[test]
fn repeated_nested_calls_compose_and_reuse_without_argument_aliasing() {
    let (p, b) = build(NESTED);
    let main = b.functions.last().unwrap();
    assert_eq!(main.optimization.as_ref().unwrap().expressions_reused, 1);
    let c = b.check(&p).unwrap();
    for x in [0, 1, 1 << 31, u32::MAX] {
        for y in [0, 11, u32::MAX] {
            let t = c.compare(&[x.into(), y.into()], 50).unwrap();
            let expected = y.wrapping_mul(13).wrapping_add(x.wrapping_mul(11));
            assert_eq!(t.result, u64::from(expected) * 2);
            assert_eq!((t.calls, t.inlined_calls), (0, 6));
        }
    }
}

#[test]
fn runtime_control_and_partial_inlining_keep_real_calls() {
    let (p, b) = build(
        r#"
        fn step(a:u64)->u64{return a*3}
        fn choose(a:u64,mode:u32)->u64{
            var y=a
            if mode==1 { y=step(a) }
            return y
        }
        fn main(a:u64,mode:u32)->u64{
            let left=choose(a,1)
            let right=choose(a,mode)
            return left+right
        }"#,
    );
    let f = b.functions.last().unwrap();
    assert_eq!((f.call_sites, f.shadow_bytes), (1, 32));
    assert_eq!(
        f.inline_sites[1].decision,
        Decision::Kept(InlineSkip::DynamicBranch)
    );
    let c = b.check(&p).unwrap();
    for m in [0, 1, 2] {
        let t = c.compare(&[10, m], 100).unwrap();
        assert_eq!(t.result, if m == 1 { 60 } else { 40 });
        assert_eq!(
            (t.calls, t.branches, t.inlined_calls, t.folded_branches),
            (1, 1, 2 + usize::from(m == 1), 1)
        );
    }
}

#[test]
fn limits_and_observable_memory_retain_the_original_call() {
    for (count, expanded) in [(0, true), (8, true), (9, false)] {
        let text = DISPATCH.replace("adjusted, 3", &format!("adjusted, {count}"));
        let (p, b) = build(&text);
        let t = b.check(&p).unwrap().compare(&[10], 150).unwrap();
        assert_eq!(t.calls, usize::from(!expanded));
        assert_eq!(t.unrolled_iterations, if expanded { count } else { 0 });
        if !expanded {
            assert_eq!(
                b.functions.last().unwrap().inline_sites[2].decision,
                Decision::Kept(InlineSkip::LoopLimit)
            );
        }
    }
    let (p, b) = build(
        "fn read(i:u64)->u64{let a:[u64;2]=[3,5] return a[i]} fn main(i:u64)->u64{return read(i)}",
    );
    assert_eq!(
        b.functions[1].inline_sites[0].decision,
        Decision::Kept(InlineSkip::ArrayAccess)
    );
    let c = b.check(&p).unwrap();
    let t = c.compare(&[1], 50).unwrap();
    assert_eq!((t.calls, t.bounds_checks, t.result), (1, 1, 5));
    assert!(c.compare(&[2], 50).is_err());
}

#[test]
fn repeated_runtime_visits_and_modified_source_maps() {
    let (p, mut b) = build(CHECKOUT);
    let c = b.check(&p).unwrap();
    for n in 0..16 {
        let t = c.compare(&[n, 100, 6], 500).unwrap();
        assert_eq!(
            (t.calls, t.inlined_calls, t.branches),
            (0, n as usize / 2, 2 * n as usize + 1)
        );
    }
    let Decision::Inlined(ref mut trace) = b.functions[1].inline_sites[0].decision else {
        panic!()
    };
    trace.visits.clear();
    assert!(b.check(&p).is_err());
}

#[test]
fn varying_loop_argument_is_not_specialized_from_the_first_iteration() {
    let (p, b) = build(
        r#"
        fn choose(x:u32)->u32{var y:u32=3 if x==0 {y=7} return y}
        fn main(n:u32)->u32{
            let stop=n&7
            var sum:u32=0
            var i:u32=0
            while i<stop { let delta=choose(i) sum=sum+delta i=i+1 }
            return sum
        }"#,
    );
    let c = b.check(&p).unwrap();
    for n in 0..8 {
        let t = c.compare(&[n], 100).unwrap();
        assert_eq!(t.result, if n == 0 { 0 } else { 4 + 3 * n });
        assert_eq!(t.calls, n as usize);
    }
}

#[test]
fn cli_separates_physical_and_specialized_events() {
    let out = Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .args([
            "compile",
            "examples/programs/dispatch.vc",
            "--program",
            "--inline",
            "--pass",
            "examples/passes/cleanup.vc",
            "--args",
            "5",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let j: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(j["call_checks"], 0);
    assert_eq!(j["inlined_calls"], 3);
    assert_eq!(j["folded_branches"], 5);
    assert_eq!(j["execution"]["result"], 337);
    assert_eq!(
        j["body"]["functions"][3]["inline_sites"][2]["inlined"]["loop_iterations"],
        3
    );
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn native_specialized_bodies_match_cpp() {
    use std::{fmt::Write, fs};
    let mut asm = String::from(".text\n");
    for (symbol, src) in [
        ("dispatch", DISPATCH),
        ("nested", NESTED),
        ("checkout", CHECKOUT),
    ] {
        let (p, b) = build(src);
        b.check(&p).unwrap();
        let main = b.functions.last().unwrap();
        assert_eq!(main.call_sites, 0);
        writeln!(asm, ".globl {symbol}\n{symbol}:").unwrap();
        for byte in &b.bytes[main.start as usize..main.end as usize] {
            writeln!(asm, ".byte {byte}").unwrap();
        }
    }
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("fixture.s"), asm).unwrap();
    fs::write(
        dir.path().join("reference.cpp"),
        include_str!("native/inline.cpp"),
    )
    .unwrap();
    let exe = dir.path().join("inline.exe");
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
    println!("49152 native inline return checks passed");
}
