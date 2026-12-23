use std::process::Command;
use volcanica::{lang, program};

const REUSE: &str = include_str!("../examples/programs/reuse.vc");
const CHECKOUT: &str = include_str!("../examples/programs/checkout.vc");

fn build(text: &str) -> (lang::program::Program, program::Body) {
    let source = lang::compile_program(text).unwrap();
    let body = program::compile_optimized(&source, None, Default::default()).unwrap();
    (source, body)
}

#[test]
fn same_values_on_both_arms_and_invariant_in_loop() {
    let (p, opt) = build(REUSE);
    let plain = program::compile(&p, None).unwrap();
    let stats = opt.functions[0].optimization.as_ref().unwrap();
    assert_eq!(stats.constant_inputs, 1);
    assert_eq!(stats.expressions_reused, 1);
    assert!(stats.stores_removed > 0 && stats.loads_removed > 0);
    assert!(opt.bytes.len() < plain.bytes.len());
    assert_eq!(opt.bytes, build(REUSE).1.bytes);
    let checked = opt.check(&p).unwrap();
    for i in 0..32 {
        for x in [0, 1, 100, 1 << 63, u64::MAX] {
            let result = checked.compare(&[i, x, 6], 1000).unwrap();
            let expected = x
                .wrapping_add(6)
                .wrapping_mul(3 * (1 + i % 16))
                .wrapping_add(x.wrapping_mul(5));
            assert_eq!(result.result, expected);
        }
    }
}

#[test]
fn disagreements_kill_both_kinds_of_fact() {
    let (p, b) = build(
        r#"
        fn main(n:u32,a:u64)->u64{
            var x=a
            let before=x*7
            var k:u64=1
            if n==0 { x=x+1 k=3 } else { k=4 }
            let after=x*7
            return before+after+k
        }"#,
    );
    let stats = b.functions[0].optimization.as_ref().unwrap();
    assert_eq!((stats.expressions_reused, stats.constant_inputs), (0, 0));
    let c = b.check(&p).unwrap();
    for n in [0, 1, u32::MAX as u64] {
        for a in [1, u64::MAX] {
            c.compare(&[n, a], 100).unwrap();
        }
    }
}

#[test]
fn back_edges_and_calls_invalidate_dependent_values() {
    let (p, b) = build(
        r#"
        fn next(x:u32)->u32{return x*3+1}
        fn main(n:u32,a:u32)->u32{
            var x=a
            var i:u32=0
            let count=n&7
            var sum=x+1
            while i<count {
                let old=x+1
                x=next(x)
                let new=x+1
                sum=sum+old+new
                i=i+1
            }
            return sum+x+i
        }"#,
    );
    let stats = b.functions[1].optimization.as_ref().unwrap();
    assert_eq!(stats.expressions_reused, 0);
    let c = b.check(&p).unwrap();
    for n in 0..16 {
        let trial = c.compare(&[n, u64::from(u32::MAX)], 100).unwrap();
        assert_eq!(trial.calls, (n % 8) as usize);
    }
}

#[test]
fn dead_stores_preserve_control_counts_and_final_entry_slots() {
    let (p, b) = build(
        r#"
        fn add(a:u64)->u64 {
            var scratch=a+17
            scratch=a+1
            if a==0 { scratch=a+100 }
            return a+5
        }
        fn main(a:u64)->u64 {
            var z=a+13
            z=add(a)
            let unused=a*7
            return z
        }"#,
    );
    for f in &b.functions {
        assert!(f.optimization.as_ref().unwrap().stores_removed > 0);
        assert!(f.statements.windows(2).any(|p| p[0] == p[1]));
    }
    let c = b.check(&p).unwrap();
    for a in [0, 1, 55, u64::MAX] {
        let t = c.compare(&[a], 100).unwrap();
        assert_eq!((t.calls, t.branches, t.local_checks), (1, 1, 3));
    }
}

#[test]
fn remapped_branch_targets_and_cli_report() {
    let (p, b) = build(CHECKOUT);
    let plain = program::compile(&p, None).unwrap();
    let t = b.check(&p).unwrap().compare(&[5, 100, 6], 100).unwrap();
    let original = plain.check(&p).unwrap().compare(&[5, 100, 6], 100).unwrap();
    assert_eq!(
        (t.result, t.calls, t.branches, t.local_checks),
        (456, 2, 11, 8)
    );
    assert!(t.loads < original.loads && t.stores < original.stores);
    let run = Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .args([
            "compile",
            "examples/programs/checkout.vc",
            "--program",
            "--optimize",
            "--args",
            "5,100,6",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(run.status.success());
    let j: serde_json::Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(j["execution"]["result"], 456);
    assert!(
        j["body"]["functions"][1]["optimization"]["loads_to_moves"]
            .as_u64()
            .unwrap()
            > 0
    );
}

#[test]
fn optimized_visits_still_distinguish_same_result_on_wrong_arm() {
    let (source, mut b) = build("fn main(x:u32)->u32{var y:u32=0 if x==0 { y=0 } return y}");
    let other =
        lang::compile_program("fn main(x:u32)->u32{var y:u32=0 if x!=0 { y=0 } return y}").unwrap();
    let error = b.check(&other).unwrap().compare(&[0], 10).unwrap_err();
    assert!(error.to_string().contains("statement visits changed"));
    // The assignment in the arm cannot share the return's counter.
    b.functions[0].statements[2] = b.functions[0].statements[3];
    assert!(b.check(&source).is_err());
}

#[test]
fn nested_loops_and_highest_slot_on_both_paths() {
    let mut script = "fn main(x:u64,n:u32)->u64{".to_owned();
    for i in 0..57 {
        script.push_str(&format!("let t{i}=x+{i} "));
    }
    script.push_str(
        r#"
        var i:u32=0
        let limit=n&3
        var total=x
        while i<limit {
            var j:u32=0
            while j<i {
                let last=x+56
                if j==0 { total=total+last } else { total=total-last }
                j=j+1
            }
            i=i+1
        }
        return total
    }"#,
    );
    let (p, b) = build(&script);
    assert_eq!(b.functions[0].slots.len(), 64);
    let c = b.check(&p).unwrap();
    for n in 0..4 {
        let t = c.compare(&[u64::MAX, n], 200).unwrap();
        assert_eq!(t.result, if n < 2 { u64::MAX } else { 54 });
    }
}
