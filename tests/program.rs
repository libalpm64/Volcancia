use std::process::Command;
use volcanica::{lang, program};

const CHECKOUT: &str = include_str!("../examples/programs/checkout.vc");
const RULES: &str = include_str!("../examples/passes/cleanup.vc");

fn pair(script: &str) -> (lang::program::Program, program::Body) {
    let p = lang::compile_program(script).unwrap();
    let rules = lang::compile_pass(RULES).unwrap();
    let body = program::compile(&p, Some(&rules)).unwrap();
    (p, body)
}

#[test]
fn checked_loop_with_both_arms_and_live_values_across_calls() {
    let (source, body) = pair(CHECKOUT);
    let main = &body.functions[1];
    assert_eq!(main.shadow_bytes, 32);
    assert_eq!(main.frame_bytes % 16, 8);
    assert_eq!(main.call_sites, 1);
    for slot in &main.slots {
        assert!(slot.offset >= 32 && slot.offset + 8 <= main.frame_bytes);
    }
    let checked = body.check(&source).unwrap();
    assert!(checked.function().blocks.len() > 3);
    for n in 0..32u64 {
        for price in [0, 1, 7, 100, u64::MAX] {
            let end = checked.compare(&[n, price, 6], 1000).unwrap();
            let count = n % 16;
            let expected = 6u64
                .wrapping_add(count.wrapping_mul(price))
                .wrapping_sub((count / 2).wrapping_mul(price / 4));
            assert_eq!(end.result, expected);
            assert_eq!(end.calls, (count / 2) as usize);
            assert_eq!(end.branches, 2 * count as usize + 1);
            assert!(end.stores > 0);
        }
    }
    assert!(checked.compare(&[1 << 32, 0, 0], 1000).is_err());
    assert!(checked.compare(&[1, 1], 1000).is_err());
}

#[test]
fn nested_calls_with_permuted_arguments_and_inner_loop() {
    let (p, b) = pair(
        r#"
        fn mix(x:u64,y:u64,z:u64,w:u64)->u64{
            var n:u64=2
            var sum = x
            while n != 0 {
                sum = sum + y
                n = n - 1
            }
            return sum + 3*z + 4*w
        }
        fn wrapper(a:u64,b:u64,c:u64,d:u64)->u64{
            let tmp=mix(d,c,b,a)
            return tmp + a
        }
        fn main(a:u64,b:u64,c:u64,d:u64)->u64{
            let prior = a + d
            let x=wrapper(a,b,c,d)
            let y=mix(2,3,4,5)
            return x + y + prior
        }
    "#,
    );
    let end = b.check(&p).unwrap().compare(&[1, 2, 3, 4], 100).unwrap();
    assert_eq!(end.calls, 3);
    assert_eq!(end.branches, 6);
    assert_eq!(end.result, 66);
}

#[test]
fn all_unsigned_comparisons_and_wide_values() {
    for op in ["==", "!=", "<", "<=", ">", ">="] {
        let (p, b) = pair(&format!(
            "fn main(x:u64,y:u64)->u64{{ var out:u64 = 0 if x {op} y {{out=1}} return out }}"
        ));
        let c = b.check(&p).unwrap();
        for x in [0, u64::MAX, 1 << 63] {
            for y in [0, 7, u64::MAX] {
                let expected = match op {
                    "==" => x == y,
                    "!=" => x != y,
                    "<" => x < y,
                    "<=" => x <= y,
                    ">" => x > y,
                    _ => x >= y,
                };
                assert_eq!(c.compare(&[x, y], 100).unwrap().result, u64::from(expected));
            }
        }
    }
}

#[test]
fn large_frame_slot_offsets_and_renumbered_arguments() {
    let mut script = "fn main(a:u64,b:u64)->u64 {".to_owned();
    for i in 0..22 {
        script.push_str(&format!("let t{i} = a + {i} "));
    }
    script.push_str("return (a ^ a) + (0 + b) + t21 }");
    let (p, b) = pair(&script);
    assert!(b.functions[0].frame_bytes > 128);
    assert!(b.functions[0].rule_matches > 0);
    assert_eq!(
        b.check(&p).unwrap().compare(&[3, 10], 100).unwrap().result,
        34
    );
}

#[test]
fn bad_programs_and_unbounded_loops_fail_closed() {
    for script in [
        "fn main(a:u64)->u32 {return a}",
        "fn main(a:u64)->u64 {a=1 return a}",
        "fn main(a:u64)->u64 {let x=a x=2 return x}",
        "fn main(a:u64)->u64 {if a>0 {let x=a} return x}",
        "fn main(a:u64)->u64 {return main(a)}",
        "fn main(a:u64)->u64 {if a==1 {return a} return 0}",
        "fn f(a:u32)->u32{return a} fn main(x:u64)->u32{return f(x)}",
        "fn f(a:u32)->u32{return a} fn main(x:u32)->u32{return f(x+1)}",
        "fn main()->u32 {return 0x100000000}",
    ] {
        assert!(lang::compile_program(script).is_err(), "{script}");
    }
    let (p, b) = pair("fn main(x:u32)->u32 {while x==1 {} return x}");
    assert!(
        b.check(&p)
            .unwrap()
            .compare(&[1], 50)
            .unwrap_err()
            .to_string()
            .contains("budget")
    );
}

#[test]
fn altered_streams_are_rejected() {
    let (p, mut body) = pair(CHECKOUT);
    body.bytes[0] ^= 1;
    assert!(body.check(&p).is_err());
}

#[test]
fn cli_program_mode_and_explicit_inputs() {
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_volcanica"))
            .args([
                "compile",
                "examples/programs/checkout.vc",
                "--program",
                "--pass",
                "examples/passes/cleanup.vc",
                "--args",
                "5,0x64,6",
                "--json",
            ])
            .output()
            .unwrap()
    };
    let output = run();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(run().stdout, output.stdout);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["execution"]["result"], 456);
    assert_eq!(report["execution"]["calls"], 2);
    assert_eq!(report["execution"]["branches"], 11);
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn fixed_native_procedures_agree_with_cpp() {
    use std::{fmt::Write, fs};
    // Only this built-in test program is linked. No user script or image.
    let (source, body) = pair(
        r#"
        fn amount(p:u64,q:u64,r:u64,s:u64)->u64{
            return p + (q >> 2) + r - s
        }
        fn cost(price:u64,i:u64,fee:u64)->u64{
            let value=amount(price,fee,i,3)
            return value + price
        }
        fn main(n:u32,price:u64,fee:u64)->u64{
            var sum=fee
            let count=n & 15
            var i:u64=0
            let stop=u64(count)
            while i < stop {
                let odd=i & 1
                if odd == 0 {
                    let value=cost(price,i,fee)
                    sum=sum+value
                } else {
                    sum=sum+price
                }
                i=i+1
            }
            return sum
        }
    "#,
    );
    let checked = body.check(&source).unwrap();
    checked.compare(&[15, 100, 6], 1000).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let rules = lang::compile_pass(RULES).unwrap();
    let optimized = program::compile_optimized(&source, Some(&rules), Default::default()).unwrap();
    let repeat = lang::compile_program(include_str!("../examples/programs/reuse.vc")).unwrap();
    let reused = program::compile_optimized(&repeat, None, Default::default()).unwrap();
    let mut asm = String::from(".text\n");
    for (symbol, listing) in [
        ("fixture", &body),
        ("optimized", &optimized),
        ("reused", &reused),
    ] {
        writeln!(asm, ".globl {symbol}").unwrap();
        let start = listing.functions.last().unwrap().start as usize;
        for (offset, byte) in listing.bytes.iter().enumerate() {
            if offset == start {
                writeln!(asm, "{symbol}:").unwrap();
            }
            writeln!(asm, ".byte {byte}").unwrap();
        }
    }
    fs::write(temp.path().join("fixture.s"), asm).unwrap();
    fs::write(
        temp.path().join("oracle.cpp"),
        include_str!("native/program.cpp"),
    )
    .unwrap();
    let exe = temp.path().join("oracle.exe");
    let built = Command::new("g++")
        .current_dir(temp.path())
        .args([
            "-std=c++17",
            "-O2",
            "-static",
            "oracle.cpp",
            "fixture.s",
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
    let out = Command::new(exe).current_dir(temp.path()).output().unwrap();
    assert!(
        out.status.success(),
        "native check failed {:?} {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    println!("16384 native procedure return checks passed");
    println!("32768 optimized native procedure return checks passed");
}

#[test]
fn equal_returns_and_counts_cannot_hide_the_wrong_arm() {
    let (source, body) = pair("fn main(x:u32)->u32 {var n:u32=0 if x == 0 {n=0} return n}");
    let other = lang::compile_program("fn main(x:u32)->u32 {var n:u32=0 if x != 0 {n=0} return n}")
        .unwrap();
    assert_eq!(
        source.run(&[0], 10).unwrap().result,
        other.run(&[0], 10).unwrap().result
    );
    let error = body.check(&other).unwrap().compare(&[0], 10).unwrap_err();
    assert!(error.to_string().contains("statement visits changed"));
}

#[test]
fn constant_leaf_and_call_return_restore_stack() {
    let (source, body) = pair("fn answer()->u64{return 42} fn main()->u64{return answer()}");
    assert_eq!(body.functions[0].frame_bytes, 0);
    assert_eq!(body.functions[1].frame_bytes, 40);
    assert_eq!(
        body.check(&source).unwrap().compare(&[], 8).unwrap().result,
        42
    );
}

#[test]
fn rule_can_remove_a_parameter_without_shifting_the_other_argument() {
    let (source, body) = pair("fn main(x:u32,y:u32)->u32{return (x ^ x) + y}");
    assert_eq!(body.functions[0].rule_matches, 1);
    assert_eq!(
        body.check(&source)
            .unwrap()
            .compare(&[1, 19], 8)
            .unwrap()
            .result,
        19
    );
}
