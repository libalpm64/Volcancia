use std::process::Command;
use volcanica::{
    lang,
    object::{self, Backend},
    program,
};
const SIGNS: &str = include_str!("../examples/programs/signed.vc");
const SCAN: &str = include_str!("../examples/programs/scan.vc");
const VEC: &str = include_str!("../examples/programs/vector.vc");

fn compile(text: &str, opt: bool) -> (lang::program::Program, program::Body) {
    let p = lang::compile_program(text).unwrap();
    let c = if opt {
        program::compile_inlined
    } else {
        program::compile_with_policy
    };
    let b = c(&p, None, Default::default()).unwrap();
    (p, b)
}

#[test]
fn signed_ordering_and_branchless_selection() {
    for ty in ["i32", "i64"] {
        for op in ["<", "<=", ">", ">=", "==", "!="] {
            let (p, b) = compile(
                &format!("fn main(x:{ty},y:{ty})->{ty}{{return select(x {op} y,x,y)}}"),
                true,
            );
            assert!(
                b.instructions
                    .iter()
                    .any(|x| x.decoded.mnemonic.starts_with("cmov"))
            );
            let c = b.check(&p).unwrap();
            let raw = |x: i64| {
                if ty == "i32" {
                    x as u32 as u64
                } else {
                    x as u64
                }
            };
            for x in [-2147483648i64, -1, 0, 1, 2147483647] {
                for y in [-1, 0, 1] {
                    let take = match op {
                        "<" => x < y,
                        "<=" => x <= y,
                        ">" => x > y,
                        ">=" => x >= y,
                        "==" => x == y,
                        _ => x != y,
                    };
                    let t = c.compare(&[raw(x), raw(y)], 16).unwrap();
                    assert_eq!((t.result, t.branches), (raw(if take { x } else { y }), 0));
                }
            }
        }
    }
}

#[test]
fn signed_division_never_folds_as_unsigned() {
    for op in ["/", "%"] {
        let source = format!("fn main()->i32{{return i32(-7) {op} 2}}");
        let error = lang::compile_program(&source).expect_err("unsupported");
        assert!(format!("{error:#}").contains("signed division"));
    }
}

#[test]
fn signed_wrap_shift_cast_and_inlining() {
    let src = "fn f(x:i64)->i64{let y=x+1 return y>>2} fn main(x:i64)->i64{return f(x)}";
    for opt in [true, false] {
        let (p, b) = compile(src, opt);
        let c = b.check(&p).unwrap();
        for x in [i64::MIN, -11, -1, 0, 4, i64::MAX] {
            assert_eq!(
                c.compare(&[x as u64], 100).unwrap().result,
                (x.wrapping_add(1) >> 2) as u64
            );
        }
    }
}

#[test]
fn skipped_subscripts_never_reach_a_check() {
    for opt in [true, false] {
        let (p, b) = compile(SIGNS, opt);
        let c = b.check(&p).unwrap();
        for x in [i32::MIN, -11, -7, 0, 1, i32::MAX] {
            for i in [0u32, 1, 3, 4, u32::MAX] {
                let t = c.compare(&[x as u32 as u64, i.into()], 128).unwrap();
                let mut expected = if x < 0 { x >> 1 } else { x };
                if i < 4 && (i != 1 || x < -10) {
                    expected = expected.wrapping_add(1);
                }
                assert_eq!(t.result, expected as i64 as u64);
                assert_eq!(t.bounds_checks, usize::from(i < 4));
            }
        }
        let (p, b) = compile(
            "fn main(i:u32)->u32{let a:[u32;1]=[0] var v:u32=0 if !(i==0) || a[i]==1 {v=1} return v}",
            opt,
        );
        let c = b.check(&p).unwrap();
        assert_eq!(c.compare(&[7], 32).unwrap().bounds_checks, 0);
        assert_eq!(c.compare(&[0], 32).unwrap().result, 0);
    }
}

#[test]
fn independent_wraparound_lanes_aliases_and_scalar_tail() {
    for opt in [false, true] {
        let (p, b) = compile(VEC, opt);
        assert_eq!(
            b.instructions
                .iter()
                .filter(|x| x.decoded.mnemonic == "paddd")
                .count(),
            if opt { 2 } else { 0 }
        );
        let c = b.check(&p).unwrap();
        for i in 0u32..8 {
            let t = c.compare(&[u32::MAX as u64, 1, i as u64], 128).unwrap();
            let a = [0u32, 2, 3, 4, 0, 6, 7, 8][i as usize];
            let w = [!3u32, 4, 6, 11][(i & 3) as usize];
            assert_eq!(t.result, a.wrapping_add(w) as u64);
        }
        let (p, b) = compile(
            "fn main(x:u64)->u64{var a:u64x2=[x,7] let b:u64x2=[1,11] a=a+b return a[0]^a[1]}",
            opt,
        );
        assert_eq!(
            b.check(&p)
                .unwrap()
                .compare(&[u64::MAX], 50)
                .unwrap()
                .result,
            18
        );
    }
    assert!(
        lang::compile_program("fn main()->u64{var x:u64x2=[0;2] let y:u32x4=[0;4] x=x+y return 0}")
            .is_err()
    );
}

#[test]
fn tuned_loop_hints_and_guarded_preheader() {
    let (p, b) = compile(SCAN, true);
    let c = b.check(&p).unwrap();
    let mut profile = lang::program::Profile::default();
    for n in 0..16 {
        profile.record(&p.run(&[7, n], 512).unwrap());
        c.compare(&[7, n], 512).unwrap();
    }
    let (src, t) = p.tuned_source("scan_test", &profile, true).unwrap();
    assert_eq!(
        (t.loops_unrolled, t.invariants_hoisted, t.multiplies_reduced),
        (1, 1, 1)
    );
    assert_eq!((t.hinted_branches, t.prefetch_sites), (1, 4));
    assert!(
        src.contains("__builtin_expect_with_probability") && src.contains("__builtin_prefetch")
    );
}

#[test]
fn export_preserves_bytes_and_refuses_existing_paths() {
    let dir = tempfile::tempdir().unwrap();
    let dst = dir.path().join("result.obj");
    let (p, b) = compile(SCAN, true);
    let r = object::export(&p, &b, Backend::Checked, "test_kernel", &dst).unwrap();
    let data = std::fs::read(&dst).unwrap();
    assert_eq!(volcanica::sha256(&data), r.sha256);
    assert!(data.windows(b.bytes.len()).any(|w| w == b.bytes));
    assert!(data.windows(6).any(|w| w == b".pdata"));
    assert!(object::export(&p, &b, Backend::Checked, "other", &dst).is_err());
    assert_eq!(data, std::fs::read(dst).unwrap());
}

#[test]
fn cli_negative_tuple_and_estimated_work() {
    let output = Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .args([
            "compile",
            "examples/programs/signed.vc",
            "--program",
            "--inline",
            "--args",
            "-7,4",
            "--cost",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let j: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(j["execution"]["signed_result"], -4);
    assert!(j["listing_cost"]["instructions"].as_u64().unwrap() > 0);
}
