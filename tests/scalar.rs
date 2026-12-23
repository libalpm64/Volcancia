//! Fixed arithmetic fixtures. The CLI and SDK never run input scripts natively.
use serde_json::json;
use std::collections::BTreeMap;
use volcanica::{
    codegen::scalar,
    ir::{self, Location, Type},
    lang,
};

const EXAMPLE: &str = include_str!("../examples/queries/scalar.vc");
const PASS: &str = include_str!("../examples/passes/cleanup.vc");
const WORD: &str = include_str!("../examples/queries/word_sum.vc");

fn check(script: &str, name: Option<&str>, rules: Option<&str>) -> scalar::Body {
    let formula = lang::compile_formula(script).unwrap();
    let lowered = formula.lower_scalar(name).unwrap();
    let function = if let Some(rules) = rules {
        lang::compile_pass(rules)
            .unwrap()
            .apply(&lowered.function)
            .unwrap()
            .0
    } else {
        lowered.function.clone()
    };
    let body = scalar::compile(&function).unwrap();
    let roundtrip = body.relift().unwrap();
    assert!(body.allocation.peak_gpr <= 7);
    assert_eq!(body.instructions.last().unwrap().decoded.mnemonic, "ret");
    let mut seed = 0xbad5eed5cafe1234u64;
    for trial in 0..128 {
        let mut args = BTreeMap::new();
        let mut regs = BTreeMap::new();
        for (i, p) in lowered.arguments.iter().enumerate() {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let n = match trial {
                0 => 0,
                1 => u64::MAX,
                2 => 1 << 63,
                3 => 1 << 31,
                4 => i as u64,
                _ => seed,
            };
            regs.insert(p.register, n);
            let value = if p.ty == lang::Type::U32 {
                n & 0xffffffff
            } else {
                n
            };
            args.insert(p.name.clone(), json!(value));
        }
        let expected = formula
            .evaluate_output(&lowered.output, &args)
            .unwrap()
            .as_u64()
            .unwrap();
        for f in [&lowered.function, &function, &roundtrip] {
            let end = f.run(&regs, 100000).unwrap();
            assert_eq!((end.loads, end.stores), (0, 0));
            assert_eq!(
                end.outputs[&Location::Rax].concrete(Type::I64),
                Some(expected),
                "{script} {args:?}"
            );
        }
    }
    body
}

#[test]
fn codegen_consumes_optimized_ssa_without_instruction_hints() {
    let plain = check(EXAMPLE, Some("total"), None);
    let optimized = check(EXAMPLE, Some("total"), Some(PASS));
    assert!(optimized.bytes.len() < plain.bytes.len());
    check(EXAMPLE, Some("half"), Some(PASS));
    let original = check(WORD, Some("original"), None);
    let reduced = check(WORD, Some("reduced"), None);
    assert!(reduced.instructions.len() < original.instructions.len());
    assert_eq!(
        reduced
            .instructions
            .iter()
            .map(|i| i.decoded.mnemonic)
            .collect::<Vec<_>>(),
        ["mov", "add", "ret"]
    );
    let mut f = lang::compile_formula(EXAMPLE)
        .unwrap()
        .lower_scalar(Some("total"))
        .unwrap()
        .function;
    for block in f.blocks.values_mut() {
        for d in &mut block.definitions {
            d.rva = 0;
        }
    }
    assert_eq!(scalar::compile(&f).unwrap().bytes, plain.bytes);
}

#[test]
fn widths_constants_aliases_and_destructive_uses() {
    for ty in ["u32", "u64"] {
        for expr in [
            "x",
            "~x",
            "-x",
            "x-x",
            "x*7",
            "x*0xffffffff",
            "x*0x80000000",
            "x * y",
            "x+127",
            "x+128",
            "x - 0xffffffff",
            "x & 255",
            "x | 0x80000000",
            "x ^ 0xffffffff",
            "(x >> 0) | (y << 1)",
            "(x << 31) ^ (y >> 31)",
            "(x + y) * (x - y)",
            "(x - y) - (x + y)",
            "(x-y) ^ (y - (x*y))",
            "(x * 999) ^ (x+1)",
        ] {
            check(
                &format!(
                    r#"let x=symbolic<{ty}>("x") let y=symbolic<{ty}>("y") emit {{ z:{expr} }}"#
                ),
                None,
                None,
            );
        }
    }
    for expr in [
        "u32(x)",
        "u64(u32(x))",
        "(x >> 63) + (x << 63)",
        "x + 0xffffffffffffffff",
        "x * 0xffffffff80000000",
        "x ^ 0x12345678abcdef99",
        "u64(u32(x)) + x",
        "u64(13)",
        "0xffffffffffffffff",
    ] {
        check(
            &format!(r#"let x=symbolic<u64>("x") emit {{ z:{expr} }}"#),
            None,
            None,
        );
    }
}

#[test]
fn rejects_unmodeled_operations_and_effects() {
    for text in [
        r#"let x=symbolic<u64>("x") emit { a:x/2 }"#,
        r#"let x=symbolic<u64>("x") emit { a:x>>x }"#,
        r#"let x=symbolic<u32>("x") emit { a:x<<32 }"#,
        r#"let x=symbolic<i32>("x") emit { a:x }"#,
        r#"let x=symbolic<u64>("x") emit { a:x,b:x }"#,
        r#"let a=symbolic<u64>("a") let b=symbolic<u64>("b") let c=symbolic<u64>("c")
        let d=symbolic<u64>("d") let e=symbolic<u64>("e") emit { a:a+b+c+d+e }"#,
    ] {
        assert!(
            lang::compile_formula(text)
                .unwrap()
                .lower_scalar(None)
                .is_err(),
            "{text}"
        );
    }
    let mut f = lang::compile_formula(EXAMPLE)
        .unwrap()
        .lower_scalar(Some("total"))
        .unwrap()
        .function;
    let value = ir::Value(f.value_count() as u32);
    f.blocks
        .get_mut(&0)
        .unwrap()
        .definitions
        .push(ir::Definition {
            value,
            ty: Type::I1,
            rva: 0,
            op: ir::Op::LFence,
        });
    f.verify().unwrap();
    assert!(
        scalar::compile(&f)
            .unwrap_err()
            .to_string()
            .contains("memory effects")
    );
}

#[test]
fn bounded_register_pressure_fails_without_spilling() {
    let inputs = r#"let a=symbolic<u64>("a") let b=symbolic<u64>("b") let c=symbolic<u64>("c") let d=symbolic<u64>("d")"#;
    let ok = format!("{inputs} emit {{ x: (a+b) + ((b+c) + ((c+d) + ((a+b)+(c+d)))) }}");
    let body = check(&ok, None, None);
    assert_eq!(body.allocation.peak_gpr, 7);
    let over =
        format!("{inputs} emit {{ x: (a+b) + ((b+c) + ((c+d) + ((d+a) + ((a+b)+(c+d))))) }}");
    let retry = check(&over, None, None);
    assert!(retry.allocation.rescheduled);
    assert!(retry.allocation.peak_gpr <= 7);
    // A balanced tree with 128 distinct leaves needs at least eight
    // registers without spills or recomputation under either schedule.
    let mut layer: Vec<_> = (1..=128).map(|i| format!("(a + {i})")).collect();
    while layer.len() > 1 {
        layer = layer
            .as_chunks::<2>()
            .0
            .iter()
            .map(|v| format!("({} ^ {})", v[0], v[1]))
            .collect();
    }
    let over = format!("{inputs} emit {{ x: {} }}", layer[0]);
    let f = lang::compile_formula(&over)
        .unwrap()
        .lower_scalar(None)
        .unwrap()
        .function;
    let err = scalar::compile(&f).unwrap_err();
    assert_eq!(
        err.downcast_ref::<scalar::SpillRequired>()
            .unwrap()
            .live
            .len(),
        7
    );
}

#[test]
fn shared_inputs_can_require_a_non_tree_schedule() {
    let source = r#"
        let a = symbolic<u64>("a")
        let b = symbolic<u64>("b")
        let c = symbolic<u64>("c")
        let d = symbolic<u64>("d")
        let v = (a+b) * (c ^ d)
        let x = (v + (a & 0x7fffffff)) - 7
        let y = ~(d ^ c) - (~d | (b >> 31))
        let z = -(b - 7) - ((d * a) & (c * a))
        let w = ((c | a) & (a + a)) & 0x80
        emit { result: ((x | y) >> 63) | ((z - w) >> 1) }
    "#;
    let body = check(source, None, Some(PASS));
    assert!((1..=4096).contains(&body.allocation.searched_states));
    assert!(body.allocation.rescheduled);
}

#[test]
fn standalone_cli_reports_pass_allocations_and_deterministic_checks() {
    use std::process::Command;
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_volcanica"))
            .args([
                "compile",
                "examples/queries/scalar.vc",
                "--output",
                "total",
                "--pass",
                "examples/passes/cleanup.vc",
                "--trials",
                "128",
                "--json",
            ])
            .output()
            .unwrap()
    };
    let result = run();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, run().stdout);
    let report: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(report["return_comparisons"], 128);
    assert_eq!(report["pass"]["counts"]["zero_offset"], 1);
    assert_eq!(report["body"]["allocation"]["peak_gpr"], 3);
    assert_eq!(report["arguments"][2]["register"], "r8");
}

#[test]
fn selected_output_and_corruption_checks() {
    let mut body = check(
        r#"let x=symbolic<u64>("x") emit { good:x + 1, unused:1/0 }"#,
        Some("good"),
        None,
    );
    body.bytes[0] ^= 1;
    assert!(body.relift().is_err());
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn native_fixed_arithmetic_matches_independent_cpp() {
    use std::{fmt::Write, fs, process::Command};
    // Only these four fixed, test-owned arithmetic bodies enter the linker.
    let temp = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    for (name, script, field) in [
        ("bill", EXAMPLE, "total"),
        ("half_bill", EXAMPLE, "half"),
        ("word_sum", WORD, "reduced"),
        (
            "scale",
            r#"let x=symbolic<u64>("x") let y=symbolic<u64>("y")
            let z=symbolic<u64>("z") let t=symbolic<u64>("t")
            emit { result: ((x - y) * 0xffffffff80000000) + ((z + t) >> 17) }"#,
            "result",
        ),
    ] {
        let f = lang::compile_formula(script)
            .unwrap()
            .lower_scalar(Some(field))
            .unwrap()
            .function;
        let (after, _) = lang::compile_pass(PASS).unwrap().apply(&f).unwrap();
        let body = scalar::compile(&after).unwrap();
        body.relift().unwrap();
        writeln!(asm, ".globl {name}\n{name}:").unwrap();
        for byte in body.bytes {
            writeln!(asm, ".byte {byte}").unwrap();
        }
    }
    fs::write(temp.path().join("scalar.s"), asm).unwrap();
    fs::write(
        temp.path().join("oracle.cpp"),
        include_str!("native/scalar.cpp"),
    )
    .unwrap();
    let exe = temp.path().join("oracle.exe");
    let compile = Command::new("g++")
        .current_dir(temp.path())
        .args([
            "-std=c++17",
            "-O2",
            "-static",
            "oracle.cpp",
            "scalar.s",
            "-o",
        ])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        compile.status.success(),
        "{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let run = Command::new(exe).current_dir(temp.path()).output().unwrap();
    assert!(
        run.status.success(),
        "oracle failed {:?} {}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    println!("65536 scalar native return checks passed");
}
