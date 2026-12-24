use std::process::Command;
use volcanica::{lang, program};

const COPY: &str = include_str!("../examples/programs/custom_copy.vc");
const SUM: &str = include_str!("../examples/programs/copy_and_hash.vc");

#[test]
fn query_wraps_and_enforces_widths() {
    let q = lang::compile_formula(include_str!("../examples/queries/word_sum_indent.vc")).unwrap();
    let b = std::collections::BTreeMap::from([
        ("a".into(), u32::MAX.into()),
        ("b".into(), 2u32.into()),
    ]);
    assert_eq!(q.evaluate_output("word_sum", &b).unwrap(), 1);
    assert!(lang::compile_formula("query a(x: u8) -> u8:\n    return x + 256").is_err());
    assert!(lang::compile_formula("query a(x: u16) -> u8:\n    return zext(x, u8)").is_err());
}

#[test]
fn loop_captures_the_bound_and_branch_chains_are_scoped() {
    let text = r#"
def run(x: u32) -> u32:
    n: u32 = x
    a: u32 = 0
    for i in range(n):
        n = 0
        if i == 0:
            a = a + 1
        elif i == 1:
            a = a + 10
        elif i == 2:
            a = a + 100
        else:
            a = a + 1000
    return a
"#;
    let p = lang::compile_program(text).unwrap();
    let b = program::compile_optimized(&p, None, Default::default()).unwrap();
    let checked = b.check(&p).unwrap();
    for (n, expected) in [(0, 0), (1, 1), (2, 11), (3, 111), (4, 1111)] {
        assert_eq!(checked.compare(&[n], 500).unwrap().result, expected);
    }
    for bad in [
        text.replace("return a", "return i"),
        text.replace("        n = 0", "      n = 0"),
        text.replace("n = 0", "i = 0"),
        text.replace("    return a", "\treturn a"),
    ] {
        assert!(lang::compile_program(&bad).is_err(), "{bad}");
    }
}

#[test]
fn contracts_compile_to_separate_checked_stops() {
    let p=lang::compile_program("@require(x < 10)\n@ensure(result == x + 1)\ndef step(x: u64) -> u64:\n    assert x != 3\n    return x + 1").unwrap();
    let b = program::compile(&p, None).unwrap();
    assert_eq!(b.functions[0].trap_statements.len(), 3);
    let c = b.check(&p).unwrap();
    assert_eq!(c.compare(&[9], 100).unwrap().result, 10);
    assert!(
        c.compare(&[10], 100)
            .unwrap_err()
            .is::<lang::program::OutsideDomain>()
    );
    assert!(
        c.compare(&[3], 100)
            .unwrap_err()
            .to_string()
            .contains("assertion")
    );
    let mut broken = b;
    broken.functions[0].trap_statements.pop();
    assert!(broken.check(&p).is_err());
}

#[test]
fn bounded_byte_access_uses_correct_pointer_extent_and_checks_both_buffers() {
    for script in [COPY, SUM] {
        let p = lang::compile_program(script).unwrap();
        let b = program::compile_optimized(&p, None, Default::default()).unwrap();
        let c = b.check(&p).unwrap();
        for n in [1, 17, 255, 4096] {
            let result = c.compare(&[0x30000, 0x50000, n], 131072).unwrap();
            assert_eq!(result.result, n);
            assert_eq!(result.bounds_checks, 2 * n as usize);
            assert_eq!(result.array_checks, 2 * n as usize);
        }
        for args in [
            [0x30000, 0x30003, 4],
            [u64::MAX, 0x40000, 2],
            [1, 9000, 4097],
        ] {
            assert!(
                c.compare(&args, 131072)
                    .unwrap_err()
                    .is::<lang::program::OutsideDomain>()
            );
        }
        assert!(p.return_plan().is_err());
    }
    let p = lang::compile_program(COPY).unwrap();
    assert!(p.run(&[0, 0, 0], 128).is_ok());
    assert!(p.run(&[0x30000, 0x30020, 32], 1024).is_ok());
    let over = lang::compile_program(&COPY.replace("while i < n", "while i <= n")).unwrap();
    assert!(
        over.run(&[0x30000, 0x40000, 5], 128)
            .unwrap_err()
            .to_string()
            .contains("out of bounds")
    );
    for bad in [
        COPY.replace(", disjoint(dst, src)", ""),
        COPY.replace("src: buf[u8, n]", "src: buf[u8, absent]"),
        COPY.replace("dst[i] = src[i]", "dst = dst + src"),
        COPY.replace("return n", "return dst"),
    ] {
        assert!(lang::compile_program(&bad).is_err(), "{bad}");
    }
}

#[test]
fn rejecting_a_postcondition_does_not_publish_an_object() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("fail.vc");
    let out = dir.path().join("fail.obj");
    std::fs::write(
        &source,
        "@ensure(result == x)\ndef bad(x: u64) -> u64:\n    return x + 1",
    )
    .unwrap();
    let r = Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .arg("compile")
        .arg(source)
        .arg("--out")
        .arg(&out)
        .output()
        .unwrap();
    assert!(!r.status.success() && !out.exists());
    assert!(String::from_utf8_lossy(&r.stderr).contains("postcondition"));
}

#[cfg(all(windows, target_env = "gnu", target_arch = "x86_64"))]
#[test]
fn image_inspection_strict_and_model_modes() {
    let dir = tempfile::tempdir().unwrap();
    let dll = dir.path().join("flags.dll");
    assert!(
        Command::new("gcc")
            .args([
                "-shared",
                "-nostdlib",
                "-Wl,--export-all-symbols,-e,0",
                "-o"
            ])
            .arg(&dll)
            .arg("examples/language/flags.S")
            .status()
            .unwrap()
            .success()
    );
    let original = std::fs::read(&dll).unwrap();
    let run = |cmd: &str, text: &str, args: &[&str]| {
        let file = dir.path().join("script.vc");
        std::fs::write(
            &file,
            text.replace("../../target/vc-lab/", "")
                .replace("../passes/cleanup.vc", "rules.vc"),
        )
        .unwrap();
        Command::new(env!("CARGO_BIN_EXE_volcanica"))
            .current_dir(dir.path())
            .arg(cmd)
            .arg(file)
            .arg("--json")
            .args(args)
            .output()
            .unwrap()
    };
    let json = |r: std::process::Output| {
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
        serde_json::from_slice::<serde_json::Value>(&r.stdout).unwrap()
    };
    let clear = include_str!("../examples/language/clear.vc");
    let model = include_str!("../examples/language/model.vc");
    let inspect = include_str!("../examples/language/inspect.vc");
    let r = json(run("verify", clear, &["--args", "10,15"]));
    assert_eq!(r["execution"]["result"], 5);
    assert_eq!(r["target"]["truth_table_rows"], 4);
    let wrong = clear.replace("(~mask) & flags", "mask & flags");
    assert!(
        !run(
            "compile",
            &wrong,
            &["--args", "0,0", "--out", "rejected.obj"]
        )
        .status
        .success()
    );
    assert!(!dir.path().join("rejected.obj").exists());
    assert_eq!(
        json(run("verify", model, &["--args", "255,4"]))["target"]["mode"],
        "model"
    );
    let rejected = run("verify", model, &["--strict"]);
    assert!(!rejected.status.success());
    let diagnostic: serde_json::Value = serde_json::from_slice(&rejected.stderr).unwrap();
    assert_eq!(diagnostic["schema"], "volcanica.diagnostic.v1");
    assert!(diagnostic["errors"].to_string().contains("bzhi"));
    let decoded = json(run("eval", inspect, &[]));
    assert_eq!(decoded["whole_function_lifted"], false);
    let site = decoded["instructions"][1]["rva"].as_u64().unwrap();
    let one = json(run(
        "eval",
        &inspect.replace("ops()", &format!("at({site})")),
        &[],
    ));
    assert_eq!(one["instructions"].as_array().unwrap().len(), 1);
    assert!(one["instructions"][0]["local_pattern"]["unavailable"].is_string());
    assert!(
        !run(
            "eval",
            &inspect.replace("ops()", &format!("at({})", site + 1)),
            &[]
        )
        .status
        .success()
    );
    std::fs::write(
        dir.path().join("rules.vc"),
        include_str!("../examples/passes/cleanup.vc"),
    )
    .unwrap();
    let cmp = json(run(
        "verify",
        include_str!("../examples/language/compare.vc"),
        &["--trials", "8"],
    ));
    assert_eq!(cmp["comparison"]["trials"], 8);
    let object = json(run("compile", clear, &["--out", "clear.obj"]));
    assert_eq!(object["object"]["symbol"], "clear");
    assert_eq!(std::fs::read(dll).unwrap(), original);
}
