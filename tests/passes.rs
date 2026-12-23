//! No target is launched. Only the compiler and Volcanica CLI run natively.
use serde_json::json;
use std::collections::BTreeMap;
use volcanica::{
    cfg,
    ir::{self, Location::*, Snapshot, Value},
    lang, x64,
};

const CLEAN: &str = include_str!("../examples/passes/cleanup.vc");

fn fixture(code: &[&[u8]]) -> ir::Function {
    let mut pc = 0x1000;
    let mut instructions = vec![];
    for bytes in code.iter().copied().chain([&[0xc3][..]]) {
        let instruction = x64::decode_typed(bytes, pc).unwrap();
        instructions.push(cfg::Located {
            rva: pc,
            instruction,
        });
        pc += bytes.len() as u32;
    }
    ir::lift(&cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: pc,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: vec![cfg::Block {
            begin_rva: 0x1000,
            end_rva: pc,
            instructions,
            edges: vec![],
        }],
        exception: None,
        issues: vec![],
        unvisited: vec![],
    })
    .unwrap()
}

const MOV: &[u8] = &[0x48, 0x89, 0xc8]; // rax = rcx
const NOT: &[u8] = &[0x48, 0xf7, 0xd0];

#[test]
fn query_and_sdk_share_bounded_ssa_slices() {
    let f = fixture(&[MOV, NOT, NOT, &[0x48, 0x21, 0xc0]]);
    let named = lang::compile(
        r#"analysis inspect(f) { for d in f.definitions {
        where d.kind == "and" && d.bits == 64
        emit { id:d.id, graph:expression(d) }
    }}"#,
    )
    .unwrap();
    let compact = lang::compile(
        r#"from definitions where kind == "and" && bits==64 select id, graph:expression"#,
    )
    .unwrap();
    let rows = named.run(&f, 10).unwrap().rows;
    assert_eq!(rows, compact.run(&f, 10).unwrap().rows);
    let graph = &rows[0]["graph"];
    let id = Value(rows[0]["id"].as_u64().unwrap() as u32);
    let index = lang::lifted::Expressions::new(&f).unwrap();
    assert_eq!(graph, &json!(index.get(id, 256).unwrap()));
    assert_eq!(graph["inputs"][0]["location"], "rcx");
    assert_eq!(graph["nodes"].as_array().unwrap().len(), 3);
    assert_eq!(graph["nodes"][2]["value"], id.0);
    let cut = index.get(id, 1).unwrap();
    assert!(cut.truncated);
    assert_eq!(cut.nodes.len(), 1);
    assert_eq!(cut.inputs.len(), 1);
    assert_eq!(json!(cut.inputs[0])["source"], "limit");
    assert!(index.get(Value(u32::MAX), 1).is_err());
    assert!(lang::compile("from definitions where expression == expression select id").is_err());
}

#[test]
fn invalid_rules_fail_before_they_can_reach_a_function() {
    for (rule, reason) in [
        ("rule wrong(x:u32){ x | 0x80000000 => x }", "bit 31"),
        ("rule partial(x:u64){ x & ~x => 0 }", "None"),
        ("rule unsafe(x:u8){ (x ^ 9) ^ 8 => x }", "counterexample"),
        ("rule product(x:u32){ x * 1 => x }", "supported"),
        ("rule wider(x:u32){ x => ~~x }", "fewer"),
        ("rule unused(x:u16,y:u16){ ~~x => y }", "bind"),
        ("rule signed(x:i64){ ~~x => x }", "unsigned"),
        (
            "rule f(x:u32){ ~~x => x } rule f(x:u32){ ~~x => x }",
            "duplicate",
        ),
    ] {
        let error = lang::compile_pass(rule).unwrap_err().to_string();
        assert!(error.contains(reason), "{rule}: {error}");
    }
    for bits in [8, 16, 32, 64] {
        let high_mask = (u64::MAX >> (64 - bits)) - 7;
        let pass = lang::compile_pass(&format!(
            "rule split(x:u{bits}){{ (x & 7) | (x & 0x{high_mask:x}) => x }}"
        ))
        .unwrap();
        assert_eq!(pass.proofs().next().unwrap().lane_cases, bits * 3);
    }
}

#[test]
fn rewrites_verify_memory_trace_known_masks_and_unchanged_input() {
    // rax = two complements of the partially known word at rcx.
    // Store to rdx and perform a second, unused read.
    let f = fixture(&[
        &[0x48, 0x8b, 0x01],
        NOT,
        NOT,
        &[0x48, 0x89, 0x02],
        &[0x48, 0x8b, 0x09],
        MOV,
    ]);
    let before = json!(f);
    let (g, report) = lang::compile_pass(CLEAN).unwrap().apply(&f).unwrap();
    assert_eq!(json!(f), before);
    assert_eq!(report.counts["double_not"], 1);
    assert!(report.values_after < report.values_before);
    let inputs = BTreeMap::from([(Rcx, 0x2000), (Rdx, 0x3000)]);
    for mask in 0..=255u8 {
        let mut memory = Snapshot::default();
        memory
            .insert_masked(0x2000, &[0x5a; 8], &[mask; 8])
            .unwrap();
        memory.scratch(0x3000, 8).unwrap();
        let (end, _) = f.run_checked(&g, &inputs, &memory, 10000).unwrap();
        assert_eq!((end.loads, end.stores), (2, 1));
        assert_eq!(end.written[&0x3000].known, u64::from(mask));
        assert_eq!(end.written[&0x3000].value, u64::from(mask & 0x5a));
    }
    assert!(
        f.run_checked(&g, &inputs, &Snapshot::default(), 10000)
            .is_err()
    );
}

#[test]
fn no_new_equality_evidence_for_partial_operands() {
    let f = fixture(&[MOV, NOT, NOT, &[0x48, 0x31, 0xc8]]); // ~~rcx ^ rcx
    let (g, r) = lang::compile_pass(CLEAN).unwrap().apply(&f).unwrap();
    assert_eq!(r.counts["double_not"], 1);
    let (end, _) = f
        .run_checked(&g, &BTreeMap::new(), &Snapshot::default(), 10000)
        .unwrap();
    assert_eq!(end.outputs[&Rax].known, 0);
    let f = fixture(&[MOV, &[0x48, 0x31, 0xc0]]);
    let (g, r) = lang::compile_pass("rule same(x:u64){ x ^ x => 0 }")
        .unwrap()
        .apply(&f)
        .unwrap();
    assert_eq!(r.counts["same"], 1);
    let (end, _) = f
        .run_checked(&g, &BTreeMap::new(), &Snapshot::default(), 10000)
        .unwrap();
    assert_eq!(end.outputs[&Rax].known, u64::MAX);
}

#[test]
fn binary_replacement_and_differential_negative_control() {
    // ~(~rcx | ~rdx)
    let f = fixture(&[MOV, NOT, &[0x48, 0xf7, 0xd2], &[0x48, 0x09, 0xd0], NOT]);
    let (mut g, r) = lang::compile_pass(CLEAN).unwrap().apply(&f).unwrap();
    assert_eq!(r.counts["de_morgan"], 1);
    for x in [0, 1, u64::MAX, 0x5555555555555555] {
        for y in [0, 0xff, 1 << 63, u64::MAX] {
            let input = BTreeMap::from([(Rcx, x), (Rdx, y)]);
            let (end, _) = f
                .run_checked(&g, &input, &Snapshot::default(), 10000)
                .unwrap();
            assert_eq!(end.outputs[&Rax].value, x & y);
        }
    }
    let block = g.blocks.get_mut(&0x1000).unwrap();
    let ir::Exit::Return { outputs } = &block.exit else {
        panic!()
    };
    let d = block
        .definitions
        .iter_mut()
        .find(|d| d.value == outputs[&Rax])
        .unwrap();
    d.op = ir::Op::Constant { bits: 7 };
    g.verify().unwrap();
    assert!(
        f.run_checked(&g, &BTreeMap::new(), &Snapshot::default(), 10000)
            .is_err()
    );
}

#[test]
fn no_match_is_an_exact_noop_and_bad_ssa_is_rejected() {
    let pass = lang::compile_pass(CLEAN).unwrap();
    let mut f = fixture(&[MOV, NOT]);
    let (g, r) = pass.apply(&f).unwrap();
    assert_eq!(json!(g), json!(f));
    assert!(r.changes.is_empty());
    f.blocks.get_mut(&0x1000).unwrap().definitions.clear();
    assert!(pass.apply(&f).is_err());
}

#[test]
fn carry_and_borrow_proofs_check_reachable_prefixes() {
    for op in ["+", "-"] {
        let valid = format!("rule zero(x:u8,y:u8){{ (x {op} y) {op} 0 => x {op} y }}");
        let pass = lang::compile_pass(&valid).unwrap();
        assert!(pass.proofs().next().unwrap().lane_cases > 8 * 9);
        let invalid = format!("rule lose(x:u8,y:u8){{ (x {op} y) | 0 => x ^ y }}");
        assert!(
            lang::compile_pass(&invalid)
                .unwrap_err()
                .to_string()
                .contains("bit 1")
        );
    }
    // Concrete cancellation loses partial information when the carry is unknown.
    assert!(
        lang::compile_pass("rule leak(x:u8){ (x + 1) - 1 => x }")
            .unwrap_err()
            .to_string()
            .contains("None")
    );
    assert!(lang::compile_pass("rule long(x:u8){ x + 0 + 0 + 0 + 0 + 0 => x }").is_err());
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn checkout_cli_proves_applies_and_compares_both_branches() {
    use std::{fs, path::Path, process::Command};
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let temp = tempfile::tempdir().unwrap();
    let dll = temp.path().join("pricing.dll");
    let cli = || Command::new(env!("CARGO_BIN_EXE_volcanica"));
    let script = root.join("examples/passes/cleanup.vc");
    let checked = cli()
        .arg("pass")
        .arg(&script)
        .arg("--check")
        .output()
        .unwrap();
    assert!(checked.status.success());
    let proof: serde_json::Value = serde_json::from_slice(&checked.stdout).unwrap();
    for level in ["-O0", "-O2"] {
        assert!(
            Command::new("g++")
                .current_dir(temp.path())
                .args([
                    level,
                    "-std=c++17",
                    "-shared",
                    "-static",
                    "-fno-optimize-sibling-calls"
                ])
                .arg(root.join("tests/native/pricing.cpp"))
                .arg("-o")
                .arg(&dll)
                .status()
                .unwrap()
                .success()
        );
        let old = fs::read(&dll).unwrap();
        for discount in [0_u32, 3] {
            let span = format!("2000=6400000006000000{:08x}", discount.swap_bytes());
            let result = cli()
                .arg("pass")
                .arg(&script)
                .arg(&dll)
                .args([
                    "--entry",
                    "total",
                    "--set",
                    "rcx=2000",
                    "--set",
                    "rsp=4808",
                    "--scratch",
                    "4000=4096",
                    "--bytes",
                    &span,
                    "--run",
                    "--query",
                ])
                .arg(root.join("examples/queries/expressions.vc"))
                .args(["--rows", "1"])
                .output()
                .unwrap();
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            let report: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
            assert_eq!(report["proofs"], proof["proofs"]);
            let comparison = &report["comparison"];
            assert_eq!(comparison["outcome"], "return");
            assert_eq!(
                comparison["execution"]["outputs"]["rax"]["value"],
                106 - discount
            );
            assert_eq!(report["query"]["rows"].as_array().unwrap().len(), 1);
            assert_eq!(report["image_sha256"], volcanica::sha256(&old));
        }
        assert_eq!(old, fs::read(&dll).unwrap());
    }
}
