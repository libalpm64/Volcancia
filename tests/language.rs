//! Queries run on lifted data only. No input program is loaded or executed.
use serde_json::{Value as Json, json};
use volcanica::{cfg, ir, lang, x64};

const STACK: &str = include_str!("../examples/queries/stack_dependencies.vc");
const OPEN: &str = include_str!("../examples/queries/open_reads.vc");
const SHORT: &str = include_str!("../examples/queries/missing_bytes.vc");
const NAMED: &str = include_str!("../examples/queries/missing_bytes_named.vc");

#[test]
fn compact_and_named_queries_have_the_same_types_and_values() {
    let a = lang::compile(SHORT).unwrap();
    let b = lang::compile(NAMED).unwrap();
    assert!(a.columns().eq(b.columns()));
    assert!(a.columns().all(|(_, ty)| ty == lang::Type::I64));
    let f = fixture();
    let rows = a.run(&f, 10).unwrap().rows;
    assert_eq!(rows, b.run(&f, 10).unwrap().rows);
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0]["consumers"], 1);
    assert_eq!(rows[0]["missing"], 4);
    assert_eq!(rows[1]["missing"], 4);
    assert!(rows[1]["stack_offset"].is_null());
    let original = lang::compile(STACK).unwrap().run(&f, 10).unwrap();
    let short=lang::compile("from f.loads where stack select rva, id, bits, offset: stack_offset, source: provenance, consumers: uses").unwrap();
    assert_eq!(short.run(&f, 10).unwrap().rows, original.rows);
}

#[test]
fn arithmetic_precedence_comparisons_and_let_types() {
    let query = lang::compile(
        r#"analysis sizes(f) {
        for access in f.accesses {
            let kind: string = access.op
            let wide: bool = access.bits >= 32
            let bytes = access.bits / 8
            where wide && kind == "load" || access.bits < 16
            emit { kind, wide, bytes, absolute: access.rva + bytes*2-1,
                grouped: (2+3)*4, mask: 0xff & ~0x80 ^ 1 | 0x100,
                negative: -7 / 3, rem: -7 % 3, ordered: 2 <= 3 && 8 > 2 }
        }
    }"#,
    )
    .unwrap();
    let result = query.run(&fixture(), 10).unwrap();
    assert_eq!(result.matched, 2);
    assert_eq!(
        json!(&result.rows[0]),
        json!({"kind":"load","wide":true,"bytes":8,
        "absolute":0x1013,"grouped":20,"mask":382,"negative":-2,"rem":-1,"ordered":true})
    );
}

#[test]
fn unknown_addresses_stay_unknown_and_boolean_guards_are_lazy() {
    let f = fixture();
    let q = lang::compile(
        "from loads where !stack select sum: stack_offset + 2,
        unknown: !(stack_offset == 0), decisive: stack_offset < 4 || true,
        reject: stack_offset > 0 && false, guarded: false && 1/0 == 0,
        pass: true || 1/0 == 0",
    )
    .unwrap();
    let r = q.run(&f, 10).unwrap();
    assert_eq!(
        json!(r.rows),
        json!([{"sum":null,"unknown":null,"decisive":true,
        "reject":false,"guarded":false,"pass":true}])
    );
    let q = lang::compile("from loads where !(stack_offset == 8) select rva").unwrap();
    assert_eq!(q.run(&f, 10).unwrap().matched, 0);
}

#[test]
fn reject_invalid_expressions_and_report_arithmetic_faults() {
    for invalid in [
        "from loads where bits select id",
        "from loads select invalid: bits + true",
        "from definitions select invalid: stack",
        "from loads where uses == uses select id",
        "from loads select x: 9223372036854775808",
        "analysis a(f) {for x in f.loads {let a: bool = x.bits emit { a }}}",
        "from loads select a: (bits + 1",
        "from loads select a: !bits",
        "from loads select a: stack * stack",
    ] {
        assert!(lang::compile(invalid).is_err(), "{invalid}");
    }
    for (expr, reason) in [
        ("9223372036854775807+1", "overflow"),
        ("-9223372036854775808 / -1", "overflow"),
        ("1/(bits-bits)", "zero"),
        ("3%0", "zero"),
    ] {
        let q = lang::compile(&format!("from loads select n: {expr}")).unwrap();
        let error = q.run(&fixture(), 10).unwrap_err().to_string();
        assert!(
            error.contains(reason) && error.contains("0x1004"),
            "{error}"
        );
    }
}

#[test]
fn expression_depth_is_bounded_and_bindings_are_shared() {
    let input = format!("from loads select x: {}true", "!".repeat(10000));
    assert!(
        lang::compile(&input)
            .unwrap_err()
            .to_string()
            .contains("levels")
    );
    let mut text = String::from("analysis shared(f) { for d in f.loads { let v0 = 1 ");
    for i in 0..48 {
        text.push_str(&format!("let v{} = v{i} + v{i} ", i + 1));
    }
    text.push_str("emit { v48 } } }");
    let rows = lang::compile(&text)
        .unwrap()
        .run(&fixture(), 1)
        .unwrap()
        .rows;
    assert_eq!(rows[0]["v48"], 1i64 << 48);
}

fn fixture() -> ir::Function {
    // Store four bytes in a stack slot, read eight there, then read four elsewhere.
    let mut pc = 0x1000;
    let mut instructions = Vec::new();
    for bytes in [
        &[0x89, 0x54, 0x24, 0x08][..],   // mov [rsp+8],edx
        &[0x48, 0x8b, 0x44, 0x24, 0x08], // mov rax,[rsp+8]
        &[0x8b, 0x11],                   // mov edx,[rcx]
        &[0xc3],
    ] {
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

#[test]
fn partial_writer_is_not_counted_as_complete() {
    let f = fixture();
    let p = lang::compile(STACK).unwrap();
    let result = p.run(&f, 10).unwrap();
    assert_eq!((result.scanned, result.matched), (2, 1));
    let row = &result.rows[0];
    assert_eq!(row["offset"], 8);
    assert_eq!(row["rva"], 0x1004);
    assert_eq!(row["source"]["confidence"], "partial");
    assert_eq!(row["source"]["proven_bytes"], 4);
    let bytes = row["source"]["bytes"].as_array().unwrap();
    assert_eq!(bytes.len(), 8);
    for (i, b) in bytes[..4].iter().enumerate() {
        assert_eq!(b["offset"], i);
        assert_eq!(b["rva"], 0x1000);
    }
    assert!(bytes[4..].iter().all(Json::is_null));
    assert_eq!(row["consumers"], json!([{"definition":null,"rva":0x100b}]));
    let open = lang::compile(OPEN).unwrap();
    let r = open.run(&f, 2).unwrap();
    assert_eq!(r.rows[1]["confidence"], "unresolved");
    assert!(r.rows[1]["stack_offset"].is_null());
    for limit in 0..=2 {
        let result = open.run(&f, limit).unwrap();
        assert_eq!(result.matched, 2);
        assert_eq!(result.truncated, limit < 2);
        assert_eq!(result.rows, r.rows[..limit]);
    }
}

#[test]
fn filters_and_ir_versions_are_scoped_to_each_run() {
    let f = fixture();
    let p = lang::compile(
        r#"analysis memory(function x) {
        for item in x.memory.accesses {
            let slot = item.stack_offset;
            where slot != -8 && item.bits == 0x20
            emit { block: item.block, op: item.op, slot: slot }
        }
    }"#,
    )
    .unwrap();
    let definitions = lang::compile(
        r#"analysis counts(function x) {
        for d in x.definitions { where d.op == "load" emit { id: d.id } }
    }"#,
    )
    .unwrap();
    for function in [&f, &f.optimize().unwrap().0] {
        let result = p.run(function, 20).unwrap();
        assert_eq!(result.scanned, 3);
        assert_eq!(
            json!(result.rows),
            json!([{"block":4096,"op":"store","slot":8}])
        );
        assert_eq!(definitions.run(function, 0).unwrap().matched, 2);
    }
    let mut invalid = f;
    invalid.blocks.get_mut(&0x1000).unwrap().definitions.clear();
    assert!(p.run(&invalid, 10).is_err());
}

#[test]
fn errors_are_located_before_execution() {
    let prefix = "analysis test(function f) {\nfor x in f.memory.stores {\n";
    for (body, reason) in [
        ("emit { a: provenance(x) }", "requires a memory.loads"),
        ("emit { a: x.bits, a: x.op }", "duplicate output"),
        ("emit { a: x.bad }", "unknown field"),
        ("let x = x.bits emit { a: x }", "duplicate binding"),
        ("where x.bits == false emit { a: x.id }", "integer"),
        ("emit { a: other.id }", "local binding"),
        ("where x.op == \"broken\n emit { a: x.rva }", "quoted"),
    ] {
        let error = lang::compile(&format!("{prefix}{body} }} }}"))
            .unwrap_err()
            .to_string();
        assert!(error.starts_with("3:") && error.contains(reason), "{error}");
    }
    for bad in [
        "",
        "π",
        "analysis",
        "analysis a(function f) { for f in f.definitions {}",
        &format!("{STACK} trailing"),
    ] {
        assert!(lang::compile(bad).is_err());
    }
}

#[cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
#[test]
fn cli_and_sdk_match_direct_rust_analysis() {
    use std::{collections::BTreeMap, fs, path::Path, process::Command};
    let temp = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let cli = || Command::new(env!("CARGO_BIN_EXE_volcanica"));
    let script = root.join("examples/queries/stack_dependencies.vc");
    let check = cli()
        .arg("query")
        .arg(&script)
        .arg("--check")
        .output()
        .unwrap();
    assert!(check.status.success());
    let program = lang::compile(STACK).unwrap();
    for opt in ["-O0", "-O2"] {
        let dll = temp.path().join(format!("pricing{opt}.dll"));
        assert!(
            Command::new("g++")
                .current_dir(temp.path())
                .args([
                    opt,
                    "-std=c++17",
                    "-static",
                    "-shared",
                    "-fno-optimize-sibling-calls"
                ])
                .arg(root.join("tests/native/pricing.cpp"))
                .arg("-o")
                .arg(&dll)
                .status()
                .unwrap()
                .success()
        );
        let image = fs::read(&dll).unwrap();
        let analyzer = cfg::Analyzer::new(&image).unwrap();
        let (&entry, _) = analyzer
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == "total"))
            .unwrap();
        let original = ir::lift_at(&analyzer, entry).unwrap();
        for (optimized, f) in [(false, &original), (true, &original.optimize().unwrap().0)] {
            let aliases = f
                .alias_report(&BTreeMap::new(), &ir::Snapshot::default())
                .unwrap();
            let stores = f.load_byte_sources().unwrap();
            let expected: BTreeMap<_, _> = aliases
                .ranges
                .iter()
                .filter_map(|a| match a.location {
                    ir::AliasClass::StackFrame { offset } if !a.write => {
                        Some((a.value, (a.site_rva, offset)))
                    }
                    _ => None,
                })
                .collect();
            let result = program.run(f, 1000).unwrap();
            assert!(!expected.is_empty());
            assert_eq!(result.matched, expected.len());
            for row in &result.rows {
                let id = ir::Value(row["id"].as_u64().unwrap().try_into().unwrap());
                let (rva, offset) = expected[&id];
                assert_eq!(row["rva"], rva);
                assert_eq!(row["offset"], offset);
                let bytes = row["source"]["bytes"].as_array().unwrap();
                assert_eq!(bytes.len(), stores[&id].len());
                for (byte, writer) in bytes.iter().zip(&stores[&id]) {
                    match writer {
                        None => assert!(byte.is_null()),
                        Some((store, offset)) => {
                            assert_eq!(byte["store"], store.0);
                            assert_eq!(byte["offset"], *offset);
                        }
                    }
                }
            }
            let mut command = cli();
            command
                .arg("query")
                .arg(&script)
                .arg(&dll)
                .args(["--entry", "total"]);
            if optimized {
                command.arg("--optimized");
            }
            let out = command.output().unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let output: Json = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(output["image_sha256"], analyzer.map().sha256);
            assert_eq!(output["script_sha256"], volcanica::sha256(STACK.as_bytes()));
            assert_eq!(output["optimized"], optimized);
            for (key, value) in json!(result).as_object().unwrap() {
                assert_eq!(&output[key], value);
            }
        }
    }
}
