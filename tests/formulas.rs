use serde_json::{Value, json};
use std::{collections::BTreeMap, process::Command};
use volcanica::lang::{self, Type};

const EXAMPLE: &str = include_str!("../examples/queries/word_sum.vc");

fn eval(script: &str) -> lang::Evaluation {
    lang::compile_formula(script)
        .unwrap()
        .evaluate(&BTreeMap::new())
        .unwrap()
}

#[test]
fn widths_and_checked_default() {
    let r = eval(
        "let hi: u64 = 0xffffffffffffffff
                let byte: u8 = 255
                emit { wrap: byte+1, signed: i8(byte), negative: i8(127)+1,
                product: hi*hi, almost: hi-1, divided: i16(-7)/3, sign: i32(-1)>>31,
                logical: hi>>63, wrapped: u16(1)<<15+0, less: u32(-1)>1,
                converted: i64(u32(-1)), min: i8(-128)/-1 }",
    );
    assert_eq!(
        json!(r.outputs),
        json!({"wrap":0,"signed":-1,"negative":-128,
        "product":1,"almost":u64::MAX-1,"divided":-2,"sign":-1,"logical":1,"wrapped":32768,
        "less":true,"converted":4294967295u64,"min":-128})
    );
    assert_eq!(r.types["wrap"], Type::U8);
    assert!(r.nodes.is_empty());
    for bad in [
        "i64(u64(-1))",
        "9223372036854775807+1",
        "u8(1)<<8",
        "i32(2)>>-1",
        "u16(1)/0",
    ] {
        let f = lang::compile_formula(&format!("emit {{ bad: {bad} }}")).unwrap();
        assert!(f.evaluate(&BTreeMap::new()).is_err(), "{bad}");
    }
}

#[test]
fn reusable_formula_and_residual_graph() {
    let formula = lang::compile_formula(EXAMPLE).unwrap();
    assert_eq!(
        formula.inputs(),
        BTreeMap::from([("a", Type::U32), ("b", Type::U32)])
    );
    let r = formula.evaluate(&BTreeMap::new()).unwrap();
    let root = |val: &Value| val["node"].as_u64().unwrap() as usize;
    let sum = &r.nodes[root(&r.outputs["reduced"])];
    assert_eq!(sum["op"], "add");
    assert_eq!(sum["type"], "u32");
    assert_eq!(r.nodes[sum["left"].as_u64().unwrap() as usize]["name"], "a");
    assert_eq!(
        r.nodes[sum["right"].as_u64().unwrap() as usize]["name"],
        "b"
    );
    assert_eq!(r.nodes.len(), 6);
    let mut inputs = BTreeMap::from([("a".to_owned(), json!(0))]);
    let r = formula.evaluate(&inputs).unwrap();
    assert_eq!(r.nodes[root(&r.outputs["reduced"])]["name"], "b");
    inputs.insert("b".into(), json!(2));
    inputs.insert("a".into(), json!(u32::MAX));
    let bound = formula.evaluate(&inputs).unwrap();
    assert!(bound.nodes.is_empty());
    assert_eq!(bound.outputs["original"], 1);
    assert_eq!(bound.outputs["reduced"], 1);
    for value in [
        json!(u64::MAX),
        json!(-1),
        json!(3.0),
        json!(false),
        Value::Null,
    ] {
        inputs.insert("a".into(), value);
        assert!(formula.evaluate(&inputs).is_err());
    }
    assert!(
        formula
            .evaluate(&BTreeMap::from([("other".into(), json!(1))]))
            .is_err()
    );
}

#[test]
fn preserve_conditional_faults_and_do_not_erase_traps() {
    let f = lang::compile_formula(
        r#"let enabled=symbolic<bool>("enabled")
        emit { ok: enabled && (1 / 0 == 0) }"#,
    )
    .unwrap();
    assert!(!f.evaluate(&BTreeMap::new()).unwrap().nodes.is_empty());
    let mut env = BTreeMap::from([("enabled".to_owned(), json!(false))]);
    assert_eq!(f.evaluate(&env).unwrap().outputs["ok"], false);
    env.insert("enabled".into(), json!(true));
    assert!(f.evaluate(&env).is_err());
    for op in ["10 / x", "x+1", "1<<x"] {
        let text = format!(r#"let x=symbolic<i64>("x") let n = {op} emit {{ v: simplify(n-n) }}"#);
        assert!(eval(&text).outputs["v"].is_object());
    }
}

#[test]
fn helper_scopes_and_calls() {
    let r = eval(
        "fn add(a:u8,b:u8)->u8 { return a+b }
        fn twice(x:u8) { let t = add(x,x) return t; }
        let x:u8=253
        emit { first: twice(x), second: twice(1), third: add(twice(2),3) }",
    );
    assert_eq!(json!(r.outputs), json!({"first":250,"second":2,"third":7}));
    for bad in [
        "fn f(x:i64){f(x)} emit {a:f(1)}",
        "fn f(x:u8,x:u8){x} emit {a:0}",
        "fn f(x:u8)->bool {x} emit {a:0}",
        "fn f(x:u8){x} emit {a:f(256)}",
        "fn f(x:u8){x} emit {a:f()}",
        "fn f(x:u8){x} emit {a:f(1,2)}",
        "fn f(x:u8){x+unknown} emit {a:0}",
        "fn f(){uses(read)} emit {a:0}",
        "emit {a:u32(2)+i32(3)}",
        "let x: u8=256 emit {x}",
        "emit {a:symbolic<u8>(\"x\"),b:symbolic<u16>(\"x\")}",
        "emit {a:symbolic<bool>(\"x\")+1}",
    ] {
        assert!(lang::compile_formula(bad).is_err(), "{bad}");
    }
    assert!(lang::compile("from loads select x: symbolic<u8>(\"x\")").is_err());
}

#[test]
fn cli_partial_and_concrete_results() {
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_volcanica"))
            .args(["eval", "examples/queries/word_sum.vc"])
            .args(args)
            .output()
            .unwrap()
    };
    let out = run(&["--set", "a=0"]);
    assert!(out.status.success());
    assert!(
        String::from_utf8(out.stdout)
            .unwrap()
            .contains("reduced: u32 = b")
    );
    let out = run(&["--set", "a=0xffffffff", "--set", "b=2", "--json"]);
    assert!(out.status.success());
    let r: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(r["outputs"]["reduced"], 1);
    assert!(!run(&["--set", "a=1", "--set", "a=2"]).status.success());
}
