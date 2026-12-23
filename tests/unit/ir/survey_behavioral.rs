use super::*;

// Deliberately give different expressions identical display text.
fn form(ty: Type, expr: Expr) -> Form {
    Form {
        text: "value".into(),
        status: "expression",
        forwarded: None,
        ty,
        expr,
    }
}

#[test]
fn repeated_test_requires_a_common_address_and_no_intervening_instruction() {
    let input = |location| form(Type::I64, Expr::Source(Origin::Entry { location }, 0));
    let address = form(
        Type::I64,
        Expr::Sum(Value(4), Some((Location::Rdi, (-2i64) as u64))),
    );
    let load = form(
        Type::I8,
        Expr::Apply {
            op: Op::test_load(Value(0)),
            args: vec![address.clone()],
            site: 18,
            guard: None,
        },
    );
    let flag = form(
        Type::I1,
        Expr::Apply {
            op: Op::test_binary(Binary::Eq, 0, 1),
            args: vec![load, form(Type::I8, Expr::Constant(5))],
            site: 0,
            guard: None,
        },
    );
    let mut returns = vec![outputs::Return {
        site: 20,
        required_guards: BTreeMap::new(),
        incoming_cases: vec![],
        routes: None,
        known_bits: BTreeMap::new(),
        bit_proofs: BTreeMap::new(),
        outputs: BTreeMap::from([(Location::Rdi, address)]),
    }];
    let (test, _, condition) = memory_test(&flag, false, &returns, true).unwrap();
    assert_eq!(condition, "the read value != 0x5");
    assert_eq!(test["relation"], "!=");
    assert_eq!(test["constant"], 5);
    assert_eq!(test["next_call_inputs"], json!(["rdi"]));
    assert_eq!(test["recurrence"]["stride_bytes"], -2);
    let (test, _, _) = memory_test(&flag, true, &returns, false).unwrap();
    assert_eq!(test["relation"], "==");
    assert_eq!(test["address_returned_in"], json!(["rdi"]));
    assert_eq!(test["next_call_inputs"], json!([]));
    assert!(test.get("recurrence").is_none());
    returns.push(outputs::Return {
        site: 28,
        required_guards: BTreeMap::new(),
        incoming_cases: vec![],
        routes: None,
        known_bits: BTreeMap::new(),
        bit_proofs: BTreeMap::new(),
        outputs: BTreeMap::from([(Location::Rdi, input(Location::R8))]),
    });
    let (test, _, _) = memory_test(&flag, false, &returns, true).unwrap();
    assert_eq!(test["address_returned_in"], json!([]));
    assert_eq!(test["next_call_inputs"], json!([]));
}

#[test]
fn transfer_with_partial_operand_keeps_its_mask_and_unknown_target() {
    let usage = json!({"caller":1,"site":2,"callee":null,"status":"external_or_unknown",
        "read":{"role":"transfer_target","location":"rcx","at":5,"mask":!255u64,"instruction":"jmp rcx"}});
    let (view, text) = summarize(&BTreeMap::new(), &[usage], &[]);
    let event = &view["events"][0];
    assert_eq!(event["status"], "external_or_unknown");
    assert_eq!(event["mask"], !255u64);
    assert_eq!(event["target_verified"], false);
    assert!(text.contains("mask 0xffffffffffffff00"));
}

#[test]
fn classify_the_entire_write_in_entry_coordinates() {
    let mut w = Writes::default();
    for offset in [Some(-8), Some(-7), Some(0), None, Some(i64::MAX)] {
        w.record(offset, 8, || json!({}));
    }
    assert_eq!(w.below_entry_rsp, 1);
    assert_eq!(w.reaches_entry_rsp_or_higher, 2);
    assert_eq!(w.unlocated, 2);
    assert_eq!(w.examples.len(), 4);
}
