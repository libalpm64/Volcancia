use super::*;
#[test]
fn backend_binds_literals_from_ssa_and_refuses_an_unmatched_effect() {
    let i = volcanica_x64::decode_typed(&[0xb8, 5, 0, 0, 0], 0x1000).unwrap();
    let mut p = lowering::pattern(0x1000, &i, false).unwrap();
    p.definitions[0].op = Op::Constant { bits: 17 };
    let selected = data_form(&i, &p.definitions).unwrap();
    assert!(matches!(selected.operands[1], Immediate { raw: 17, .. }));
    unify(
        0x1000,
        &selected,
        &p.definitions,
        &Bindings::new(),
        false,
        None,
    )
    .unwrap();
    p.definitions[0].op = Op::LFence;
    assert!(
        unify(
            0x1000,
            &selected,
            &p.definitions,
            &Bindings::new(),
            false,
            None
        )
        .is_err()
    );
}
