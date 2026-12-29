use super::*;
#[test]
fn backend_hard_limit_rejects_pressure_and_fixed_operand_conflicts() {
    let mut stats = Allocation::default();
    let mut bank = Bank {
        live: Bindings::new(),
        stats: &mut stats,
        gprs: 1,
        vectors: 1,
    };
    let reg = |loc, id| Bindings::from([(loc, Value(id))]);
    bank.require(&reg(Location::Rsp, 0)).unwrap();
    bank.require(&reg(Location::Rbp, 1)).unwrap();
    bank.require(&reg(Location::Rcx, 2)).unwrap();
    assert!(
        bank.require(&reg(Location::Rdx, 3))
            .unwrap_err()
            .is::<Spill>()
    );
    bank.live.clear();
    bank.require(&reg(Location::Rcx, 2)).unwrap();
    assert!(
        bank.require(&reg(Location::Rcx, 4))
            .unwrap_err()
            .is::<Spill>()
    );
    bank.live.clear();
    for lane in 0..4 {
        bank.require(&reg(Location::Vector { reg: 3, lane }, lane.into()))
            .unwrap();
    }
    assert!(
        bank.require(&reg(Location::Vector { reg: 4, lane: 0 }, 4))
            .unwrap_err()
            .is::<Spill>()
    );
}

#[test]
fn pinned_frame_restore_requires_identical_register_expression_and_pc() {
    use volcanica_core::cfg::{Block as NativeBlock, Located};
    let lea = |disp| volcanica_x64::decode_typed(&[0x48, 0x8d, 0x65, disp], 0x1000).unwrap();
    let src = NativeBlock {
        begin_rva: 0x1000,
        end_rva: 0x1004,
        instructions: vec![Located {
            rva: 0x1000,
            instruction: lea(32),
        }],
        edges: vec![],
    };
    let code = [Selected::new(0x1000, lea(32))];
    verify_source_sequence(&src, &code, true).unwrap();
    assert!(verify_source_sequence(&src, &code, false).is_err());
    assert!(verify_fixed_sequence(&src, &code, None, None).is_err());
    for changed in [
        Selected::new(0x1000, lea(40)),
        Selected::new(0x1001, lea(32)),
    ] {
        assert!(verify_source_sequence(&src, &[changed], true).is_err());
    }
    assert!(verify_source_sequence(&src, &[], true).is_err());
}
