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
