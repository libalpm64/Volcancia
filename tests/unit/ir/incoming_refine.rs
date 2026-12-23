use super::*;
use crate::ir::{Location, Type, flow::CountedExit};

#[test]
fn counter_proofs_require_known_comparison_bits_and_a_bounded_exit() {
    let mut counter = CountedExit {
        edge: 0,
        counter: Location::Rdx,
        width: Type::I32,
        step: -1,
        equal: true,
        target: 0,
    };
    let exact = |value| Bits {
        value,
        known: u64::MAX,
    };
    let low = Bits {
        value: 64,
        known: u32::MAX as u64,
    };
    assert_eq!(CounterInput::from_bits(&counter, low).unwrap().trips, 64);
    assert_eq!(
        CounterInput::from_bits(&counter, exact(1 << 40))
            .unwrap()
            .trips,
        0
    );
    assert!(
        CounterInput::from_bits(
            &counter,
            Bits {
                known: low.known ^ 1,
                ..low
            }
        )
        .is_none()
    );
    assert!(CounterInput::from_bits(&counter, exact(65)).is_none());
    counter.step = -2;
    assert!(CounterInput::from_bits(&counter, exact(3)).is_none());
    counter.width = Type::I64;
    counter.step = 1;
    assert!(CounterInput::from_bits(&counter, exact(1)).is_none());
}
