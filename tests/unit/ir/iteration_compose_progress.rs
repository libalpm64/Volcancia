use super::*;

#[test]
fn partial_masks_cover_every_remaining_carry_distance() {
    let mut states = vec![Snapshot {
        after: 0,
        register: Bits {
            known: !31,
            value: 0,
        },
        memory: Bits {
            known: !31,
            value: !31,
        },
        equals_exit: 0,
        stable_low_bits: 0,
        mask_only: false,
    }];
    let mut budget = 64 * 64;
    finish(&mut states, Bits::default(), 64, &mut budget);
    assert_eq!(states.len(), 65);
    assert_eq!(states.last().unwrap().equals_exit, u64::MAX);
    for a in 0..32u64 {
        for b in 0..32u64 {
            let (mut x, mut y) = (a, b | !31);
            let sum = x.wrapping_add(y);
            for s in &states {
                assert_eq!(x & s.register.known, s.register.value);
                assert_eq!(y & s.memory.known, s.memory.value);
                assert_eq!((y ^ sum) & s.equals_exit, 0);
                (x, y) = ((x & y) << 1, x ^ y);
            }
        }
    }
}

#[test]
fn every_five_bit_snapshot_matches_the_two_simultaneous_updates() {
    let bits = |x: u64| (0..5).map(|i| ((x >> i) & 1u64) as Bit).collect::<Vec<_>>();
    for a in 0..32 {
        for b in 0..32 {
            let mut out = vec![];
            let sum = (a + b) & 31;
            follow(
                &mut Manager::default(),
                bits(a),
                bits(b),
                &bits(sum),
                &mut out,
            )
            .unwrap();
            let (mut x, mut y) = (a, b);
            for s in out {
                assert_eq!((s.register.value, s.memory.value), (x, y));
                assert_eq!(s.equals_exit, !(y ^ sum) & 31);
                assert_eq!(s.stable_low_bits, x.trailing_zeros().min(5) as u8);
                (x, y) = (((x & y) << 1) & 31, x ^ y);
            }
            assert_eq!((x, y), (0, sum));
        }
    }
}
