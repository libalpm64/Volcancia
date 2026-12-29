use super::*;

#[test]
fn cleanup_wrapper_has_exactly_two_relative_calls() {
    let base = 0x1000_0000;
    assert_eq!(
        gs_fh3_calls(base, &GS_FH3).unwrap(),
        (base + 56, base + 110)
    );
    for i in 0..GS_FH3.len() {
        let mut bytes = GS_FH3;
        bytes[i] ^= 1;
        assert_eq!(
            gs_fh3_calls(base, &bytes).is_ok(),
            (52..56).contains(&i) || (106..110).contains(&i),
            "{i}"
        );
    }
}

#[test]
fn region_checkers_only_allow_the_transfer_displacement_to_change() {
    for (code, end) in [
        (&REGISTER_WRAPPER[..], 19),
        (&HOMED_WRAPPER[..], 48),
        (&HOMED_CHECKER[..], 243),
        (&TAIL_CHECKER[..], 99),
    ] {
        assert_eq!(handler_target(0, code, code, end).unwrap(), end as u32);
        for i in 0..code.len() {
            let mut changed = code.to_vec();
            changed[i] ^= 1;
            assert_eq!(
                handler_target(0, &changed, code, end).is_ok(),
                (end - 4..end).contains(&i)
            );
        }
        assert!(handler_target(u32::MAX, code, code, end).is_err());
    }
}

#[test]
fn adapter_requires_full_body() {
    let mut late = ADAPTER;
    late[97..119].copy_from_slice(&LATE_ENTRY);
    for body in [ADAPTER, late] {
        assert_eq!(adapter_calls(0, &body).unwrap(), [66, 79, 88, 124, 169]);
        for i in 0..body.len() {
            let mut changed = body;
            changed[i] ^= 1;
            assert_eq!(
                adapter_calls(0, &changed).is_ok(),
                [66, 79, 88, 124, 169]
                    .iter()
                    .any(|&end| (end - 4..end).contains(&i))
            );
        }
        assert!(adapter_calls(u32::MAX, &body).is_err());
    }
    late[97..101].copy_from_slice(&ADAPTER[97..101]);
    assert!(adapter_calls(0, &late).is_err());
}

#[test]
fn fh4_pc_boundaries_and_states() {
    let check = |fields: &[u32]| {
        let mut fields = fields.iter().copied();
        verify_ips(
            100,
            &BTreeSet::from([100, 105, 108]),
            2,
            || fields.next().context("truncated"),
            |_| false,
        )
    };
    assert!(check(&[3, 0, 0, 5, 2, 3, 0]).is_ok());
    for bad in [
        &[1, 1, 0][..],
        &[1, 5, 3],
        &[2, 5, 1, 0, 1],
        &[1, u32::MAX, 1],
        &[1, 5],
        &[4],
    ] {
        assert!(check(bad).is_err());
    }
}
#[test]
fn fh4_fields() {
    for n in 0..4 {
        let v = (1u32 << (7 * (n + 1))) - 1;
        let b = ((v << (n + 1)) | ((1 << n) - 1)).to_le_bytes();
        assert_eq!(unpack(&b).unwrap(), (v, n + 1));
        assert!(unpack(&b[..n]).is_err());
    }
    assert_eq!(unpack(&[15, 1, 2, 3, 4]).unwrap(), (0x04030201, 5));
    assert!(unpack(&[31, 0, 0, 0, 0]).is_err());
}

#[test]
fn call_checker_requires_complete_frame_and_checked_transfer() {
    let mut body = CALL_CHECKER;
    body[86..90].copy_from_slice(&(-96i32).to_le_bytes());
    assert_eq!(checker_call(100, &body).unwrap(), 94);
    assert!(checker_call(0, &body).is_err());
    assert!(checker_call(u32::MAX, &body).is_err());
    assert!(checker_call(100, &body[..94]).is_err());
    for i in 0..body.len() {
        let mut changed = body;
        changed[i] ^= 1;
        if !(86..90).contains(&i) {
            assert!(checker_call(100, &changed).is_err(), "byte {i}");
        }
    }
}

#[path = "cfg_fh3_gs.rs"]
mod fh3_gs;

#[test]
fn fh4_final_threshold_needs_a_matching_state_zero_table() {
    let check = |fields: &[u32], proven: u32| {
        let mut words = fields.iter().copied();
        verify_ips(
            100,
            &BTreeSet::from([100, 105, 110, 132]),
            2,
            || words.next().context("truncated"),
            |pc| pc == proven,
        )
    };
    let map = check(&[2, 0, 0, 12, 1], 112).unwrap();
    assert_eq!(map.get(&112), Some(&Some(0)));
    assert!(check(&[2, 0, 0, 12, 1], 116).is_err());
    for bad in [
        &[2, 0, 0, 16, 1][..], // second table word
        &[2, 0, 0, 12, 0],     // inactive
        &[2, 0, 0, 12, 2],
        &[2, 0, 0, 12, 3],
        &[3, 0, 0, 12, 1, 20, 0], // not the final threshold
        &[2, 0, 0, 12],
    ] {
        assert!(check(bad, 112).is_err(), "{bad:?}");
    }
}
