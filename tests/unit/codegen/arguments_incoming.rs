use super::*;

#[test]
fn slot_replay_needs_identical_direct_call_sites() {
    let sites = [Site {
        definition: None,
        handler: None,
        owner: 10,
        pc: 20,
        allocation: None,
        written: 0,
        blocker: Some("unverified caller frame"),
    }];
    let mut calls = BTreeSet::from([(20, Some(80)), (30, None)]);
    assert!(direct_sites_match(&calls, 10, 80, &sites));
    assert!(!direct_sites_match(&calls, 10, 81, &sites));
    calls.insert((40, Some(80)));
    assert!(!direct_sites_match(&calls, 10, 80, &sites));
}

#[test]
fn home_wrapper_copies_only_full_width_volatile_registers() {
    let copy = |bytes: &[u8]| volatile_copy(&volcanica_x64::decode_typed(bytes, 0x1000).unwrap());
    assert!(copy(&[0x49, 0x89, 0xc9]));
    assert!(!copy(&[0x48, 0x89, 0xe1]));
    assert!(!copy(&[0x48, 0x89, 0xcc]));
    assert!(!copy(&[0x48, 0x89, 0xcb]));
    assert!(!copy(&[0x89, 0xca]));
    assert!(!copy(&[0x48, 0x8b, 0x11]));
}

#[test]
fn secondary_caller_requires_exact_internal_branch() {
    let edge = cfg::Edge {
        from_rva: 30,
        kind: EdgeKind::Taken,
        target_rva: Some(50),
        resolution: Resolution::Block,
        target_owner_rva: None,
        slot_rva: None,
    };
    assert!(replayed_branch(&edge, 30, EdgeKind::Taken, 50));
    assert!(!replayed_branch(&edge, 31, EdgeKind::Taken, 50));
    assert!(!replayed_branch(&edge, 30, EdgeKind::Taken, 51));
    assert!(!replayed_branch(&edge, 30, EdgeKind::Jump, 50));
    let mut edge = edge;
    edge.kind = EdgeKind::Call;
    assert!(!replayed_branch(&edge, 30, EdgeKind::Call, 50));
    edge.kind = EdgeKind::Jump;
    edge.resolution = Resolution::OtherRange;
    assert!(!replayed_branch(&edge, 30, EdgeKind::Jump, 50));
}

#[test]
fn plain_v2_replay_needs_all_argument_bytes_at_each_call() {
    let frame = ReplayedCaller {
        handler: None,
        capacity: 40,
        sites: [(10, Some(0xff)), (20, Some(0x7f))].into(),
    };
    assert!(frame.covers_site(10, 5, 0xff));
    assert!(!frame.covers_site(20, 5, 0xff));
    assert!(!frame.covers_site(10, 6, 0xff));
}

#[test]
fn indirect_argument_witness_requires_a_single_relay() {
    let jump = [0xe9, 0xfb, 0, 0, 0];
    assert!(binding::single_relay(0x1000, &jump, 0x1100));
    assert!(!binding::single_relay(0x1000, &jump, 0x1200));
    assert!(!binding::single_relay(
        0x1000,
        &[0xe8, 0xfb, 0, 0, 0],
        0x1100
    ));
    assert!(!binding::single_relay(u32::MAX, &jump, 0xff));
}

#[test]
fn inherited_site_requires_capacity_and_definite_writes() {
    let frame = ReplayedCaller {
        handler: None,
        capacity: 40,
        sites: CallStates::from([(100, Some(0xff)), (110, None)]),
    };
    assert!(frame.covers_site(100, 5, 0xff));
    assert!(!frame.covers_site(100, 6, 0xff));
    assert!(!frame.covers_site(100, 5, 0x100));
    assert!(!frame.covers_site(110, 5, 1));
    assert!(!frame.covers_site(120, 5, 1));
}

#[test]
fn cookie_boundary_limits_the_call_site_even_after_a_full_write() {
    let mut frame = ReplayedCaller {
        handler: Some(0x1000),
        capacity: 32,
        sites: CallStates::from([(100, Some(0xff)), (110, Some(0xf))]),
    };
    assert!(!frame.covers_site(100, 5, 0xff));
    frame.capacity = 40;
    assert!(frame.covers_site(100, 5, 0xff));
    assert!(!frame.covers_site(110, 5, 0xff));
    assert!(!frame.covers_site(120, 5, 0xff));
}

#[test]
fn materialization_requires_full_rip_lea() {
    let target = |bytes: &[u8]| {
        binding::materialized_entry(&cfg::Located {
            rva: 0x1000,
            instruction: volcanica_x64::decode_typed(bytes, 0x1000).unwrap(),
        })
    };
    assert_eq!(target(&[0x48, 0x8d, 5, 0xf9, 0, 0, 0]), Some(0x1100));
    assert_eq!(target(&[0x48, 0x8b, 5, 0xf9, 0, 0, 0]), None);
    assert_eq!(target(&[0x8d, 5, 0xfa, 0, 0, 0]), None);
}
#[test]
fn forwarding_requires_all_bytes() {
    assert!(covers(&[40..44, 48..56], &[41..43, 52..56]));
    assert!(!covers(&[40..44, 48..56], &[41..45, 52..56]));
    assert!(!covers(&[40..44, 48..56], &[]));
}
