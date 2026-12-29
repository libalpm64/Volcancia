use super::*;

const FILTER: [u8; 53] = [
    0x40, 0x55, 0x48, 0x83, 0xec, 0x30, 0x48, 0x8b, 0xea, 0x48, 0x8b, 0x01, 0x8b, 0x10, 0x48, 0x89,
    0x4c, 0x24, 0x28, 0x89, 0x54, 0x24, 0x20, 0x4c, 0x8d, 0x0d, 0x20, 0, 0, 0, 0x4c, 0x8b, 0x45,
    0x70, 0x8b, 0x55, 0x68, 0x48, 0x8b, 0x4d, 0x60, 0xe8, 0xc0, 0xff, 0xff, 0xff, 0x90, 0x48, 0x83,
    0xc4, 0x30, 0x5d, 0xc3,
];

#[test]
fn dispatch_filter_requires_matching_establisher_homes() {
    assert_eq!(decode(&FILTER, 0x1000, 88), Some((0x103e, 0xfee)));
    assert!(decode(&FILTER, 0x1000, 80).is_none());
    let mut shifted = FILTER;
    for i in [33, 36, 40] {
        shifted[i] -= 8;
    }
    assert_eq!(decode(&shifted, 0x1000, 80), Some((0x103e, 0xfee)));
    for i in (0..53).filter(|i| !(26..30).contains(i) && !(42..46).contains(i)) {
        let mut bad = FILTER;
        bad[i] ^= 1;
        assert!(
            decode(&bad, 0x1000, 88).is_none(),
            "unexpected match at {i}"
        );
    }
}

#[test]
fn dispatch_filter_rejects_extra_code_and_wrapped_targets() {
    let mut buf = FILTER.to_vec();
    buf.push(0xcc);
    assert!(decode(&buf, 0x1000, 88).is_some());
    buf.push(0xcc);
    assert!(decode(&buf, 0x1000, 88).is_none());
    assert!(decode(&FILTER[..52], 0x1000, 88).is_none());
    assert!(decode(&FILTER, 0, 88).is_none());
    assert!(decode(&FILTER, u32::MAX - 32, 88).is_none());
    assert!(decode(&FILTER, 0x1000, i32::MAX).is_none());
}

#[test]
fn filter_helper_must_consume_only_staged_bytes_and_end_at_runtime_filter() {
    let edge = |s: &str| ExternalTail {
        site_rva: 0x40,
        target: ExternalTarget::Slot {
            rva: 0x80,
            symbol: Some(s.to_string()),
        },
    };
    let mut fp = Footprint {
        required: 0xff0f,
        open: vec![edge("ucrtbase.dll!_seh_filter_dll")],
        ..Footprint::default()
    };
    assert!(supplied(&fp));
    for mask in [0xffff, 0xff, 0x0f, 0x1ff0f, 0] {
        fp.required = mask;
        assert!(!supplied(&fp));
    }
    fp.required = 0xff0f;
    fp.open.push(edge("ucrtbase.dll!_seh_filter_dll"));
    assert!(!supplied(&fp));
    for invalid in ["ucrtbase.dll!_seh_filter_exe", "other.dll!_seh_filter_dll"] {
        fp.open = vec![edge(invalid)];
        assert!(!supplied(&fp));
    }
}
