use super::*;

#[test]
fn masked_pair_requires_owned_inputs_and_two_distinct_sinks() {
    let frame = Frame {
        allocation: 32,
        saved: vec![5],
        frame_pointer: Some(-8),
        frame_offset: 0,
        prologue: vec![Code {
            end_offset: 13,
            op: Operation::Save {
                register: 3,
                offset: 72,
            },
        }],
    };
    let bytes = [
        0x8b, 0x45, 32, 0x48, 0x8d, 0x4d, 16, 0x48, 0xc1, 0xe0, 32, 0x48, 0x33, 0x45, 32, 0x48,
        0x33, 0x45, 16, 0x48, 0x33, 0xc1, 0x48, 0xb9, 255, 255, 255, 255, 255, 255, 0, 0, 0x48,
        0x23, 0xc1, 0x48, 0xb9, 33, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x3b, 0xc3, 0x48, 0x0f, 0x44, 0xc1,
        0x48, 0x89, 5, 32, 0, 0, 0, 0x48, 0x8b, 0x5c, 0x24, 72, 0x48, 0xf7, 0xd0, 0x48, 0x89, 5, 9,
        0, 0, 0, 0x48, 0x83, 0xc4, 32, 0x5d, 0xc3,
    ];
    let check = |bytes: &[u8], slot| {
        let mut code = vec![];
        let mut at = 0;
        while at < bytes.len() {
            let instruction = volcanica_x64::decode_typed(&bytes[at..], at as u32).unwrap();
            let len = instruction.len;
            code.push(cfg::Located {
                rva: at as u32,
                instruction,
            });
            at += usize::from(len);
        }
        scalar_mix(&frame, slot, &code[..12], &code[12..])
    };
    assert!(check(&bytes, 8).is_some());
    assert!(check(&bytes, 0).is_none());
    for (offset, value) in [
        (2, 40),
        (14, 16),
        (24, 0),
        (bytes.len() - 10, 17),
        (bytes.len() - 2, 0x5b),
    ] {
        let mut bad = bytes;
        bad[offset] = value;
        assert!(check(&bad, 8).is_none(), "{offset}");
    }
}

#[test]
fn conditional_join_checks_every_origin() {
    use Origin::*;
    let frame = Frame {
        allocation: 48,
        saved: vec![3],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let local = Stack(-24);
    assert_eq!(local.merge(Stack(-16), &frame, false), Mixed);
    let choice = local.merge(Stack(-16), &frame, true);
    assert_eq!(choice, PairedChoice);
    let possible = local.merge(Other, &frame, true);
    assert_eq!(possible, MaybeStack(-24));
    assert_eq!(possible.merge(local, &frame, true), possible);
    assert_eq!(possible.merge(Stack(-16), &frame, true), PairedChoice);
    assert_eq!(possible.offset(1).unwrap(), Mixed);
    assert_eq!(choice.merge(Other, &frame, true), choice);
    for bad in [Stack(-57), Stack(-8), Stack(0), Stack(40), Mixed] {
        assert_eq!(choice.merge(bad, &frame, true), Mixed);
    }
    assert_eq!(choice.offset(1).unwrap(), Mixed);
}
