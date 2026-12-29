use super::*;

const CHILD: RuntimeFunction = RuntimeFunction {
    begin_rva: 0x2000,
    end_rva: 0x2040,
    unwind_rva: 0x3000,
};

fn site(bytes: &[u8]) -> Located {
    Located {
        rva: CHILD.begin_rva,
        instruction: decode_typed(bytes, CHILD.begin_rva).unwrap(),
    }
}

#[test]
fn secondary_rip_field_must_be_an_exact_non_stack_read() {
    let rows = [CHILD];
    for bytes in [
        [0x48, 0x8d, 0x0d, 0x40, 0, 0, 0],
        [0x48, 0x8b, 0x05, 0x40, 0, 0, 0],
        [0x48, 0x39, 0x05, 0x40, 0, 0, 0],
    ] {
        let loc = site(&bytes);
        assert!(secondary_disp32(&loc, &bytes, &[], &rows));
        for at in 0..bytes.len() {
            let mut changed = bytes;
            changed[at] ^= 1;
            assert!(!secondary_disp32(&loc, &changed, &[], &rows));
        }
    }
    for bytes in [
        [0x48, 0x8b, 0x05, 0, 0, 0, 0],    // owned code
        [0x48, 0x8b, 0x25, 0x40, 0, 0, 0], // RSP write
        [0x48, 0x89, 0x05, 0x40, 0, 0, 0], // store
        [0x48, 0x8b, 0x81, 0x40, 0, 0, 0], // ordinary displacement
    ] {
        assert!(!secondary_disp32(&site(&bytes), &bytes, &[], &rows));
    }
}

#[test]
fn secondary_transfer_requires_the_proven_destination() {
    for (bytes, kind, resolution) in [
        (
            &[0x0f, 0x84, 4, 0, 0, 0][..],
            EdgeKind::Taken,
            Resolution::Block,
        ),
        (
            &[0xe8, 0x40, 0, 0, 0],
            EdgeKind::Call,
            Resolution::OtherRange,
        ),
    ] {
        let loc = site(bytes);
        let mut edges = [Edge {
            from_rva: loc.rva,
            kind,
            target_rva: loc.instruction.direct_target(),
            resolution,
            target_owner_rva: None,
            slot_rva: None,
        }];
        assert!(secondary_disp32(&loc, bytes, &edges, &[CHILD]));
        assert!(!secondary_disp32(&loc, bytes, &[], &[CHILD]));
        edges[0].resolution = Resolution::UnvisitedTarget;
        assert!(!secondary_disp32(&loc, bytes, &edges, &[CHILD]));
        edges[0].resolution = resolution;
        edges[0].target_rva = Some(0x2010);
        assert!(!secondary_disp32(&loc, bytes, &edges, &[CHILD]));
    }
}
