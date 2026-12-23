use super::*;
use volcanica_x64::decode_typed;

#[test]
fn partial_overwrite_loses_spilled_pointer() {
    let mut state = State::default();
    let ptr = Pointer {
        argument: 0,
        offset: 0,
    };
    state.regs[1] = Some(ptr);
    let mut needs = BTreeMap::new();
    let mut slot = Access {
        preserves_bytes: false,
        source_rva: 0,
        entry_offset: -16,
        bytes: 8,
        read: false,
        write: true,
    };
    let spill = decode_typed(&[0x48, 0x89, 0x0c, 0x24], 0).unwrap();
    state.transfer(&spill, Some(&slot), &mut needs).unwrap();
    assert_eq!(state.spills.get(&-16), Some(&ptr));
    slot.entry_offset = -9;
    slot.bytes = 1;
    let patch = decode_typed(&[0x88, 0x44, 0x24, 7], 0).unwrap();
    state.transfer(&patch, Some(&slot), &mut needs).unwrap();
    assert!(state.spills.is_empty());
    let clear = decode_typed(&[0x89, 0xc1], 0).unwrap();
    state.transfer(&clear, None, &mut needs).unwrap();
    let load = decode_typed(&[0x48, 0x8b, 0x01], 0).unwrap();
    assert!(state.transfer(&load, None, &mut needs).is_err());
}

#[test]
fn all_predecessors_must_agree_on_argument_and_offset() {
    let ptr = Pointer {
        argument: 0,
        offset: 0,
    };
    for other in [
        None,
        ptr.shifted(1),
        Some(Pointer {
            argument: 1,
            offset: 0,
        }),
    ] {
        let mut state = State::default();
        state.regs[1] = Some(ptr);
        state.spills.insert(-16, ptr);
        let mut next = state.clone();
        assert!(!state.meet(&next));
        next.regs[1] = other;
        next.spills.clear();
        assert!(state.meet(&next));
        assert!(state.regs[1].is_none() && state.spills.is_empty());
        assert!(!state.meet(&next));
    }
}

#[test]
fn range_includes_width_and_preserves_write_requirement() {
    let ptr = Pointer {
        argument: 1,
        offset: 0,
    };
    let mut needs = BTreeMap::new();
    ptr.require(&mut needs, 1, true).unwrap();
    ptr.shifted(4088)
        .unwrap()
        .require(&mut needs, 8, false)
        .unwrap();
    assert_eq!(needs[&1].bytes, 4096);
    assert!(needs[&1].writable);
    for offset in [-1, 4089, i32::MAX] {
        assert!(
            ptr.shifted(offset)
                .unwrap()
                .require(&mut needs, 8, false)
                .is_err()
        );
    }
}
