fn inst(pc: u32, bytes: &[u8]) -> cfg::Located {
    cfg::Located {
        rva: pc,
        instruction: volcanica_x64::decode_typed(bytes, pc).unwrap(),
    }
}
fn seeded() -> State {
    let mut s = State::default();
    block_input(&mut s, 10);
    transfer(&mut s, &inst(10, &[0x48, 0x8b, 0x03])); // rax = [rbx]
    transfer(&mut s, &inst(13, &[0x48, 0x89, 0xd9])); // rcx = rbx
    s
}
#[test]
fn indirect_setup_recovers_receiver_and_context_without_claiming_arity() {
    let mut s = seeded();
    transfer(&mut s, &inst(16, &[0xb2, 0x2a]));
    transfer(&mut s, &inst(18, &[0x4c, 0x8b, 0x40, 0x28]));
    let c = describe(&s, &inst(22, &[0xff, 0x50, 0x20]));
    assert_eq!(c.receiver, Some("rcx"));
    assert_eq!(c.table_load.unwrap().site, 10);
    assert_eq!(c.slot.unwrap().offset, 32);
    assert_eq!(c.arguments[2].same_table_offset, Some(40));
    let byte = c.arguments[1].setup.unwrap();
    assert_eq!((byte.bits, byte.immediate), (8, Some(42)));
    assert_eq!(c.stack_argument_bound, None);
}
#[test]
fn ambiguous_receivers_and_partial_clobbers_lose_evidence() {
    let mut a = seeded();
    let mut b = a;
    transfer(&mut b, &inst(16, &[0x48, 0x89, 0xf1]));
    let call = inst(25, &[0xff, 0x50, 0x20]);
    assert!(join(&mut a, &b));
    assert_eq!(describe(&a, &call).receiver, None);
    assert!(!join(&mut a, &b));
    transfer(&mut a, &inst(20, &[0xb0, 0x01]));
    assert!(describe(&a, &call).table_load.is_none());
}
#[test]
fn register_dispatch_keeps_slot_until_next_call() {
    let mut s = seeded();
    transfer(&mut s, &inst(16, &[0x48, 0x8b, 0x40, 0x18]));
    let call = inst(20, &[0xff, 0xd0]);
    let c = describe(&s, &call);
    assert_eq!(c.receiver, Some("rcx"));
    assert_eq!(c.slot.unwrap().offset, 24);
    transfer(&mut s, &call);
    assert!(describe(&s, &call).slot.is_none());
}

#[test]
fn setup_union_requires_a_write_on_every_path() {
    let mut s = seeded();
    let other = s;
    transfer(&mut s, &inst(16, &[0xb2, 0x01]));
    let call = inst(29, &[0xff, 0x50, 0x20]);
    for pc in 17..20 {
        let mut path = other;
        transfer(&mut path, &inst(pc, &[0xb2, 0x02]));
        join(&mut s, &path);
    }
    let a = &describe(&s, &call).arguments[1];
    assert_eq!(a.alternatives.len(), 4);
    assert!(a.setup.is_none());
    let mut overflow = s;
    let mut path = other;
    transfer(&mut path, &inst(25, &[0xb2, 0x03]));
    join(&mut overflow, &path);
    assert_eq!(overflow[2].writes, [None; 4]);
    join(&mut s, &other);
    assert_eq!(s[2].writes, [None; 4]);
}
#[test]
fn high_byte_kills_dispatch_and_duplicate_receiver_is_ambiguous() {
    let mut s = seeded();
    let call = inst(30, &[0xff, 0x50, 0x20]);
    transfer(&mut s, &inst(16, &[0x48, 0x89, 0xda]));
    assert!(describe(&s, &call).receiver.is_none());
    transfer(&mut s, &inst(20, &[0xb4, 0x01]));
    // The displacement remains encoded, but RAX no longer names the table.
    let changed = describe(&s, &call);
    assert!(changed.table_load.is_none());
    assert!(changed.receiver.is_none());
    assert_eq!(changed.slot.unwrap().offset, 32);
}
