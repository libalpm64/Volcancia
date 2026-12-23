use super::*;
use volcanica_x64::decode_typed;

#[test]
fn implicit_word_store_needs_an_external_destination_on_every_path() {
    let store = decode_typed(&[0x66, 0xf3, 0xab], 0).unwrap();
    let mut entry = NonLocal::entry();
    entry.step(&decode_typed(&[0x48, 0x8d, 0x7b, 12], 0).unwrap());
    assert!(entry.external_word_store(&store));
    assert!(!entry.external_word_store(&decode_typed(&[0x66, 0xf3, 0xa5], 0).unwrap()));
    let mut alias = NonLocal::entry();
    alias.step(&decode_typed(&[0x48, 0x8d, 0x7c, 0x24, 8], 0).unwrap());
    entry.merge(alias);
    assert!(!entry.external_word_store(&store));
}

#[test]
fn cache_hints_and_compare_exchange_preserve_unrelated_origins() {
    let mut state = State(std::array::from_fn(|n| Some(n as i64 * 8)));
    let mut expected = state.0;
    for (bytes, killed) in [
        (&[0x0f, 0x0d, 0x08][..], &[][..]),      // prefetchw [rax]
        (&[0x0f, 0xb3, 0xcb], &[3]),             // btr ebx,ecx
        (&[0xf2, 0x0f, 0x2d, 0xd1], &[2]),       // cvtsd2si edx,xmm1
        (&[0x66, 0x0f, 0x51, 0xf0], &[]),        // sqrtpd xmm6,xmm0
        (&[0x0f, 0x18, 0x08][..], &[][..]),      // prefetcht0 [rax]
        (&[0x0f, 0x18, 0x13], &[]),              // prefetcht1 [rbx]
        (&[0xf0, 0x4c, 0x0f, 0xb1, 0x2b], &[0]), // lock cmpxchg [rbx],r13
        (&[0x48, 0x0f, 0xb1, 0xd3], &[0, 3]),    // cmpxchg rbx,rdx
        (&[0x40, 0x0f, 0xb0, 0xd5], &[0, 5]),    // cmpxchg bpl,dl
    ] {
        let loc = cfg::Located {
            rva: 0,
            instruction: decode_typed(bytes, 0).unwrap(),
        };
        state.step(&loc, None, None).unwrap();
        for &id in killed {
            expected[id] = None;
        }
        assert_eq!(state.0, expected, "{bytes:x?}");
    }
}

#[test]
fn interleaved_writes_require_a_saved_destination() {
    let origins = Origins {
        slots: BTreeMap::from([(10, 32)]),
        non_local: BTreeSet::new(),
        ranged: BTreeMap::new(),
        releases: Releases::new(),
    };
    for (bytes, allowed) in [
        (&[0x0f, 0xb3, 0xcb][..], false),   // pending RBX
        (&[0x0f, 0xab, 0xc8], true),        // volatile EAX
        (&[0x0f, 0xab, 0x08], false),       // indexed bit in memory
        (&[0x66, 0x0f, 0x51, 0xf0], false), // pending XMM6
        (&[0x66, 0x0f, 0x51, 0xc6], true),  // XMM6 source
    ] {
        let loc = cfg::Located {
            rva: 10,
            instruction: decode_typed(bytes, 10).unwrap(),
        };
        assert_eq!(
            origins.transparent(
                &loc,
                &Saves::from([(3, (0, 20)), (22, (16, 26))]),
                &BTreeSet::new(),
                64
            ),
            allowed
        );
    }
}

#[test]
fn non_local_interleaved_stores_require_local_only_saves_and_no_escape() {
    let mut nl = NonLocal::entry();
    let store_rcx = decode_typed(&[0x48, 0x89, 0x41, 0x08], 10).unwrap(); // mov [rcx+8], rax
    assert!(nl.is_non_local_mem(store_rcx.operands[0]));
    nl.step(&store_rcx);
    assert!(!nl.escaped);

    let lea_rsp = decode_typed(&[0x48, 0x8d, 0x54, 0x24, 0x08], 14).unwrap(); // lea rdx, [rsp+8]
    nl.step(&lea_rsp);
    assert!(!nl.has(2));
    let store_rdx = decode_typed(&[0x48, 0x89, 0x11], 19).unwrap(); // mov [rcx], rdx
    nl.step(&store_rdx);
    assert!(nl.escaped);
    let reload_rcx = decode_typed(&[0x48, 0x8b, 0x09], 22).unwrap(); // mov rcx, [rcx]
    nl.step(&reload_rcx);
    assert!(!nl.has(1));

    let origins = Origins {
        slots: BTreeMap::new(),
        non_local: BTreeSet::from([10]),
        ranged: BTreeMap::new(),
        releases: Releases::new(),
    };
    let loc = cfg::Located {
        rva: 10,
        instruction: store_rcx,
    };
    assert!(origins.transparent(&loc, &Saves::new(), &BTreeSet::from([0, 8, 56]), 64));
    assert!(origins.transparent(&loc, &Saves::new(), &BTreeSet::from([72]), 64));
    assert!(!origins.transparent(&loc, &Saves::new(), &BTreeSet::from([104]), 64));
}
