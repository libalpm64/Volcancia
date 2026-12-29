use super::*;
use volcanica_x64::decode_typed;

#[path = "../core/split_fixture.rs"]
mod split_fixture;

#[test]
fn split_cr8_requires_non_frame_sources_on_every_path() {
    use split_fixture::CODE;
    let check = |source: [u8; 4]| -> Result<()> {
        let mut file = split_fixture::image();
        file[CODE..CODE + 4].copy_from_slice(&source);
        file[CODE + 4..CODE + 6].copy_from_slice(&[0xeb, 0x3a]);
        file[CODE + 0x40..CODE + 0x44].copy_from_slice(&[0x44, 0x0f, 0x22, 0xc0]);
        let a = Analyzer::new(&file)?;
        let rows = [0x1000, 0x1040, 0x1050].map(|pc| a.map().lookup(pc).unwrap().range);
        let (graph, _) = a.split_chain_slots(&rows)?;
        let u = a.map().lookup(0x1000).unwrap().unwind.as_ref().unwrap();
        Origins::compute(&graph, u, None, &BTreeSet::new(), &BTreeSet::new())?;
        Ok(())
    };
    check([0x44, 0x0f, 0x20, 0xc0]).unwrap();
    check([0x48, 0x31, 0xc0, 0x90]).unwrap();
    let err = check([0x48, 0x89, 0xe0, 0x90]).unwrap_err();
    assert_eq!(err.to_string(), "stack origin in split CR8 write");
}

fn shared_return_image() -> Vec<u8> {
    use split_fixture::{CODE, PDATA};
    let mut file = split_fixture::image();
    file[CODE..CODE + 20].copy_from_slice(&[
        0x48, 0x85, 0xc9, 0x74, 14, // test rcx,rcx; je ret
        0x53, 0x48, 0x83, 0xec, 32, // push rbx; sub rsp,32
        0x4c, 0x8d, 0x5c, 0x24, 32, // lea r11,[rsp+32]
        0x49, 0x8b, 0xe3, 0x5b, 0xc3, // mov rsp,r11; pop rbx; ret
    ]);
    file[CODE + 0x40..CODE + 0x52].fill(0xc3);
    file[PDATA + 4] = 20;
    file[PDATA + 0x58] = 20;
    file
}

fn split_releases(bytes: &[u8]) -> Result<Releases> {
    let a = Analyzer::new(bytes)?;
    let g = a.at(0x1000)?;
    let u = a.map().lookup(0x1000).unwrap().unwind.as_ref().unwrap();
    Ok(Origins::compute(&g, u, None, &BTreeSet::new(), &BTreeSet::new())?.releases)
}

#[test]
fn shared_epilogue_ret_needs_entry_guard_pop_order_and_exact_v2_extent() {
    use split_fixture::{CODE, PDATA};
    let mut file = shared_return_image();
    file[PDATA + 0x40..PDATA + 0x4c]
        .copy_from_slice(&[2, 10, 4, 0, 2, 0x16, 0, 6, 10, 0x32, 6, 0x30]);
    assert_eq!(
        split_releases(&file).unwrap().get(&0x1005),
        Some(&(0x100f, 32))
    );
    for (at, value) in [
        (CODE + 14, 24),   // wrong R11 release address
        (CODE + 18, 0x5e), // wrong POP register
        (PDATA + 0x44, 3), // epilogue starts inside MOV
    ] {
        let mut bad = file.clone();
        bad[at] = value;
        assert!(split_releases(&bad).is_err());
    }
}

#[test]
fn v1_shared_return_requires_guard_and_complete_release() {
    use split_fixture::{CODE, PDATA};
    let mut file = shared_return_image();
    file[PDATA + 0x40..PDATA + 0x48].copy_from_slice(&[1, 10, 2, 0, 10, 0x32, 6, 0x30]);
    assert_eq!(
        split_releases(&file).unwrap().get(&0x1005),
        Some(&(0x100f, 32))
    );
    for (at, value) in [
        (CODE + 1, 0x31),     // xor instead of test
        (CODE + 14, 24),      // wrong allocation
        (CODE + 18, 0x5e),    // wrong register
        (PDATA + 0x45, 0x22), // mismatched unwind allocation
    ] {
        let mut bad = file.clone();
        bad[at] = value;
        assert!(split_releases(&bad).is_err());
    }
}

#[test]
fn atomic_effects_preserve_only_untouched_register_origins() {
    for (bytes, killed) in [
        (&[0xf0, 0x0f, 0xab, 0x0b][..], &[][..]), // lock bts [rbx],ecx
        (&[0xf0, 0x0f, 0xb3, 0x0b], &[]),
        (&[0xf0, 0x0f, 0xbb, 0x0b], &[]),
        (&[0xf0, 0x0f, 0xb1, 0x0b], &[0]),
        (&[0x0f, 0xb1, 0xcb], &[0, 3]),
        (&[0x0f, 0xb0, 0xd5], &[0, 1]), // CH aliases RCX
        (&[0x48, 0x87, 0x0b], &[1]),
        (&[0x48, 0x87, 0xcb], &[1, 3]),
        (&[0xf0, 0x0f, 0xc1, 0x0b], &[1]),
        (&[0x0f, 0xc1, 0xcb], &[1, 3]),
    ] {
        let i = decode_typed(bytes, 0).unwrap();
        let mut state = NonLocal::entry();
        state.step(&i);
        for r in 0..16 {
            assert_eq!(state.has(r), r != 4 && !killed.contains(&r), "{i:?} r{r}");
        }
        if i.operands.iter().any(|op| matches!(op, Memory { .. })) {
            assert!(state.escaped);
            state.step(&decode_typed(&[0x48, 0x8b, 0x13], 0).unwrap());
            assert!(!state.has(2));
        }
    }
}

#[test]
fn split_register_proof_survives_calls_but_requires_every_predecessor() {
    let mut state = NonLocal::unknown();
    state.step(&volcanica_x64::decode_slot(&[0x44, 0x0f, 0x20, 0xc3], 0).unwrap());
    for bytes in [
        &[0xf0, 0x0f, 0xab, 0x0f][..],
        &[0xf3, 0x90],
        &[0xe8, 0, 0, 0, 0],
        &[0xf0, 0x0f, 0xb1, 0x0f],
    ] {
        state.step(&decode_typed(bytes, 0).unwrap());
        assert!(state.has(3));
        assert!(!state.has(0));
    }
    let extend = decode_typed(&[0x0f, 0xb6, 0xc3], 0).unwrap();
    state.step(&extend);
    assert!(state.has(0));
    let mut alias = state;
    alias.step(&decode_typed(&[0x48, 0x89, 0xe3], 0).unwrap());
    assert!(state.merge(alias));
    state.step(&extend);
    assert!(!state.has(0));
}

#[test]
fn partial_writes_cannot_erase_a_frame_origin() {
    for bytes in [
        &[0xb0, 1][..],
        &[0xb4, 1],
        &[0x66, 0xb8, 1, 0],
        &[0x0f, 0x95, 0xc0],
        &[0x30, 0xc0],
    ] {
        let mut state = NonLocal::entry();
        state.step(&decode_typed(&[0x48, 0x89, 0xe0], 0).unwrap());
        state.step(&decode_typed(bytes, 0).unwrap());
        assert!(!state.has(0), "{bytes:?}");
        state.step(&decode_typed(&[0x31, 0xc0], 0).unwrap());
        assert!(state.has(0));
    }
}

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
fn external_qword_fill_needs_a_local_count_and_non_frame_inputs() {
    let located = |rva, bytes: &[u8]| cfg::Located {
        rva,
        instruction: decode_typed(bytes, rva).unwrap(),
    };
    let prefix = [
        located(0, &[0x48, 0x8d, 0x7e, 32]), // lea rdi,[rsi+32]
        located(4, &[0xb9, 12, 0, 0, 0]),    // mov ecx,12
    ];
    let store = decode_typed(&[0xf3, 0x48, 0xab], 9).unwrap();
    let mut external = NonLocal::entry();
    for l in &prefix {
        external.step(&l.instruction);
    }
    assert!(external.external_qword_fill(&prefix, &store));
    assert!(!external.external_qword_fill(&prefix[1..], &store));
    assert!(!external.external_qword_fill(&prefix, &decode_typed(&[0xf3, 0x48, 0xa5], 9).unwrap()));
    for count in [[0xb9, 0, 0, 0, 0], [0xb9, 0, 0, 0, 32], [0xba, 12, 0, 0, 0]] {
        let mut bad = prefix.clone();
        bad[1] = located(4, &count);
        assert!(!external.external_qword_fill(&bad, &store));
    }
    for alias in [[0x48, 0x8b, 0xc4], [0x48, 0x8b, 0xf4]] {
        let mut local = NonLocal::entry();
        local.step(&decode_typed(&alias, 0).unwrap());
        for l in &prefix {
            local.step(&l.instruction);
        }
        let mut merged = external;
        merged.merge(local);
        assert!(!merged.external_qword_fill(&prefix, &store));
    }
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

#[test]
fn scaled_index_preserves_only_proven_origins() {
    // SHR RDX,1 has an implicit count. A scaled LEA has no base.
    let shr = decode_typed(&[0x48, 0xd1, 0xea], 0).unwrap();
    let lea = decode_typed(&[0x48, 0x8d, 0x0c, 0x95, 0, 0, 0, 0], 3).unwrap();
    let store = decode_typed(&[0x89, 0x04, 0x8b], 11).unwrap(); // [rbx+rcx*4]
    let call = decode_typed(&[0xe8, 0, 0, 0, 0], 14).unwrap();
    let mut external = NonLocal::entry();
    external.step(&shr);
    external.step(&lea);
    assert!(external.is_non_local_mem(store.operands[0]));
    let mut local = NonLocal::entry();
    local.step(&decode_typed(&[0x48, 0x89, 0xe2], 0).unwrap()); // mov rdx,rsp
    local.step(&shr);
    local.step(&lea);
    assert!(!local.has(2) && !local.has(1));
    let mut joined = external;
    assert!(joined.merge(local));
    assert!(!joined.is_non_local_mem(store.operands[0]));
    external.step(&call);
    joined.step(&call);
    assert!(external.has(0) && !external.escaped);
    assert!(!joined.has(0) && joined.escaped);
}

#[test]
fn implicit_extensions_and_multiply_follow_their_sources() {
    let mut state = NonLocal::entry();
    state.step(&decode_typed(&[0x48, 0x89, 0xe2], 0).unwrap()); // mov rdx,rsp
    state.step(&decode_typed(&[0x66, 0x99], 0).unwrap()); // cwd keeps upper bits
    assert!(!state.has(2));
    state.step(&decode_typed(&[0x48, 0x99], 0).unwrap()); // cqo overwrites rdx
    assert!(state.has(2));
    state.step(&decode_typed(&[0x48, 0x89, 0xe0], 0).unwrap()); // mov rax,rsp
    state.step(&decode_typed(&[0x48, 0x98], 0).unwrap()); // cdqe
    state.step(&decode_typed(&[0x99], 0).unwrap()); // cdq
    assert!(!state.has(0) && !state.has(2) && state.has(3));
    state.step(&decode_typed(&[0x48, 0x0f, 0xaf, 0xd3], 0).unwrap()); // imul rdx,rbx
    assert!(!state.has(2));
    state.step(&decode_typed(&[0x48, 0x6b, 0xd3, 3], 0).unwrap()); // imul rdx,rbx,3
    assert!(state.has(2));
    state.step(&decode_typed(&[0x48, 0x6b, 0xd0, 3], 0).unwrap()); // imul rdx,rax,3
    assert!(!state.has(2));
    state.escaped = true;
    state.step(&decode_typed(&[0x48, 0x6b, 0x1b, 3], 0).unwrap()); // imul rbx,[rbx],3
    assert!(!state.has(3));
}

#[test]
fn joined_barriers_preserve_only_unaffected_registers() {
    let mut state = State([Some(32); 16]);
    let mut nl = NonLocal::entry();
    for bytes in [&[0x0f, 0xae, 0xe8][..], &[0x0f, 0x31]] {
        let loc = cfg::Located {
            rva: 0,
            instruction: decode_typed(bytes, 0).unwrap(),
        };
        state.step(&loc, None, None).unwrap();
        nl.step(&loc.instruction);
        assert_eq!(state.0[3], Some(32));
        assert!(nl.has(3));
    }
    assert_eq!((state.0[0], state.0[2]), (None, None));
    assert!(!nl.has(0) && !nl.has(2));
    let origins = Origins {
        slots: BTreeMap::new(),
        non_local: BTreeSet::new(),
        ranged: BTreeMap::new(),
        releases: Releases::new(),
    };
    let pending = Saves::from([(22, (32, 16))]);
    for (modrm, allowed) in [(0xf0, false), (0xc6, true)] {
        let loc = cfg::Located {
            rva: 0,
            instruction: decode_typed(&[0x66, 0x0f, 0x3a, 0x0c, modrm, 1], 0).unwrap(),
        };
        assert_eq!(
            origins.transparent(&loc, &pending, &BTreeSet::from([32, 40]), 64),
            allowed
        );
    }
}

#[test]
fn joined_probe_preserves_only_existing_argument_facts_at_the_proved_call() {
    let call = cfg::Located {
        rva: 0x1005,
        instruction: decode_typed(&[0xe8, 0, 0, 0, 0], 0x1005).unwrap(),
    };
    let probe = allocate::Probe {
        call: 0x1005,
        subtract: 0x100a,
        bytes: 48,
    };
    let mut before = NonLocal::entry();
    before.set(8, false);
    let mut probed = before;
    probed.visit(&call, Some(probe));
    assert!(!probed.escaped);
    for r in 0..16 {
        assert_eq!(probed.has(r), before.has(r) && !matches!(r, 10 | 11));
    }
    let mut escaped = before;
    escaped.escaped = true;
    escaped.visit(&call, Some(probe));
    assert!(escaped.escaped);
    for other in [
        None,
        Some(allocate::Probe {
            call: 0x1000,
            ..probe
        }),
    ] {
        let mut ordinary = before;
        ordinary.visit(&call, other);
        assert!(ordinary.escaped);
        for r in [0, 1, 2, 8, 9, 10, 11] {
            assert!(!ordinary.has(r));
        }
    }
}
