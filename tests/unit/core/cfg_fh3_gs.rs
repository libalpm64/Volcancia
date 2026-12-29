use super::*;
#[path = "split_fixture.rs"]
mod pe;

fn fixture() -> Vec<u8> {
    // Reuse the two-section PE layout with a single runtime owner.
    let mut file = pe::image();
    file[pe::CODE..pe::PDATA].fill(0xcc);
    file[pe::PDATA..].fill(0);
    let opt = pe::SECTION - 240;
    for (at, words) in [
        (opt + 112 + 3 * 8, &[0x2000u32, 12][..]),
        (opt + 112 + 8, &[0x2100, 40]),
        (0x400, &[0x1000, 0x100a, 0x2040]),
        (0x448, &[0x1040, 0x2060, 0x32]),
        (0x460, &[0x19930522, 1, 0x2090, 0, 0, 2, 0x20a0, 40, 0, 1]),
        (0x490, &[u32::MAX, 0]),
        (0x4a0, &[0x1000, u32::MAX, 0x1004, 0]),
        (0x500, &[0x2140, 0, 0, 0x2160, 0x2140]),
        (0x540, &[0x2180]),
    ] {
        for (i, n) in words.iter().enumerate() {
            file[at + i * 4..at + i * 4 + 4].copy_from_slice(&n.to_le_bytes());
        }
    }
    file[0x560..0x570].copy_from_slice(b"VCRUNTIME140.dll");
    file[0x582..0x594].copy_from_slice(b"__CxxFrameHandler3");
    file[0x440..0x448].copy_from_slice(&[0x19, 4, 1, 0, 4, 0x62, 0, 0]);
    file[0x200..0x20a].copy_from_slice(&[0x48, 0x83, 0xec, 56, 0x90, 0x48, 0x83, 0xc4, 56, 0xc3]);
    file[0x240..0x2bf].copy_from_slice(&GS_WRAPPER);
    file[0x2d0..0x32f].copy_from_slice(&CALL_CHECKER);
    file[0x340..0x35e].copy_from_slice(&[
        0x48, 0x3b, 0x0d, 0, 0, 0, 0, 0x75, 0x10, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1, 0xff,
        0xff, 0x75, 1, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9, 2, 0, 0, 0,
    ]);
    file[0x390..0x396].copy_from_slice(&[0xff, 0x25, 0, 0, 0, 0]);
    for (end, dest) in [
        (0x1040 + 56, 0x10d0u32),
        (0x1040 + 100, 0x1190),
        (0x10d0 + 90, 0x1140),
        (0x1147, 0x21c0),
        (0x1196, 0x2140),
    ] {
        let at = (end - 0xe00) as usize;
        file[at - 4..at].copy_from_slice(&(dest - end).to_le_bytes());
    }
    file
}

fn proof(bytes: &[u8]) -> Result<SourceHandler> {
    let a = Analyzer::new(bytes)?;
    let row = a.map().functions[0].range;
    let (_, _, p) = a.relative_eh_with_switches(row, &mut |_, _, _, _| Ok(()))?;
    Ok(p)
}

fn live_chain() -> Vec<u8> {
    let mut file = fixture();
    let opt = pe::SECTION - 240;
    let data = pe::SECTION + 80;
    file.resize(0x800, 0);
    file[0x86..0x88].copy_from_slice(&3u16.to_le_bytes());
    for (at, n) in [
        (opt + 56, 0x4000u32),
        (opt + 116 + 3 * 8, 24),
        (data + 8, 0x200),
        (data + 12, 0x3000),
        (data + 16, 0x200),
        (data + 20, 0x600),
        (data + 36, 0xc000_0040),
        (0x40c, 0x1010),
        (0x410, 0x1012),
        (0x414, 0x2020),
        (0x420, 0x21),
        (0x44c, 0x3000),
    ] {
        file[at..at + 4].copy_from_slice(&n.to_le_bytes());
    }
    file.copy_within(0x400..0x40c, 0x424);
    file.copy_within(0x460..0x488, 0x600);
    file[0x210..0x212].copy_from_slice(&[0x90, 0xc3]);
    file
}

#[test]
fn writable_fh3_identity_binds_each_member_and_keeps_live_state_opaque() {
    let mut bytes = live_chain();
    // A malformed snapshot can neither manufacture entry points nor
    // authorize a relocation. Only the original live reader gets this map.
    bytes[0x604..0x628].fill(0xff);
    let a = Analyzer::new(&bytes).unwrap();
    let root = a.map().functions[0].range;
    let child = a.map().functions[1].range;
    assert!(proof(&bytes).is_err());
    assert!(a.relocation_graph(child.begin_rva).is_err());
    assert!(a.source_eh_graph(root).is_err());
    for row in [root, child] {
        let (id, g) = a.fh3_source_graph(row).unwrap();
        assert_eq!((id.row(), id.root()), (row, root));
        assert_eq!((id.info_rva(), id.handler_rva()), (0x3000, 0x1040));
        assert!(g.exception.is_none() && g.issues.is_empty() && g.unvisited.is_empty());
        assert_eq!(g.blocks.len(), 1);
        id.check_bytes(row.begin_rva, id.source_bytes()).unwrap();
        assert!(
            id.check_bytes(row.begin_rva + 1, id.source_bytes())
                .is_err()
        );
        assert!(
            id.check_bytes(row.begin_rva, &id.source_bytes()[1..])
                .is_err()
        );
        let mut altered = id.source_bytes().to_vec();
        altered[0] ^= 1;
        assert!(id.check_bytes(row.begin_rva, &altered).is_err());
    }
    let forged = RuntimeFunction {
        end_rva: child.end_rva + 1,
        ..child
    };
    assert!(a.fh3_source_identity(forged).is_err());
}

#[test]
fn writable_fh3_identity_requires_trusted_dispatch_and_exact_ancestry() {
    let bytes = live_chain();
    for (at, value) in [
        (pe::SECTION + 39, 0xe0),  // writable code
        (pe::SECTION + 79, 0xc0),  // writable directory and chain
        (pe::SECTION + 119, 0x40), // ordinary immutable descriptor
        (pe::SECTION + 119, 0xe0), // executable descriptor
        (0x428, 9),                // parent extent mismatches directory
        (0x423, 5),                // different frame register
        (0x600, 0),                // wrong personality magic
        (0x240, 0),                // wrapper
        (0x2d0, 0),                // checker
        (0x593, b'2'),             // wrong import
        (0x450, 0x3a),             // cookie outside frame
    ] {
        let mut bad = bytes.clone();
        bad[at] = value;
        let a = Analyzer::new(&bad).unwrap();
        let child = a.map().functions[1].range;
        assert!(a.fh3_source_identity(child).is_err(), "{at:#x}");
    }
}

#[test]
fn live_fh3_rejects_loader_mutations_in_code_or_ownership() {
    for pc in [
        0x1000u32, 0x100d, 0x1041, 0x10df, 0x1143, 0x1190, 0x2007, 0x2023, 0x204c,
    ] {
        let mut file = live_chain();
        for (at, n) in [
            (pe::SECTION - 240 + 112 + 5 * 8, 0x21e0),
            (pe::SECTION - 240 + 116 + 5 * 8, 12),
            (0x5e0, pc & !0xfff),
            (0x5e4, 12),
            (0x5e8, 0xa000 | (pc & 0xfff)),
        ] {
            file[at..at + 4].copy_from_slice(&n.to_le_bytes());
        }
        let a = Analyzer::new(&file).unwrap();
        let child = a.map().functions[1].range;
        assert!(a.fh3_source_identity(child).is_err(), "{pc:#x}");
    }
}

#[test]
fn imported_fh3_through_shared_wrapper_keeps_both_descriptors() {
    let bytes = fixture();
    let p = proof(&bytes).unwrap();
    let c = p.cookie.unwrap();
    assert_eq!((c.slot, c.handler_rva, c.cookie_rva), (48, 0x1040, 0x21c0));
    let m = p.fh3.unwrap();
    assert_eq!(m.unwind_slot(), 40);
    let relocated = m.relocate(0x4000, 0x5000).unwrap();
    let word =
        |offset: usize| u32::from_le_bytes(relocated[offset..offset + 4].try_into().unwrap());
    assert_eq!(word(12), 0x5014);
    assert_eq!(word(16), 0x32);
    assert_eq!(word(44), 0x503c);
    assert_eq!(word(60), 0x4000);
    let a = Analyzer::new(&bytes).unwrap();
    let row = a.map().functions[0].range;
    assert!(a.relative_eh_graph(row).is_err());
    assert!(a.source_eh_graph(row).is_err());
}

fn source_child(file: &[u8]) -> Graph {
    let a = Analyzer::new(file).unwrap();
    a.fh3_source_graph(a.map().functions[1].range).unwrap().1
}

#[test]
fn source_leaders_include_independent_incoming_branches_only() {
    let mut file = live_chain();
    file[0x204..0x206].copy_from_slice(&[0xeb, 0x0b]); // branch to child+1
    file[0x210] = 0xc3;
    let a = Analyzer::new(&file).unwrap();
    let child = a.map().functions[1].range;
    let (id, g) = a.fh3_source_graph(child).unwrap();
    assert_eq!(id.leaders(), &BTreeSet::from([0x1011]));
    assert!(g.unvisited.is_empty() && g.issues.is_empty());
    assert!(g.blocks.iter().all(|b| b.edges.is_empty()));
    file[0x205] = 0x0a; // only the row entry remains witnessed
    let a = Analyzer::new(&file).unwrap();
    let (id, g) = a.fh3_source_graph(child).unwrap();
    assert!(id.leaders().is_empty());
    assert_eq!(g.unvisited[0].begin_rva, 0x1011);
}

#[test]
fn source_alignment_must_decode_as_complete_canonical_nops() {
    let mut file = live_chain();
    file[0x410] = 0x20;
    file[0x210] = 0xc3;
    file[0x211..0x220].copy_from_slice(&[
        0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0, 0x0f, 0x1f, 0x80, 0, 0, 0, 0,
    ]);
    let g = source_child(&file);
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    assert_eq!(g.instructions().count(), 3);
    assert!(g.blocks[0].edges.is_empty());
    file[0x211] = 0xcc;
    assert!(!source_child(&file).unvisited.is_empty());
    file[0x211..0x220].fill(0x90);
    file[0x410] = 0x1f;
    assert!(!source_child(&file).unvisited.is_empty());
}

#[test]
fn source_switch_leaders_do_not_close_the_indirect_transfer() {
    let mut file = live_chain();
    file[0x410] = 0x32;
    file[0x210..0x232].copy_from_slice(&[
        0x85, 0xc9, 0x74, 0x1d, // test ecx,ecx; je return
        0x48, 0x8d, 0x15, 0xe5, 0xef, 0xff, 0xff, // lea rdx,[image]
        0x0f, 0xb6, 0x84, 0x0a, 0xf0, 0x20, 0, 0, // movzx eax,[rdx+rcx+20f0h]
        0x48, 0x8d, 0x84, 0x02, 0x2d, 0x10, 0, 0, // lea rax,[rdx+rax+102dh]
        0xff, 0xe0, 0xeb, 2, 0xeb, 0, 0xc3,
    ]);
    file[0x4f0] = 2;
    let a = Analyzer::new(&file).unwrap();
    let row = a.map().functions[1].range;
    let (id, g) = a.fh3_source_graph(row).unwrap();
    assert_eq!(id.leaders(), &BTreeSet::from([0x102d, 0x102f]));
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    assert!(g.edges().any(|e| e.from_rva == 0x102b
        && e.resolution == Resolution::Indirect
        && e.target_rva.is_none()));
    for pc in [0x102d, 0x102f] {
        assert!(g.blocks.iter().any(|b| b.begin_rva == pc));
    }
    for (at, value) in [
        (0x4f0, 1),
        (0x4f1, 1),
        (0x217, 0xe6),
        (0x21c, 0xbe),
        (0x227, 0x2c),
        (0x22e, 1),
    ] {
        let mut bad = file.clone();
        bad[at] = value;
        assert!(!source_child(&bad).unvisited.is_empty(), "{at:#x}");
    }
    file[0x4f1] = 2; // each case now occupies two table positions
    assert!(source_child(&file).unvisited.is_empty());
    file[0x220] = 0x30;
    file[0x6f0] = 2;
    assert!(!source_child(&file).unvisited.is_empty());
}

#[test]
fn source_store_cases_require_same_slot_and_exact_join() {
    let mut file = live_chain();
    file[0x410] = 0x40;
    file[0x210..0x240].copy_from_slice(&[
        0x85, 0xc9, 0x74, 0x2b, // test ecx,ecx; je return
        0x48, 0x8d, 0x15, 0xe5, 0xef, 0xff, 0xff, 0x0f, 0xb6, 0x84, 0x0a, 0xf0, 0x20, 0, 0, 0x48,
        0x8d, 0x84, 0x02, 0x2d, 0x10, 0, 0, 0xff, 0xe0, 0x48, 0xc7, 0x45, 8, 1, 0, 0, 0, 0xeb, 8,
        0x48, 0xc7, 0x45, 8, 2, 0, 0, 0, 0xc3,
    ]);
    file[0x4f0] = 10;
    let g = source_child(&file);
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    for (at, n) in [(0x23a, 16), (0x236, 7), (0x4f0, 9)] {
        let mut bad = file.clone();
        bad[at] = n;
        assert!(!source_child(&bad).unvisited.is_empty(), "{at:#x}");
    }
}

#[test]
fn byte_cases_can_split_an_ordinary_rejoin_but_not_a_dispatch() {
    let mut file = live_chain();
    file[0x410] = 0x34;
    file[0x210..0x234].copy_from_slice(&[
        0x85, 0xc9, 0x74, 0x1d, // test ecx,ecx; je default
        0x48, 0x8d, 0x15, 0xe5, 0xef, 0xff, 0xff, 0x0f, 0xb6, 0x84, 0x0a, 0xf0, 0x20, 0, 0, 0x48,
        0x8d, 0x84, 0x02, 0x2d, 0x10, 0, 0, 0xff, 0xe0, 0xeb, 4, 0xeb, 2, 0x31, 0xc0,
        0xc3, // each jump skips xor eax,eax
    ]);
    file[0x4f0] = 2;
    let g = source_child(&file);
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    assert!(g.blocks.iter().any(|b| b.begin_rva == 0x1033));
    file[0x22e] = 3; // interior of XOR
    assert!(!source_child(&file).unvisited.is_empty());
    file[0x22e] = 0xec; // reenter at the MOVZX, bypassing its LEA
    assert!(!source_child(&file).unvisited.is_empty());
}

fn word_switch() -> Vec<u8> {
    let mut file = live_chain();
    file[0x410] = 0x33;
    file[0x210..0x233].copy_from_slice(&[
        0x83, 0xf9, 1, 0x77, 0x1d, // cmp ecx,1; ja default
        0x48, 0x8d, 0x15, 0xe4, 0xef, 0xff, 0xff, 0x0f, 0xb7, 0x84, 0x4a, 0xf0, 0x20, 0,
        0, // movzx eax,word [rdx+rcx*2+20f0h]
        0x48, 0x8d, 0x84, 0x02, 0x2e, 0x10, 0, 0, 0xff, 0xe0, 0xeb, 2, 0xeb, 0, 0xc3,
    ]);
    file[0x4f0] = 2;
    file
}

#[test]
fn word_cases_require_exact_unsigned_guard_and_complete_readonly_offsets() {
    let mut file = word_switch();
    let g = source_child(&file);
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    assert!(
        g.edges()
            .any(|e| e.from_rva == 0x102c && e.resolution == Resolution::Indirect)
    );
    for (offset, value) in [
        (0x211, 0xf8), // compare the wrong index
        (0x212, 0xff), // sign-extended negative limit
        (0x213, 0x7f), // signed branch
        (0x21f, 0x0a), // byte scale on a word load
        (0x4f0, 1),    // overlapping instruction boundaries
        (0x4f1, 1),    // outside the owner
        (0x4f2, 2),    // missing first arm
    ] {
        let mut bad = file.clone();
        bad[offset] = value;
        assert!(!source_child(&bad).unvisited.is_empty(), "{offset:#x}");
    }
    file[0x212] = 2;
    file[0x4f2] = 4; // guard default is also in the table
    assert!(source_child(&file).unvisited.is_empty());
    file[0x221] = 0x30;
    file[0x6f0] = 2;
    file[0x6f2] = 4;
    assert!(!source_child(&file).unvisited.is_empty());
}

#[test]
fn word_guard_may_cross_a_verified_chain_boundary_only() {
    let mut file = word_switch();
    file.copy_within(0x420..0x430, 0x4c0);
    for (at, value) in [
        (pe::SECTION - 240 + 116 + 3 * 8, 36u32),
        (0x410, 0x1015),
        (0x414, 0x20c0),
        (0x418, 0x1015),
        (0x41c, 0x1033),
        (0x420, 0x20c0),
    ] {
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    let a = Analyzer::new(&file).unwrap();
    let row = a.map().functions[2].range;
    let (id, g) = a.fh3_source_graph(row).unwrap();
    assert!(g.unvisited.is_empty() && g.issues.is_empty());
    assert_eq!(id.leaders(), &BTreeSet::from([0x102e, 0x1030, 0x1032]));
    file[0x414] = 0xd0; // preceding guard belongs to an unrelated row
    file[0x4d0] = 1;
    let a = Analyzer::new(&file).unwrap();
    assert!(!a.fh3_source_graph(row).unwrap().1.unvisited.is_empty());
}

#[test]
fn adjacent_funclet_must_return_exact_pc_without_clobbering_rax() {
    let mut file = live_chain();
    file.copy_within(0x420..0x430, 0x4c0);
    for (at, value) in [
        (pe::SECTION - 240 + 116 + 3 * 8, 36u32),
        (0x414, 0x20c0),
        (0x418, 0x1012),
        (0x41c, 0x102d),
        (0x420, 0x20d0),
        (0x4d8, 0x1190),
        (0x4dc, 0x3000),
    ] {
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    file[0x210] = 0xc3;
    file[0x4d0..0x4d8].copy_from_slice(&[0x19, 5, 2, 0, 5, 0x32, 1, 0x50]);
    file[0x212..0x22d].copy_from_slice(&[
        0x55, 0x48, 0x83, 0xec, 32, 0x48, 0x8d, 0x6a, 32, 0x48, 0x8d, 0x05, 0xef, 0xff, 0xff,
        0xff, // lea rax,[1011h]
        0x48, 0x8b, 0x5c, 0x24, 8, // reload rbx
        0x48, 0x83, 0xc4, 32, 0x5d, 0xc3,
    ]);
    let g = source_child(&file);
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    assert!(g.blocks.iter().all(|b| b.edges.is_empty()));
    for (at, value) in [
        (0x21e, 0xee), // wrong address
        (0x224, 0x44), // clobber RAX
        (0x22a, 48),   // unmatched deallocation
        (0x22c, 0xcc), // trap instead of RET
        (0x4dc, 0x40), // different FuncInfo RVA
    ] {
        let mut bad = file.clone();
        bad[at] = value;
        if at == 0x4dc {
            bad.copy_within(0x600..0x628, 0x640);
        }
        assert!(!source_child(&bad).unvisited.is_empty(), "{at:#x}");
    }
}

#[test]
fn sibling_direct_witness_requires_complete_same_chain_dispatch() {
    let mut file = word_switch();
    file.copy_within(0x420..0x430, 0x4c0);
    for (at, value) in [
        (pe::SECTION - 240 + 116 + 3 * 8, 36u32),
        (0x414, 0x20c0),
        (0x418, 0x1033),
        (0x41c, 0x1035),
        (0x420, 0x20c0),
    ] {
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    file[0x22f] = 4; // first case jumps directly to the second RET
    file[0x233..0x235].fill(0xc3);
    let a = Analyzer::new(&file).unwrap();
    let row = a.map().functions[2].range;
    assert_eq!(
        a.partial_analysis(row.begin_rva).unwrap().unvisited_bytes(),
        1
    );
    let (id, g) = a.fh3_source_graph(row).unwrap();
    assert_eq!(id.leaders(), &BTreeSet::from([0x1034]));
    assert!(g.issues.is_empty() && g.unvisited.is_empty());
    assert_eq!(
        a.partial_analysis(row.begin_rva).unwrap().unvisited_bytes(),
        1
    );
    for (at, n) in [
        (0x4f0, 1),    // invalid word table in sibling
        (0x22f, 2),    // target now elsewhere
        (0x414, 0x40), // same descriptor under another runtime root
        (0x234, 0x0f), // target is not a complete instruction
    ] {
        let mut bad = file.clone();
        bad[at] = n;
        let a = Analyzer::new(&bad).unwrap();
        let (id, g) = a.fh3_source_graph(row).unwrap();
        assert!(
            id.leaders().is_empty() && !g.unvisited.is_empty(),
            "{at:#x}"
        );
    }
}

#[test]
fn shared_wrapper_requires_the_checker_personality_and_private_slots() {
    let bytes = fixture();
    for (offset, value) in [
        (0x240, 0),
        (0x2d0, 0),
        (0x347, 0),
        (0x560, b'X'),
        (0x593, b'2'),
        (0x450, 0x2a),
        (0x450, 0x31),
        (0x450, 0x3a),
        (0x460, 0),
        (0x490, 0),
        (pe::SECTION + 79, 0xc0),
    ] {
        let mut bad = bytes.clone();
        bad[offset] = value;
        assert!(proof(&bad).is_err(), "{offset:#x}");
    }
}

#[test]
fn private_crt_contract_is_exact_and_limited_to_wrapped_placement() {
    let mut bytes = fixture();
    let dll = b"api-ms-win-crt-private-l1-1-0.dll\0";
    bytes[0x50c..0x510].copy_from_slice(&0x2150u32.to_le_bytes());
    bytes[0x550..0x550 + dll.len()].copy_from_slice(dll);
    let a = Analyzer::new(&bytes).unwrap();
    assert!(proof(&bytes).is_ok());
    assert!(a.fh3_personality(0x1190, true).is_err());
    bytes[0x550 + 27] = b'9';
    assert!(proof(&bytes).is_err());
}

fn direct_cleanup_fixture(dll: &[u8]) -> Vec<u8> {
    let mut file = fixture();
    file[0x448..0x44c].copy_from_slice(&0x1190u32.to_le_bytes());
    file[0x50c..0x510].copy_from_slice(&0x2150u32.to_le_bytes());
    file[0x550..0x550 + dll.len()].copy_from_slice(dll);
    file
}

#[test]
fn direct_cleanup_uses_exact_bindings_and_immutable_maps_only_for_placement() {
    for dll in [
        b"api-ms-win-crt-private-l1-1-0.dll\0".as_slice(),
        b"VCRUNTIME140D.dll\0",
    ] {
        let bytes = direct_cleanup_fixture(dll);
        let a = Analyzer::new(&bytes).unwrap();
        let row = a.map().functions[0].range;
        assert!(a.source_eh_graph(row).is_err());
        assert!(a.relative_eh_graph(row).is_err());
        let p = proof(&bytes).unwrap();
        assert_eq!(p.handler_rva, 0x1190);
        assert!(p.cookie.is_none() && p.scopes.regions.is_empty());
        let moved = p.fh3.unwrap().relocate(0x4000, 0x5000).unwrap();
        assert_eq!(&moved[12..16], &0x5010u32.to_le_bytes());
        assert_eq!(&moved[56..60], &0x4000u32.to_le_bytes());
        assert_eq!(&moved[64..68], &0x4004u32.to_le_bytes());
        for (at, value) in [
            (0x550, b'X'),
            (0x593, b'4'),
            (0x390, 0xe9),
            (0x46c, 1),
            (0x490, 1),
            (0x4a8, 2),
            (pe::SECTION + 39, 0xe0),
            (pe::SECTION + 79, 0xc0),
        ] {
            let mut bad = bytes.clone();
            bad[at] = value;
            assert!(proof(&bad).is_err(), "{at:#x}");
        }
    }
}

#[test]
fn direct_cleanup_rejects_loader_overlaps_in_dispatch_and_every_table() {
    for pc in [0x118fu32, 0x1192, 0x2048, 0x205f, 0x2090, 0x20a4] {
        let mut file = direct_cleanup_fixture(b"VCRUNTIME140D.dll\0");
        for (at, n) in [
            (pe::SECTION - 240 + 112 + 5 * 8, 0x21e0),
            (pe::SECTION - 240 + 116 + 5 * 8, 12),
            (0x5e0, pc & !0xfff),
            (0x5e4, 12),
            (0x5e8, 0xa000 | (pc & 0xfff)),
        ] {
            file[at..at + 4].copy_from_slice(&n.to_le_bytes());
        }
        assert!(proof(&file).is_err(), "{pc:#x}");
    }
}

fn table_image() -> Vec<u8> {
    let mut file = fixture();
    file[0x404] = 0x30;
    file[0x204..0x230].copy_from_slice(&[
        0x89, 0xd1, 0x83, 0xf9, 1, 0x77, 0x15, // mov ecx,edx; cmp ecx,1; ja default
        0x48, 0x8d, 0x15, 0xee, 0xef, 0xff, 0xff, // lea rdx,[image]
        0x44, 0x8b, 0x84, 0x8a, 0x28, 0x10, 0, 0, // mov r8d,[rdx+rcx*4+1028h]
        0x4c, 0x03, 0xc2, 0x41, 0xff, 0xe0, // add r8,rdx; jmp r8
        0x90, 0x48, 0x83, 0xc4, 56, 0xc3, // two case entries
        0x66, 0x90, // alignment
        0x20, 0x10, 0, 0, 0x21, 0x10, 0, 0,
    ]);
    file[0x4a8] = 0x28;
    file
}

fn replay_table(bytes: &[u8], omit_edge: bool, omit_proof: bool) -> Result<()> {
    let a = Analyzer::new(bytes)?;
    let row = a.map().functions[0].range;
    let mut proofs = BTreeMap::new();
    let (g, _, p) = a.relative_eh_with_switches(row, &mut |g, _, _, walk| {
        let roots = BTreeSet::from([0x1020, 0x1021]);
        let (mut expanded, _) = walk(&roots)?;
        let b = expanded
            .blocks
            .iter()
            .position(|b| b.begin_rva == 0x100b)
            .context("missing dispatch")?;
        let block = &expanded.blocks[b];
        let p = bounds::guarded_image(&expanded, block, &BTreeSet::new(), |_| true)
            .context("invalid guard")?;
        if !omit_proof {
            proofs.insert(block.begin_rva, p);
        }
        let jump = block.edges[0].clone();
        expanded.blocks[b].edges = roots
            .into_iter()
            .take(if omit_edge { 1 } else { 2 })
            .map(|pc| Edge {
                resolution: Resolution::Block,
                target_rva: Some(pc.into()),
                ..jump.clone()
            })
            .collect();
        *g = expanded;
        Ok(())
    })?;
    assert!(!g.instructions().any(|l| l.rva >= 0x1026));
    assert!(p.scopes.continuations.is_empty());
    assert_eq!(p.scopes.contributions[&0x1000][&0x1028], Some(0));
    // A bare scope map (including an FH4 map) cannot claim this exception.
    assert!(a.preserved_eh_gaps(&g, &p.scopes, &proofs).is_err());
    assert!(a.preserved_fh4_gaps(&g, &p.scopes).is_err());
    assert_eq!(a.preserved_handler_gaps(&g, &p, &proofs)?, 10);
    let mut foreign = bytes.to_vec();
    foreign[0x460] ^= 1;
    let other = Analyzer::new(&foreign)?;
    assert!(other.preserved_handler_gaps(&g, &p, &proofs).is_err());
    let mut p = p;
    let map = p.fh3.take().unwrap();
    assert!(a.preserved_handler_gaps(&g, &p, &proofs).is_err());
    let placed = map.relocate(0x4000, 0x5000)?;
    assert_eq!(placed[68..72], 0x4028u32.to_le_bytes());
    Ok(())
}

#[test]
fn terminal_threshold_is_data_and_requires_matching_switch_evidence() {
    let file = table_image();
    replay_table(&file, false, false).unwrap();
    assert!(proof(&file).is_err());
    assert!(replay_table(&file, true, false).is_err());
    assert!(replay_table(&file, false, true).is_err());
    for (at, value) in [
        (0x4a8, 0x27), // alignment interior
        (0x4a8, 0x29), // middle of a slot, even at table + 1
        (0x4a8, 0x2c), // second word
        (0x4ac, 1),    // another state
        (0x226, 0xcc), // mixed alignment
        (0x22c, 0x20), // duplicated destination disagrees with the replay
        (0x228, 0x28), // self-reference
        (0x208, 2),    // guard exposes another slot
    ] {
        let mut bad = file.clone();
        bad[at] = value;
        assert!(replay_table(&bad, false, false).is_err(), "{at:#x}");
    }
}

fn copied_image_table() -> Vec<u8> {
    let mut file = table_image();
    file[0x404] = 0x34;
    file[0x204..0x234].copy_from_slice(&[
        0x89, 0xd1, // copy selector
        0x48, 0x8d, 0x05, 0xf3, 0xef, 0xff, 0xff, // lea rax,[image]
        0x48, 0x89, 0xc2, // mov rdx,rax
        0x83, 0xf9, 1, 0x77, 0x0e, // cmp ecx,1; ja default
        0x44, 0x8b, 0x84, 0x8a, 0x2c, 0x10, 0, 0, 0x4c, 0x03, 0xc2, 0x41, 0xff, 0xe0, 0x90, 0x48,
        0x83, 0xc4, 56, 0xc3, 0x0f, 0x1f, 0, 0x23, 0x10, 0, 0, 0x24, 0x10, 0, 0,
    ]);
    file[0x4a8] = 0x2c;
    file
}

fn replay_copied_image(bytes: &[u8], alternate: bool, remove_edge: bool) -> Result<()> {
    let a = Analyzer::new(bytes)?;
    let row = a.map().functions[0].range;
    let mut proofs = BTreeMap::new();
    let (g, _, h) = a.relative_eh_with_switches(row, &mut |g, _, _, walk| {
        let cases = BTreeSet::from([0x1023, 0x1024]);
        let (mut expanded, _) = walk(&cases)?;
        let n = expanded
            .blocks
            .iter()
            .position(|b| b.begin_rva == 0x1015)
            .context("missing dispatch")?;
        let block = &expanded.blocks[n];
        let mut roots = BTreeSet::new();
        if alternate {
            roots.insert(block.begin_rva);
        }
        let states = a
            .runtime_image_states(&expanded, &BTreeMap::new(), &roots)
            .context("image states")?;
        let state = states[&block.begin_rva];
        assert!(bounds::guarded_image(&expanded, block, &BTreeSet::new(), |_| true).is_none());
        let proof = bounds::joined_image(
            &expanded,
            block,
            &BTreeSet::new(),
            |_| true,
            |r| state[r] == Some(image_facts::Value::Base(0)),
        )
        .context("unproved image base")?;
        proofs.insert(block.begin_rva, proof);
        let jump = block.edges[0].clone();
        expanded.blocks[n].edges = cases
            .into_iter()
            .take(if remove_edge { 1 } else { 2 })
            .map(|pc| Edge {
                resolution: Resolution::Block,
                target_rva: Some(pc.into()),
                ..jump.clone()
            })
            .collect();
        *g = expanded;
        Ok(())
    })?;
    assert_eq!(h.scopes.contributions[&0x1000][&0x102c], Some(0));
    assert_eq!(a.preserved_handler_gaps(&g, &h, &proofs)?, 11);
    assert!(a.preserved_handler_gaps(&g, &h, &BTreeMap::new()).is_err());
    assert!(g.instructions().all(|i| i.rva < 0x1029));
    Ok(())
}

#[test]
fn cleanup_replays_image_base_copied_before_guard() {
    let file = copied_image_table();
    replay_copied_image(&file, false, false).unwrap();
    assert!(replay_copied_image(&file, true, false).is_err());
    assert!(replay_copied_image(&file, false, true).is_err());
}

#[test]
fn cleanup_rejects_changed_base_and_table_evidence() {
    for (off, v) in [
        (0x209, 0xf4),
        (0x20f, 0xca),
        (0x212, 2),
        (0x4a8, 0x30),
        (0x230, 0x23),
    ] {
        let mut file = copied_image_table();
        file[off] = v;
        assert!(
            replay_copied_image(&file, false, false).is_err(),
            "{off:#x}"
        );
    }
}

fn catch_table_image() -> Vec<u8> {
    let mut file = table_image();
    // Use a second runtime entry for an external catch funclet. The handler
    // resumes at the first case, not at the alignment or the table itself.
    let len = pe::SECTION - 240 + 116 + 3 * 8;
    file[len..len + 4].copy_from_slice(&24u32.to_le_bytes());
    for (at, word) in [
        (0x40c, 0x1180u32),
        (0x410, 0x1183),
        (0x414, 0x2020),
        (0x420, 1),
        (0x461, 0x2080),
        (0x465, 0x2090),
        (0x469, 0x20a0),
        (0x494, 0x20b0),
        (0x4b2, 0x1180),
    ] {
        file[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    file[0x380..0x383].copy_from_slice(&[0x33, 0xc0, 0xc3]);
    file[0x560..0x572].copy_from_slice(b"VCRUNTIME140_1.dll");
    file[0x593] = b'4';
    file[0x460] = 0x18;
    // Two unwind states, predecessors at the start of the map.
    file[0x480..0x483].copy_from_slice(&[4, 8, 16]);
    file[0x490..0x494].copy_from_slice(&[2, 0, 0, 2]);
    file[0x4a0..0x4a5].copy_from_slice(&[4, 0, 0, 80, 2]);
    file[0x4b0..0x4b2].copy_from_slice(&[2, 0x10]);
    file[0x4b6] = 64;
    file
}

fn replay_catch_table(file: &[u8]) -> Result<()> {
    let a = Analyzer::new(file)?;
    let row = a.map().functions[0].range;
    let mut proofs = BTreeMap::new();
    let (g, _, mut h) = a.relative_eh_with_switches(row, &mut |g, _, entries, walk| {
        let cases = BTreeSet::from([0x1020, 0x1021]);
        let (mut expanded, _) = walk(&cases)?;
        let b = expanded
            .blocks
            .iter_mut()
            .find(|b| b.begin_rva == 0x100b)
            .context("missing dispatch")?;
        let jump = b.edges[0].clone();
        b.edges = cases
            .into_iter()
            .map(|pc| Edge {
                resolution: Resolution::Block,
                target_rva: Some(pc.into()),
                ..jump.clone()
            })
            .collect();
        let block = expanded
            .blocks
            .iter()
            .find(|b| b.begin_rva == 0x100b)
            .unwrap();
        let proof = bounds::guarded_image(&expanded, block, entries, |_| true)
            .context("unproved catch switch")?;
        proofs.insert(block.begin_rva, proof);
        *g = expanded;
        Ok(())
    })?;
    let gap = a.preserved_handler_gaps(&g, &h, &proofs)?;
    assert_eq!(gap, 10);
    assert_eq!(h.scopes.continuations, BTreeSet::from([0x1020]));
    assert_eq!(h.scopes.contributions[&0x1000][&0x1028], Some(0));
    assert!(!g.instructions().any(|i| i.rva >= 0x1026));
    assert!(a.preserved_handler_gaps(&g, &h, &BTreeMap::new()).is_err());
    assert!(a.preserved_eh_gaps(&g, &h.scopes, &proofs).is_err());
    h.scopes.continuations.clear();
    assert!(a.preserved_handler_gaps(&g, &h, &proofs).is_err());
    h.scopes.continuations.insert(0x1020);
    h.scopes.regions[0].handlers[0].funclet += 1;
    assert!(a.preserved_handler_gaps(&g, &h, &proofs).is_err());
    Ok(())
}

#[test]
fn catch_table_replays_relative_continuation_and_owner() {
    replay_catch_table(&catch_table_image()).unwrap();
}

#[test]
fn catch_table_rejects_independent_entry_or_changed_descriptor() {
    for (at, value) in [
        (0x4b6, 22),
        (0x4b6, 80),
        (0x4b1, 0x18),
        (0x4b1, 0),
        (0x4a3, 82),
        (0x4a4, 4),
        (0x460, 0x1a),
        (0x460, 0x1c),
        (0x460, 0x98),
    ] {
        let mut file = catch_table_image();
        file[at] = value;
        assert!(replay_catch_table(&file).is_err(), "{at:#x} {value:#x}");
    }
}

fn fh4_rethrow_image(local: Option<usize>) -> Vec<u8> {
    let mut file = catch_table_image();
    let opt = pe::SECTION - 240;
    let word =
        |file: &mut [u8], at: usize, v: u32| file[at..at + 4].copy_from_slice(&v.to_le_bytes());
    let text = |file: &mut [u8], at: usize, v: &[u8]| file[at..at + v.len()].copy_from_slice(v);
    word(&mut file, 0x404, 0x100a);
    text(&mut file, 0x204, &[0x90, 0x48, 0x83, 0xc4, 56, 0xc3]);
    word(&mut file, 0x448, 0x1190);
    file[0x4a3] = 8;
    text(&mut file, 0x4b0, &[2, 1, 0x80, 0x60, 0x11, 0, 0]);
    // A separate handler-free catch frame. Only the final call rethrows.
    text(
        &mut file,
        0x360,
        &[
            0x48, 0x89, 0x54, 0x24, 0x10, 0x55, 0x48, 0x83, 0xec, 0x20, 0x48, 0x8b, 0xea, 0x33,
            0xd2, 0x33, 0xc9, 0xe8, 0, 0, 0, 0, 0x90,
        ],
    );
    text(&mut file, 0x430, &[1, 10, 2, 0, 10, 0x32, 6, 0x50]);
    let child = if local.is_some() { 0x418 } else { 0x40c };
    for (i, v) in [0x1160, 0x1177, 0x2030].into_iter().enumerate() {
        word(&mut file, child + 4 * i, v);
    }
    word(&mut file, opt + 116 + 8, 60);
    for (i, v) in [0x21d0, 0, 0, 0x21a0, 0x21d0].into_iter().enumerate() {
        word(&mut file, 0x514 + 4 * i, v);
    }
    word(&mut file, 0x5d0, 0x20c0);
    if let Some(size) = local {
        word(&mut file, opt + 116 + 3 * 8, 36);
        for (i, v) in [0x1040, 0x1040 + size as u32, 0x2150]
            .into_iter()
            .enumerate()
        {
            word(&mut file, 0x40c + i * 4, v);
        }
        text(
            &mut file,
            0x550,
            &[
                1, 15, 6, 0, 15, 0x64, 15, 0, 15, 0x34, 14, 0, 15, 0x92, 11, 0x70,
            ],
        );
        text(&mut file, 0x5a0, b"KERNEL32.dll\0");
        text(&mut file, 0x4c2, b"RtlPcToFileHeader\0");
        text(&mut file, 0x4e2, b"RaiseException\0");
        word(&mut file, 0x5d8, 0x20e0);
        word(&mut file, 0x372, 0x1040u32.wrapping_sub(0x1176));
        let code = &mut file[0x240..0x240 + size];
        code.fill(0xcc);
        text(
            code,
            0,
            &[
                0x48,
                0x89,
                0x5c,
                0x24,
                0x18,
                0x48,
                0x89,
                0x74,
                0x24,
                0x20,
                0x57,
                0x48,
                0x83,
                0xec,
                0x50,
                0x48,
                0x8b,
                0xda,
                0x48,
                0x8b,
                0xf1,
                0xbf,
                0x20,
                5,
                0x93,
                0x19,
                0x48,
                0x85,
                0xd2,
                0x74,
                (size - 131) as u8,
            ],
        );
        let start = size - 100;
        text(
            code,
            start,
            &[0x48, 0x8d, 0x54, 0x24, 0x20, 0x48, 0x8b, 0xcb, 0xff, 0x15],
        );
        word(code, start + 10, 0x21d0 - 0x1040 - (start + 14) as u32);
        text(
            code,
            start + 14,
            &[0x48, 0x89, 0x44, 0x24, 0x20, 0x48, 0x85, 0xdb, 0x74, 15],
        );
        text(
            code,
            start + 39,
            &[
                0xba, 1, 0, 0, 0, 0x48, 0x89, 0x7c, 0x24, 0x28, 0x4c, 0x8d, 0x4c, 0x24, 0x28, 0x48,
                0x89, 0x74, 0x24, 0x30, 0xb9, 0x63, 0x73, 0x6d, 0xe0, 0x48, 0x89, 0x5c, 0x24, 0x38,
                0x48, 0x89, 0x44, 0x24, 0x40, 0x44, 0x8d, 0x42, 3, 0xff, 0x15,
            ],
        );
        word(code, size - 20, 0x21d8 - 0x1040 - (size - 16) as u32);
        text(
            code,
            size - 16,
            &[
                0x48, 0x8b, 0x5c, 0x24, 0x70, 0x48, 0x8b, 0x74, 0x24, 0x78, 0x48, 0x83, 0xc4, 0x50,
                0x5f, 0xc3,
            ],
        );
    } else {
        text(&mut file, 0x5a0, b"VCRUNTIME140.dll\0");
        text(&mut file, 0x4c2, b"_CxxThrowException\0");
        word(&mut file, 0x372, 0x11a0 - 0x1176);
        text(&mut file, 0x3a0, &[0xff, 0x25, 0x2a, 0x10, 0, 0]);
    }
    file
}

#[test]
fn fh4_rethrow_requires_placement_and_never_adds_a_resume() {
    for size in [None, Some(160), Some(170)] {
        let file = fh4_rethrow_image(size);
        let p = proof(&file).unwrap_or_else(|e| panic!("{size:?} {e:#}"));
        let h = &p.scopes.regions[0].handlers[0];
        assert!(
            !h.from_funclet_return
                && h.continuations.is_empty()
                && p.scopes.continuations.is_empty()
        );
        let a = Analyzer::new(&file).unwrap();
        let row = a.map().functions[0].range;
        assert!(a.relative_eh_graph(row).is_err());
        assert!(a.source_eh_graph(row).is_err());
    }
}

#[test]
fn fh4_rethrow_checks_both_null_arguments_and_the_exact_catch() {
    for size in [None, Some(160), Some(170)] {
        for at in [
            0x4b2, 0x430, 0x435, 0x437, 0x36a, 0x36e, 0x370, 0x372, 0x376, 0x4c2, 0x5a0,
        ] {
            let mut file = fh4_rethrow_image(size);
            file[at] ^= 1;
            assert!(proof(&file).is_err(), "{at:#x}");
        }
    }
}

#[test]
fn fh4_rethrow_rejects_changed_throw_path_or_imports() {
    for size in [160, 170] {
        let start = 0x240 + size - 100;
        for at in [
            0x550,
            0x555,
            0x240 + 30,
            start + 10,
            start + 23,
            start + 40,
            start + 60,
            start + 80,
            0x4e2,
            0x240 + size - 1,
        ] {
            let mut file = fh4_rethrow_image(Some(size));
            file[at] ^= 1;
            assert!(proof(&file).is_err(), "{at:#x}");
        }
    }
}

#[test]
fn fh4_rethrow_checks_cleanup_calls_and_scaled_arguments() {
    let mut file = fh4_rethrow_image(None);
    // One cleanup call with a scaled size and a pointer, then rethrow.
    // Extend the row into unused space, leaving the import thunks intact.
    let mut code = vec![
        0x48, 0x8b, 0x55, 0x20, 0x48, 0xc1, 0xe2, 3, 0x48, 0x8b, 0x4d, 0x28, 0xe8,
    ];
    code.extend_from_slice(&0x1140u32.wrapping_sub(0x116d + 17).to_le_bytes());
    code.extend([0x33, 0xd2, 0x33, 0xc9, 0xe8]);
    code.extend_from_slice(&0x11a0u32.wrapping_sub(0x116d + 26).to_le_bytes());
    code.push(0x90);
    file[0x36d..0x36d + code.len()].copy_from_slice(&code);
    file[0x410..0x414].copy_from_slice(&(0x116du32 + code.len() as u32).to_le_bytes());
    file[0x340..0x344].copy_from_slice(&[0x48, 0x8b, 0xc1, 0xc3]);
    proof(&file).unwrap();
    for (at, value) in [
        (0x36e, 0x89),
        (0x370, 0x38),
        (0x373, 0xe4),
        (0x379, 0xe9),
        (0x343, 0x90),
    ] {
        let mut bad = file.clone();
        bad[at] = value;
        assert!(proof(&bad).is_err(), "{at:#x}");
    }
}

fn empty_ip_image(bits: u8) -> Vec<u8> {
    let mut file = fh4_rethrow_image(None);
    file[0x460] = bits;
    let field = 0x461 + 4 * usize::from(bits & 8 != 0) + 4 * usize::from(bits & 16 != 0);
    file[field..field + 4].copy_from_slice(&0x20a0u32.to_le_bytes());
    file[0x4a0] = 0;
    // One local continuation, relative to the parent's entry.
    file[0x4b1] = 0x10;
    file[0x4b2..0x4b6].copy_from_slice(&0x1160u32.to_le_bytes());
    file[0x4b6] = 8;
    file
}

#[test]
fn empty_fh4_ip_maps_preserve_owner_and_catch_roots() {
    for bits in [0x28, 0x38, 0x60, 0x68, 0x78] {
        let file = empty_ip_image(bits);
        let p = proof(&file).unwrap_or_else(|e| panic!("{bits:#x} {e:#}"));
        assert_eq!(
            p.scopes.contributions,
            BTreeMap::from([(0x1000, BTreeMap::new())])
        );
        if bits & 16 != 0 {
            assert_eq!(p.scopes.continuations, BTreeSet::from([0x1004]));
            assert_eq!(p.scopes.regions[0].handlers[0].funclet, 0x1160);
        } else {
            assert!(p.scopes.regions.is_empty() && p.scopes.continuations.is_empty());
        }
        let a = Analyzer::new(&file).unwrap();
        let row = a.map().functions[0].range;
        assert!(a.relative_eh_graph(row).is_err());
        assert!(a.source_eh_graph(row).is_err());
    }
}

#[test]
fn empty_fh4_ip_maps_require_independent_readonly_metadata() {
    for at in [0, 0x2043, 0x2063, 0x2091, 0x20b4, 0x2200, u32::MAX] {
        let mut file = empty_ip_image(0x78);
        file[0x469..0x46d].copy_from_slice(&at.to_le_bytes());
        assert!(proof(&file).is_err(), "{at:x}");
    }
    for (at, value) in [
        (0x460, 0x79),
        (0x460, 0x7a),
        (0x480, 0),
        (0x481, 0xff),
        (0x4b6, 2),
        (0x4b6, 40),
        (0x4b1, 0x18),
        (0x4b0, 0),
    ] {
        let mut file = empty_ip_image(0x78);
        file[at] = value;
        assert!(proof(&file).is_err(), "{at:x}");
    }
    for pc in [
        0x204cu32, 0x2050, 0x2065, 0x2080, 0x2091, 0x2099, 0x20a0, 0x20b2, 0x20a1,
    ] {
        let mut file = empty_ip_image(0x78);
        for (at, n) in [
            (pe::SECTION - 240 + 112 + 5 * 8, 0x21e0),
            (pe::SECTION - 240 + 116 + 5 * 8, 12),
            (0x5e0, pc & !0xfff),
            (0x5e4, 12),
            (0x5e8, 0xa000 | (pc & 0xfff)),
        ] {
            file[at..at + 4].copy_from_slice(&n.to_le_bytes());
        }
        // The direct record ends at 0x2050. A GS wrapper owns four more bytes.
        assert_eq!(
            proof(&file).is_ok(),
            matches!(pc, 0x2050 | 0x20a1),
            "{pc:#x}"
        );
        file[0x448..0x44c].copy_from_slice(&0x1040u32.to_le_bytes());
        assert_eq!(proof(&file).is_ok(), pc == 0x20a1, "wrapper {pc:#x}");
    }
    let mut file = empty_ip_image(0x68);
    file[0x4a0..0x4a2].copy_from_slice(&[1, 0]);
    assert!(proof(&file).is_err());
    file[0x4a0] = 0;
    file[pe::SECTION + 40 + 39] |= 0x80;
    assert!(proof(&file).is_err());
}

#[test]
fn local_fh3_through_shared_wrapper_requires_a_complete_adapter() {
    use crate::cfg::fh3::{ADAPTER, SHORT_ADAPTER};
    for (body, ends, codes) in [
        (
            &ADAPTER[..],
            [42, 55, 64, 113],
            &[
                1u8, 20, 8, 0, 20, 0x34, 11, 0, 20, 0x54, 12, 0, 20, 0x64, 13, 0, 20, 0x72, 16,
                0x70,
            ][..],
        ),
        (
            &SHORT_ADAPTER[..],
            [34, 47, 60, 109],
            &[
                1, 15, 6, 0, 15, 0x34, 11, 0, 15, 0x64, 12, 0, 15, 0x72, 11, 0x70,
            ][..],
        ),
    ] {
        let mut bytes = fixture();
        let update =
            |b: &mut [u8], off: usize, n: u32| b[off..off + 4].copy_from_slice(&n.to_le_bytes());
        update(&mut bytes, pe::SECTION - 240 + 112 + 3 * 8 + 4, 48);
        for (i, n) in [
            0x1160,
            0x1160 + body.len() as u32,
            0x20c0,
            0x11e8,
            0x11e9,
            0x20e0,
            0x11f0,
            0x11f1,
            0x20e0,
        ]
        .into_iter()
        .enumerate()
        {
            update(&mut bytes, 0x40c + 4 * i, n);
        }
        bytes[0x4c0..0x4c0 + codes.len()].copy_from_slice(codes);
        bytes[0x4e0] = 1;
        bytes[0x3e8] = 0xc3;
        bytes[0x3f0] = 0xc3;
        bytes[0x360..0x360 + body.len()].copy_from_slice(body);
        update(&mut bytes, 0x2a0, 0x1160 - 0x10a4);
        for (end, dest) in ends.into_iter().zip([0x11e8, 0x11e8, 0x11e8, 0x11f0]) {
            update(&mut bytes, 0x360 + end - 4, dest - 0x1160 - end as u32);
        }
        let p = proof(&bytes).unwrap();
        assert_eq!(p.cookie.unwrap().slot, 48);
        let map = p.fh3.unwrap();
        assert_eq!(map.unwind_slot(), 40);
        let moved = map.relocate(0x4000, 0x5000).unwrap();
        assert_eq!(&moved[12..16], &0x5014u32.to_le_bytes());
        assert_eq!(&moved[16..20], &0x32u32.to_le_bytes());
        assert_eq!(&moved[60..64], &0x4000u32.to_le_bytes());
        let a = Analyzer::new(&bytes).unwrap();
        let owner = a.map().functions[0].range;
        assert!(a.relative_eh_graph(owner).is_err());
        assert!(a.source_eh_graph(owner).is_err());
        if body == ADAPTER {
            let mut direct = bytes.clone();
            direct[0x360 + 64..0x360 + 108].copy_from_slice(&crate::cfg::fh3::REORDERED_ARGS);
            assert!(proof(&direct).is_err()); // no GS wrapper contract
            update(&mut direct, 0x448, 0x1160);
            assert!(proof(&direct).unwrap().cookie.is_none());
            let a = Analyzer::new(&direct).unwrap();
            assert!(a.relative_eh_graph(owner).is_err());
            assert!(a.source_eh_graph(owner).is_err());
            // The second call must agree with the other thread-state reads.
            update(
                &mut direct,
                0x360 + ends[1] - 4,
                0x11f0 - 0x1160 - ends[1] as u32,
            );
            assert!(proof(&direct).is_err());
        }
        for (at, target) in [
            (ends[1], 0x11f0u32),
            (ends[3], 0x11e8),
            (ends[3], 0x1160),
            (ends[0], 0x11e9),
        ] {
            let mut bad = bytes.clone();
            update(
                &mut bad,
                0x360 + at - 4,
                target.wrapping_sub(0x1160 + at as u32),
            );
            assert!(proof(&bad).is_err(), "{at} {target:#x}");
        }
        for (at, value) in [
            (0x360, 0x90),
            (0x450, 0x2a),
            (0x410, 0),
            (0x2d0, 0),
            (pe::SECTION + 79, 0xc0),
        ] {
            let mut bad = bytes.clone();
            bad[at] = value;
            assert!(proof(&bad).is_err(), "{at:#x}");
        }
    }
}
