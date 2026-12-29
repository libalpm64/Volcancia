use super::*;

#[path = "split_fixture.rs"]
mod fixture;
use fixture::{CODE, PDATA, SECTION, image};

fn members(a: &Analyzer<'_>) -> [RuntimeFunction; 3] {
    [0x1000, 0x1040, 0x1050].map(|pc| a.map().lookup(pc).unwrap().range)
}

fn many_members(n: usize, nested: bool) -> Vec<u8> {
    let mut file = image();
    file.resize(PDATA + 0xa00, 0);
    file[PDATA..].fill(0);
    file[CODE..PDATA].fill(0xcc);
    for at in [SECTION + 48, SECTION + 56] {
        file[at..at + 4].copy_from_slice(&0xa00u32.to_le_bytes());
    }
    let size = 0x80 + 24 + 116 + 3 * 8;
    file[size..size + 4].copy_from_slice(&(n as u32 * 12).to_le_bytes());
    for i in 0..n {
        let start = 0x1000 + i as u32 * 4;
        let end = start + if i + 1 == n { 1 } else { 2 };
        let row = PDATA + i * 12;
        let info = PDATA + 0x400 + i * 16;
        let rva = 0x2400 + i as u32 * 16;
        file[row..row + 4].copy_from_slice(&start.to_le_bytes());
        file[row + 4..row + 8].copy_from_slice(&end.to_le_bytes());
        file[row + 8..row + 12].copy_from_slice(&rva.to_le_bytes());
        if i == 0 {
            file[info] = 1;
        } else {
            file[info] = 0x21;
            let parent = if nested { row - 12 } else { PDATA };
            file.copy_within(parent..parent + 12, info + 4);
        }
        let pc = CODE + 4 * i;
        if i + 1 == n {
            file[pc] = 0xc3;
        } else {
            file[pc..pc + 2].copy_from_slice(&[0xeb, 2]);
        }
    }
    file
}

#[test]
fn split_slot_walk_preserves_members_and_rejects_unrelated_effects() {
    let mut file = image();
    file[CODE..CODE + 6].copy_from_slice(&[0x44, 0x0f, 0x20, 0xc0, 0xeb, 0x3a]);
    file[CODE + 0x40..CODE + 0x44].copy_from_slice(&[0x44, 0x0f, 0x22, 0xc0]);
    let a = Analyzer::new(&file).unwrap();
    let rows = members(&a);
    assert!(a.split_chain_with_resumes(&rows).is_err());
    let (g, resumes) = a.split_chain_slots(&rows).unwrap();
    assert!(resumes.is_empty());
    let effects: Vec<_> = g
        .instructions()
        .filter(|l| l.instruction.is_system_effect())
        .map(|l| (l.rva, l.instruction.mnemonic))
        .collect();
    assert_eq!(effects, [(0x1000, "read_cr8"), (0x1040, "write_cr8")]);
    assert!(g.instructions().all(|l| l.rva != 0x1020));
    assert!(a.split_chain_slots(&[rows[0], rows[2]]).is_err());
    for (at, byte) in [(0, 0x40), (0, 0xfa), (3, 0xc4), (5, 0x3b), (0x43, 0xc8)] {
        let mut bad = file.clone();
        bad[CODE + at] = byte;
        let a = Analyzer::new(&bad).unwrap();
        assert!(a.split_chain_slots(&members(&a)).is_err());
    }
}

#[test]
fn wide_split_inventory_does_not_extend_ancestry_depth() {
    for (n, nested, valid) in [
        (MAX_SPLIT_ROWS, false, true),
        (MAX_SPLIT_ROWS + 1, false, false),
        (MAX_CHAIN_DEPTH + 1, true, true),
        (MAX_CHAIN_DEPTH + 2, true, false),
    ] {
        let file = many_members(n, nested);
        let a = Analyzer::new(&file).unwrap();
        let rows = a
            .map()
            .functions
            .iter()
            .map(|f| f.range)
            .collect::<Vec<_>>();
        assert_eq!(rows.len(), n);
        if valid {
            let g = a.split_chain_graph(&rows).unwrap();
            assert_eq!(g.blocks.len(), n);
            assert_eq!(a.preserved_split_bytes(&g, &rows).unwrap(), 0);
        } else {
            assert!(a.split_chain_graph(&rows).is_err());
        }
    }
}

#[test]
fn split_breakpoint_resume_needs_exact_owned_rejoin() {
    let mut file = image();
    file[CODE + 0x40..CODE + 0x44].copy_from_slice(&[0xcc, 0x90, 0xeb, 0xc2]);
    let a = Analyzer::new(&file).unwrap();
    let rows = members(&a);
    let original = a.split_chain_graph(&rows).unwrap();
    assert!(a.preserved_split_bytes(&original, &rows).is_err());
    let (g, resumes) = a.split_chain_with_resumes(&rows).unwrap();
    assert_eq!(resumes, BTreeSet::from([0x1041]));
    assert_eq!(a.preserved_split_bytes(&g, &rows).unwrap(), 1);
    assert!(!g.edges().any(|e| e.target_rva == Some(0x1041)));
    assert!(g.edges().any(|e| e.from_rva == 0x1042
        && e.target_rva == Some(0x1006)
        && e.resolution == Resolution::Block));
    for bad in [
        [0xcc, 0x90, 0xeb, 0xc3], // middle of the primary call
        [0xcc, 0x90, 0xeb, 0xdc], // unrelated function
        [0xcc, 0x90, 0xeb, 0xfd], // self-justifying resume
        [0xcc, 0xeb, 0xc3, 0x90], // trailing bytes after the jump
        [0xcc, 0x90, 0xff, 0xe0], // unknown destination
    ] {
        file[CODE + 0x40..CODE + 0x44].copy_from_slice(&bad);
        let a = Analyzer::new(&file).unwrap();
        let (g, resumes) = a.split_chain_with_resumes(&rows).unwrap();
        assert!(resumes.is_empty(), "{bad:x?}");
        assert!(a.preserved_split_bytes(&g, &rows).is_err());
    }
}

#[test]
fn split_chain_replays_only_member_edges_without_altering_discovery() {
    let bytes = image();
    let a = Analyzer::new(&bytes).unwrap();
    let rows = members(&a);
    let ordinary = || {
        a.at(0x1000)
            .unwrap()
            .edges()
            .find(|e| e.from_rva == 0x1004 && e.kind == EdgeKind::Taken)
            .unwrap()
            .resolution
    };
    assert_eq!(ordinary(), Resolution::UnvisitedTarget);
    assert!(a.chained_graph(&rows).is_err());
    let g = a.split_chain_graph(&rows).unwrap();
    assert_eq!(ordinary(), Resolution::UnvisitedTarget);
    assert_eq!(a.split_unwind_end(rows[0]).unwrap(), 0x2044);
    assert_eq!(a.split_unwind_end(rows[2]).unwrap(), 0x2070);
    assert_eq!((g.range.begin_rva, g.range.end_rva), (0x1000, 0x1052));
    assert!(matches!(
        g.unvisited.as_slice(),
        [Span {
            begin_rva: 0x1048,
            end_rva: 0x1049
        }]
    ));
    assert!(g.instructions().map(|l| l.rva).eq([
        0x1000, 0x1002, 0x1004, 0x1006, 0x100b, 0x1040, 0x1042, 0x1044, 0x1046, 0x1050
    ]));
    for e in g.edges() {
        if e.kind == EdgeKind::Call {
            assert_eq!(e.target_rva, Some(0x1020));
            assert_eq!(e.resolution, Resolution::OtherRange);
        } else {
            assert_eq!(e.resolution, Resolution::Block);
            assert!(
                g.blocks
                    .iter()
                    .any(|b| Some(i64::from(b.begin_rva)) == e.target_rva)
            );
        }
    }
}

#[test]
fn unindexed_split_entry_requires_a_replayed_cross_member_branch() {
    let bytes = image();
    let a = Analyzer::new(&bytes).unwrap();
    let rows = members(&a);
    let mut g = a.split_chain_graph(&rows).unwrap();
    assert!(a.split_direct_entry(&g, rows[2]));
    // The middle child has indexed incoming branches.
    assert!(!a.split_direct_entry(&g, rows[1]));
    let mut wrong = rows[2];
    wrong.unwind_rva += 4;
    assert!(!a.split_direct_entry(&g, wrong));
    g.blocks
        .iter_mut()
        .find(|b| b.begin_rva == 0x1044)
        .unwrap()
        .edges[0]
        .kind = EdgeKind::Call;
    assert!(!a.split_direct_entry(&g, rows[2]));
    // A direct reference from an unrelated owner must still be checked
    // by the ordinary incoming index, even if the local proof survives.
    let mut extra = bytes.clone();
    extra[CODE + 0x20..CODE + 0x22].copy_from_slice(&[0xeb, 0x2e]);
    extra[PDATA + 16] = 0x22;
    let b = Analyzer::new(&extra).unwrap();
    assert!(!b.split_direct_entry(&b.split_chain_graph(&rows).unwrap(), rows[2]));
}

#[test]
fn split_chain_rejects_bad_ownership_and_inconsistent_paths() {
    let bytes = image();
    let a = Analyzer::new(&bytes).unwrap();
    let [p, c, d] = members(&a);
    assert!(a.split_chain_graph(&[p, d]).is_err());
    assert!(a.split_chain_graph(&[p, d, c]).is_err());
    assert!(a.split_chain_graph(&[p, c, c]).is_err());
    assert!(a.split_chain_graph(&[p; 18]).is_err());
    assert!(
        a.split_chain_graph(&[
            p,
            RuntimeFunction {
                end_rva: c.end_rva - 1,
                ..c
            }
        ])
        .is_err()
    );
    for (at, value) in [
        (CODE + 0x51, 0xef),  // target 1041, inside the MOV
        (CODE + 7, 0x35),     // call to a child
        (CODE + 11, 0x90),    // fallthrough into intervening bytes
        (CODE + 0x44, 0x90),  // no reachable path to the grandchild
        (CODE + 0x50, 0xe9),  // transfer straddles row end
        (PDATA + 0x58, 0x0b), // wrong parent end
        (PDATA + 0x60, 0x22), // mixed version
        (SECTION + 79, 0xc0), // writable metadata
        (SECTION + 39, 0xe0), // writable code
    ] {
        let mut bad = bytes.clone();
        bad[at] = value;
        let b = Analyzer::new(&bad).unwrap();
        assert!(b.split_chain_graph(&members(&b)).is_err(), "{at:#x}");
    }
}

#[test]
fn split_chain_splits_an_adjacent_fallthrough_at_the_runtime_boundary() {
    let mut bytes = image();
    // The primary is still disjoint. The second and third rows now
    // meet, with an ordinary fallthrough into the grandchild.
    bytes[PDATA + 28] = 0x50;
    bytes[PDATA + 0x68] = 0x50;
    bytes[CODE + 0x46..CODE + 0x50].fill(0x90);
    let a = Analyzer::new(&bytes).unwrap();
    let g = a.split_chain_graph(&members(&a)).unwrap();
    let before = g.blocks.iter().find(|b| b.end_rva == 0x1050).unwrap();
    assert!(matches!(
        before.edges.as_slice(),
        [Edge {
            kind: EdgeKind::Fallthrough,
            target_rva: Some(0x1050),
            resolution: Resolution::Block,
            ..
        }]
    ));
    assert!(g.blocks.iter().any(|b| b.begin_rva == 0x1050));
    assert!(g.unvisited.is_empty());
    let [root, left, right] = members(&a);
    assert!(!a.split_fallthrough(&g, root, right));
    // The image entry cannot also serve as a private child.
    bytes[CODE + 0x44..CODE + 0x46].fill(0x90);
    let mut exported = bytes.clone();
    exported[0xa8..0xac].copy_from_slice(&right.begin_rva.to_le_bytes());
    let other = Analyzer::new(&exported).unwrap();
    assert!(!other.split_fallthrough(
        &other.split_chain_graph(&members(&other)).unwrap(),
        left,
        right
    ));
    let a = Analyzer::new(&bytes).unwrap();
    let mut g = a.split_chain_graph(&members(&a)).unwrap();
    assert!(a.split_fallthrough(&g, left, right));
    let before = g
        .blocks
        .iter_mut()
        .find(|b| b.end_rva == right.begin_rva)
        .unwrap();
    before.edges[0].kind = EdgeKind::Call;
    assert!(!a.split_fallthrough(&g, left, right));
}

#[test]
fn split_padding_is_checked_at_each_row_end() {
    let mut bytes = image();
    // Four INT3s immediately after the hot RET. The first child ends
    // in a JMP followed by a canonical eight-byte alignment instruction.
    bytes[PDATA + 4] = 0x10;
    bytes[PDATA + 0x58] = 0x10;
    bytes[PDATA + 28] = 0x50;
    bytes[PDATA + 0x68] = 0x50;
    bytes[CODE + 0x48..CODE + 0x50].copy_from_slice(&[0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]);
    let a = Analyzer::new(&bytes).unwrap();
    let rows = members(&a);
    let g = a.split_chain_graph(&rows).unwrap();
    assert!(a.preserved_gap_bytes(&g).is_err());
    assert_eq!(a.preserved_split_bytes(&g, &rows).unwrap(), 12);

    for (offset, value) in [
        (CODE + 12, 0x90),   // mixed NOP/INT3
        (CODE + 0x48, 0xc3), // live instruction in the alignment
        (CODE + 0x4c, 1),    // noncanonical NOP displacement
    ] {
        let mut bad = bytes.clone();
        bad[offset] = value;
        let b = Analyzer::new(&bad).unwrap();
        let joint = b.split_chain_graph(&rows).unwrap();
        assert!(
            b.preserved_split_bytes(&joint, &rows).is_err(),
            "{offset:#x}"
        );
    }
    // An incoming transfer from the unrelated middle row names padding.
    bytes[CODE + 0x20..CODE + 0x22].copy_from_slice(&[0xeb, 0xeb]);
    bytes[PDATA + 16] = 0x22;
    let b = Analyzer::new(&bytes).unwrap();
    let joint = b.split_chain_graph(&rows).unwrap();
    assert!(b.preserved_split_bytes(&joint, &rows).is_err());
}
