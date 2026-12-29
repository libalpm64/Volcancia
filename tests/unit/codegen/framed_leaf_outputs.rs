use super::*;
use cfg::{EdgeKind, Resolution};
use volcanica_x64::decode_typed;

fn run(bytes: &[u8]) -> bool {
    let mut acc = Accumulator::Scratch;
    let mut pc = 0;
    let offsets = BTreeSet::from([40]);
    while pc < bytes.len() {
        let i = decode_typed(&bytes[pc..], pc as u32).unwrap();
        if step(&i, &mut acc, &offsets).is_none() {
            return false;
        }
        pc += usize::from(i.len);
    }
    true
}

#[test]
fn output_is_a_single_dword_without_pointer_escape() {
    let load = [0x48, 0x8b, 0x44, 0x24, 40];
    let check = |suffix: &[u8]| run(&[&load[..], suffix, &[0xc3]].concat());
    assert!(check(&[0x89, 0x10]));
    assert!(check(&[0xc7, 0, 0, 0, 0, 0]));
    for bad in [
        &[][..],
        &[0x48, 0x89, 0x10],
        &[0x89, 0x50, 1],
        &[0x89, 0],
        &[0x8b, 0x10],
        &[0x48, 0x89, 0xc1, 0x89, 0x10],
        &[0x89, 0x10, 0x89, 0x10],
        &[0x89, 0x10, 0x48, 0x89, 0x01],
        &[0xe8, 0, 0, 0, 0, 0x89, 0x10],
    ] {
        assert!(!check(bad), "{bad:x?}");
    }
}

#[test]
fn scratch_and_frame_aliases_cannot_supply_output_addresses() {
    let body = [0x48, 0x8b, 0x44, 0x24, 40, 0x89, 0x10, 0xc3];
    assert!(run(&body));
    for bad in [
        &[0x89, 0x10][..],
        &[0x8b, 0x10],
        &[0x48, 0x8b, 0x44, 0x24, 48],
        &[0x8b, 0x44, 0x24, 42],
        &[0x48, 0x83, 0xec, 8],
        &[0x48, 0x89, 0xe1],
        &[0x8b, 0x55, 0],
    ] {
        assert!(!run(&[bad, &body].concat()), "{bad:x?}");
    }
}

fn block(begin: u32, bytes: &[u8], edges: &[(EdgeKind, u32)]) -> cfg::Block {
    let mut instructions = vec![];
    let mut at = begin;
    while at - begin < bytes.len() as u32 {
        let instruction = decode_typed(&bytes[(at - begin) as usize..], at).unwrap();
        let len = instruction.len;
        instructions.push(cfg::Located {
            rva: at,
            instruction,
        });
        at += u32::from(len);
    }
    cfg::Block {
        begin_rva: begin,
        end_rva: at,
        edges: edges
            .iter()
            .map(|&(kind, to)| cfg::Edge {
                from_rva: instructions.last().unwrap().rva,
                kind,
                target_rva: Some(i64::from(to)),
                resolution: Resolution::Block,
                target_owner_rva: None,
                slot_rva: None,
            })
            .collect(),
        instructions,
    }
}

#[test]
fn output_walk_checks_both_paths_and_budget() {
    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x100d,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: vec![
            block(
                0x1000,
                &[0x48, 0x8b, 0x44, 0x24, 40, 0x74, 3],
                &[(EdgeKind::Taken, 0x100a), (EdgeKind::Fallthrough, 0x1007)],
            ),
            block(0x1007, &[0x89, 0x10, 0xc3], &[]),
            block(0x100a, &[0x89, 0x08, 0xc3], &[]),
        ],
    };
    let check = |g: &cfg::Graph, mut n| bounded(g, &BTreeSet::from([40]), &mut n).is_some();
    assert!(check(&g, 9));
    assert!(!check(&g, 8));
    assert!(bounded(&g, &BTreeSet::from([40, 48]), &mut 10).is_none());
    g.blocks[0].edges[0].resolution = Resolution::OtherRange;
    assert!(!check(&g, 10));
    g.blocks[0].edges[0].resolution = Resolution::Block;
    g.blocks[2] = block(0x100a, &[0x8b, 0x08, 0xc3], &[]);
    assert!(!check(&g, 10));
}

#[test]
fn scalar_output_allows_only_one_exact_store() {
    // Load the fifth pointer and use it to store one scalar result.
    let load = [0x48, 0x8b, 0x44, 0x24, 40];
    let store = [0xf3, 0x0f, 0x11, 0x08];
    let check = |body: &[u8]| run(&[&load[..], body, &[0xc3]].concat());
    assert!(check(&store));
    assert!(check(&[&[0xf3, 0x0f, 0x59, 0x49, 20][..], &store].concat()));
    for bad in [
        &[0xf2, 0x0f, 0x11, 0x08][..],   // double
        &[0xf3, 0x0f, 0x11, 0x48, 1],    // offset
        &[0xf3, 0x0f, 0x10, 0x08],       // read
        &[0xf3, 0x0f, 0x11, 0x09],       // another base
        &[0x66, 0x0f, 0x6e, 0xc0],       // copy the pointer to XMM
        &[0xf3, 0x0f, 0x2a, 0xc0],       // convert the pointer
        &[0xf3, 0x0f, 0x59, 0x0c, 0x01], // pointer index
        &store,
    ] {
        assert!(!check(&[bad, &store].concat()), "{bad:x?}");
    }
    assert!(!check(&[&store[..], &[0xf3, 0x0f, 0x10, 0x08]].concat()));
}

#[test]
fn delayed_overwrite_cannot_use_returned_output_pointer() {
    let kill = [0x48, 0x8d, 0x45, 0xf4];
    let load = [0xf3, 0x0f, 0x10, 0x5d, 0x60];
    let ok = |ins: &[u8], mut budget| discarded(&block(0x1000, ins, &[]), &mut budget).is_some();
    assert!(ok(&[&load[..], &kill].concat(), 2));
    assert!(!ok(&[&load[..], &kill].concat(), 1));
    assert!(!ok(&load, 2));
    for bad in [
        &[0xf3, 0x0f, 0x10, 0x18][..],   // read through RAX
        &[0xf3, 0x0f, 0x11, 0x5d, 0x60], // store
        &[0x48, 0x8b, 0xc8],             // copy
        &[0x74, 0],                      // branch
    ] {
        assert!(!ok(&[bad, &kill].concat(), 2));
    }
}

#[test]
fn discovered_leaf_rejects_nonvolatile_clobbers() {
    for (bytes, ok) in [
        (&[0x8b, 0xc2][..], true),
        (&[0x8b, 0xda], false),
        (&[0xf3, 0x0f, 0x10, 0x09], true),
        (&[0xf3, 0x0f, 0x10, 0x31], false),
    ] {
        assert_eq!(volatile_only(&decode_typed(bytes, 0).unwrap()), ok);
    }
}

#[test]
fn byte_window_bounds_every_load_and_store() {
    let bytes = [
        0x0f, 0xb6, 0x51, 3, 0x0f, 0xb6, 0x01, 0x88, 0x41, 3, 0x88, 0x11, 0xc3,
    ];
    let check = |data: &[u8]| byte_window(&block(0x1000, data, &[]).instructions).is_some();
    assert!(check(&bytes));
    for (p, x) in [
        (3, 4),
        (3, 255),
        (9, 4),
        (9, 255),
        (2, 0x52),
        (2, 0x49),
        (8, 0x49),
        (8, 0x59),
    ] {
        let mut bad = bytes;
        bad[p] = x;
        assert!(!check(&bad), "{p}: {x}");
    }
    for bad in [
        &[0x88, 0x11][..],         // store before definition
        &[0x48, 0x89, 0xc8],       // copy the pointer
        &[0x0f, 0xb6, 0x19],       // nonvolatile destination
        &[0x0f, 0xb6, 0x04, 0x11], // indexed address
        &[0xe8, 0, 0, 0, 0],
    ] {
        assert!(!check(&[bad, &bytes].concat()));
    }
    assert!(!check(&bytes[..12]));
}
