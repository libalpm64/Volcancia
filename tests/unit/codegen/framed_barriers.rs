use super::*;
use ir::{Block, Target, Value};

#[test]
fn residual_reads_follow_only_paths_still_missing_bytes() {
    let target = |rva| Target {
        rva,
        arguments: BTreeMap::new(),
    };
    let block = |exit| Block {
        exit,
        exit_rva: 0,
        params: BTreeMap::new(),
        definitions: vec![],
    };
    let mut f = Function {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: 40,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: BTreeMap::from([
            (
                0,
                block(Exit::Branch {
                    condition: Value(0),
                    taken: target(10),
                    otherwise: target(20),
                }),
            ),
            (10, block(Exit::Jump { target: target(30) })),
            (20, block(Exit::Jump { target: target(30) })),
            (
                30,
                block(Exit::Return {
                    outputs: BTreeMap::new(),
                }),
            ),
        ]),
    };
    let check = |f: &Function, width, preserves, barrier, bottom| {
        let op = |read: bool, bytes, source_rva| Access {
            entry_offset: -16,
            source_rva,
            preserves_bytes: !read && preserves,
            read,
            write: !read,
            bytes,
        };
        let events = BTreeMap::from([
            (0, vec![]),
            (10, vec![op(false, width, 12)]),
            (20, vec![]),
            (30, vec![op(true, 8, 31)]),
        ]);
        after_barriers(
            f,
            &events,
            &BTreeSet::from([31]),
            &BTreeMap::from([(barrier, vec![barrier + 5])]),
            bottom,
        )
    };
    let private = Some(-64);
    assert!(check(&f, 8, false, 10, None).is_err());
    check(&f, 8, false, 10, private).unwrap();
    assert!(check(&f, 4, false, 10, private).is_err());
    assert!(check(&f, 8, true, 10, private).is_err());
    assert!(check(&f, 8, false, 10, Some(-40)).is_err());
    assert!(check(&f, 8, false, 20, private).is_err());
    // A barrier after the read reaches that same read on the next iteration.
    check(&f, 8, false, 30, private).unwrap();
    f.blocks.get_mut(&30).unwrap().exit = Exit::Jump { target: target(30) };
    assert!(check(&f, 8, false, 30, private).is_err());
}

#[test]
fn frame_atomic_requires_matching_address_site_width_and_effects() {
    let frame = Frame {
        saved: vec![3],
        allocation: 48,
        frame_pointer: Some(-24),
        frame_offset: 32,
        prologue: vec![],
    };
    let mut ops = [Access {
        source_rva: 12,
        entry_offset: -56,
        bytes: 4,
        read: true,
        write: true,
        preserves_bytes: false,
    }];
    assert_eq!(direct_slot(&frame, &ops, 12, Some("rsp"), 0, 4), Some(-56));
    assert_eq!(
        direct_slot(&frame, &ops, 12, Some("rbp"), -32, 4),
        Some(-56)
    );
    for (pc, base, disp, w) in [
        (11, "rsp", 0, 4),
        (12, "rax", 0, 4),
        (12, "rsp", 1, 4),
        (12, "rsp", 0, 8),
        (12, "rbp", i32::MIN, 4),
    ] {
        assert_eq!(direct_slot(&frame, &ops, pc, Some(base), disp, w), None);
    }
    ops[0].write = false;
    assert_eq!(direct_slot(&frame, &ops, 12, Some("rsp"), 0, 4), None);
}
