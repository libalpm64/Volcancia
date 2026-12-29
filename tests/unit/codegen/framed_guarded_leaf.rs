use super::*;
#[test]
fn guarded_leaf_keeps_only_recorded_shadow_accesses() {
    let mut pc = 0x1000u32;
    let mut block = |mut bytes: &[u8], edges: &[(EdgeKind, i64)]| {
        let begin_rva = pc;
        let mut instructions = vec![];
        while !bytes.is_empty() {
            let instruction = volcanica_x64::decode_typed(bytes, pc).unwrap();
            let rva = pc;
            pc += u32::from(instruction.len);
            bytes = &bytes[instruction.len as usize..];
            instructions.push(cfg::Located { rva, instruction });
        }
        let from_rva = instructions.last().unwrap().rva;
        let edges = edges
            .iter()
            .map(|&(kind, target)| cfg::Edge {
                kind,
                from_rva,
                target_rva: Some(target),
                resolution: Resolution::Block,
                target_owner_rva: None,
                slot_rva: None,
            })
            .collect();
        cfg::Block {
            begin_rva,
            end_rva: pc,
            instructions,
            edges,
        }
    };
    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1012,
            unwind_rva: Some(0x2000),
        },
        origin: cfg::Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: vec![
            block(
                &[0x85, 0xc0, 0x74, 13],
                &[(EdgeKind::Taken, 0x1011), (EdgeKind::Fallthrough, 0x1004)],
            ),
            block(
                &[
                    0x48, 0x89, 0x5c, 0x24, 8, 0x48, 0x8b, 0xd9, 0x48, 0x8b, 0x5c, 0x24, 8,
                ],
                &[(EdgeKind::Fallthrough, 0x1011)],
            ),
            block(&[0xc3], &[]),
        ],
    };
    let mut u = UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 9,
        frame_register: None,
        frame_offset: 0,
        stack_bytes: 0,
        codes: vec![Code {
            end_offset: 9,
            op: Operation::Save {
                register: 3,
                offset: 8,
            },
        }],
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    };
    assert_eq!(guarded_home_leaf(&g, &u), Some(32));
    u.codes[0].end_offset = 8;
    assert!(guarded_home_leaf(&g, &u).is_none());
    u.codes[0].end_offset = 9;
    for code in [
        &[0x48, 0x8b, 0xdc][..],
        &[0x48, 0x8b, 0x5c, 0x24, 40],
        &[0x53],
        &[0xff, 0xd0],
    ] {
        g.blocks[1].instructions[1].instruction =
            volcanica_x64::decode_typed(code, 0x1009).unwrap();
        assert!(guarded_home_leaf(&g, &u).is_none());
    }
}
