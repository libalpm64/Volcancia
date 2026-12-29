#[test]
fn register_target_requires_an_unbroken_full_width_definition() {
    use volcanica_x64::decode_typed;
    let check = |extra: &[u8]| {
        let mut bytes = vec![0x48, 0x8d, 0x05, 0xf9, 0x0f, 0, 0, 0x49, 0x89, 0xc2];
        bytes.extend(extra);
        bytes.extend([0x41, 0xff, 0xd2]);
        let mut block = cfg::Block {
            begin_rva: 0x1000,
            end_rva: 0x1000 + bytes.len() as u32,
            instructions: vec![],
            edges: vec![],
        };
        let mut pos = 0;
        while pos < bytes.len() {
            let rva = 0x1000 + pos as u32;
            let instruction = decode_typed(&bytes[pos..], rva).unwrap();
            pos += instruction.len as usize;
            block.instructions.push(cfg::Located { rva, instruction });
        }
        register_call(&block)
    };
    assert_eq!(check(&[]), Some((0x2000, 0x100a, 0x1000)));
    assert_eq!(check(&[0x41, 0xb2, 0]), None);
    assert_eq!(check(&[0x45, 0x31, 0xd2]), None);
    assert_eq!(check(&[0xff, 0xd0]), None);
}

#[test]
fn switch_case_witness_requires_matching_local_field_store() {
    let loc = |rva, code: &[u8]| cfg::Located {
        rva,
        instruction: volcanica_x64::decode_typed(code, rva).unwrap(),
    };
    let arm = cfg::Block {
        begin_rva: 0x1000,
        end_rva: 0x1009,
        instructions: vec![
            loc(0x1000, &[0x48, 0x8d, 5, 0xf9, 0x0f, 0, 0]),
            loc(0x1007, &[0xeb, 7]),
        ],
        edges: vec![cfg::Edge {
            from_rva: 0x1007,
            kind: EdgeKind::Jump,
            target_rva: Some(0x1010),
            resolution: Resolution::Block,
            target_owner_rva: None,
            slot_rva: None,
        }],
    };
    let mut g = cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1014,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        issues: vec![],
        unvisited: vec![],
        exception: None,
        blocks: vec![
            arm,
            cfg::Block {
                begin_rva: 0x1010,
                end_rva: 0x1014,
                instructions: vec![loc(0x1010, &[0x48, 0x89, 0x43, 8])],
                edges: vec![],
            },
        ],
    };
    assert_eq!(case_field(&g, &g.blocks[0]), Some(0x2000));
    g.blocks[0].edges[0].resolution = Resolution::OtherRange;
    assert_eq!(case_field(&g, &g.blocks[0]), None);
    g.blocks[0].edges[0].resolution = Resolution::Block;
    for code in [
        [0x48, 0x89, 0x4b, 8],
        [0x48, 0x89, 0x43, 9],
        [0x48, 0x8b, 0x43, 8],
        [0x48, 0x89, 0x40, 8],
    ] {
        g.blocks[1].instructions[0] = loc(0x1010, &code);
        assert_eq!(case_field(&g, &g.blocks[0]), None);
    }
}
