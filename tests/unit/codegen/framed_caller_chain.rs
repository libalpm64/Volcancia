use super::*;

fn row(begin_rva: u32, end_rva: u32) -> RuntimeFunction {
    RuntimeFunction {
        begin_rva,
        end_rva,
        unwind_rva: 0x4000,
    }
}

fn caller() -> cfg::Block {
    cfg::Block {
        begin_rva: 0x1040,
        end_rva: 0x1080,
        instructions: vec![],
        edges: vec![cfg::Edge {
            from_rva: 0x107b,
            kind: cfg::EdgeKind::Call,
            target_rva: Some(0x3000),
            resolution: cfg::Resolution::OtherRange,
            target_owner_rva: Some(0x3000),
            slot_rva: None,
        }],
    }
}

#[test]
fn caller_extent_requires_the_proven_final_table_row() {
    let child = row(0x1040, 0x1080);
    let table = row(0x1080, 0x10c0);
    let blocks = [caller()];
    let extent = |tail| caller_code_end(child, table, tail, &blocks);
    assert_eq!(extent(None), Some(0x10c0));
    assert_eq!(extent(Some(table)), Some(0x1080));
    assert_eq!(extent(Some(child)), None);
    let other = RuntimeFunction {
        unwind_rva: 0x5000,
        ..table
    };
    assert_eq!(extent(Some(other)), None);
    assert_eq!(caller_code_end(table, table, Some(table), &blocks), None);
}

#[test]
fn caller_table_rejects_live_code_and_incoming_edges() {
    let child = row(0x1040, 0x1080);
    let table = row(0x1080, 0x10c0);
    let extent = |block| caller_code_end(child, table, Some(table), &[block]);
    let mut block = caller();
    block.end_rva += 1;
    assert_eq!(extent(block), None);
    for target in [0x1080, 0x1084, 0x10bf] {
        let mut block = caller();
        block.edges[0].target_rva = Some(target);
        assert_eq!(extent(block), None);
    }
    let mut block = caller();
    block.edges[0].target_rva = Some(0x10c0);
    assert_eq!(extent(block), Some(0x1080));
}
