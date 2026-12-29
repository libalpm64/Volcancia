use super::*;
use volcanica_core::cfg::{Block, Span};

fn row(begin: u32) -> RuntimeFunction {
    RuntimeFunction {
        begin_rva: begin,
        end_rva: begin + 16,
        unwind_rva: begin + 0x4000,
    }
}

#[test]
fn split_index_checks_nested_parents_and_returns_every_sibling_in_rva_order() {
    let [root, a, b, c] = [0x1000, 0x1010, 0x2000, 0x3000].map(row);
    let mut index = ChainIndex::default();
    index.0.insert(root.begin_rva, vec![(root, a)]);
    // One contiguous child still takes the ordinary layout path.
    assert!(index.collect(root).is_err());
    index.0.insert(a.begin_rva, vec![(a, c)]);
    assert_eq!(index.collect(root).unwrap(), [root, a, c]);
    index.0.get_mut(&root.begin_rva).unwrap().push((root, b));
    assert_eq!(index.collect(root).unwrap(), [root, a, b, c]);
    for wrong in [
        RuntimeFunction {
            end_rva: a.end_rva + 1,
            ..a
        },
        RuntimeFunction {
            unwind_rva: a.unwind_rva + 4,
            ..a
        },
    ] {
        index.0.insert(a.begin_rva, vec![(wrong, c)]);
        assert!(index.collect(root).is_err());
    }
    for bad in [root, a, b, row(b.end_rva - 1)] {
        index.0.insert(a.begin_rva, vec![(a, bad)]);
        assert!(index.collect(root).is_err());
    }
}

#[test]
fn sibling_width_and_parent_depth_have_separate_limits() {
    let root = row(0x1000);
    let mut siblings = ChainIndex::default();
    let mut nested = ChainIndex::default();
    let mut parent = root;
    for n in 1..=MAX_SPLIT_ROWS {
        let child = row(0x1000 + n as u32 * 32);
        siblings
            .0
            .entry(root.begin_rva)
            .or_default()
            .push((root, child));
        nested.0.insert(parent.begin_rva, vec![(parent, child)]);
        assert_eq!(siblings.collect(root).is_ok(), n < MAX_SPLIT_ROWS);
        assert_eq!(nested.collect(root).is_ok(), n <= MAX_CHAIN_DEPTH);
        parent = child;
    }
}

#[test]
fn only_bytes_inside_the_chain_can_be_code_or_padding() {
    let rows = [row(0x1000), row(0x2000)];
    let block = |begin_rva, end_rva| Block {
        begin_rva,
        end_rva,
        instructions: vec![],
        edges: vec![],
    };
    let mut graph = Graph {
        range: volcanica_core::cfg::CodeRange {
            end_rva: 0x2010,
            ..rows[0].into()
        },
        origin: Origin::Runtime,
        exception: None,
        issues: vec![],
        blocks: vec![block(0x1000, 0x100c), block(0x2000, 0x2010)],
        unvisited: vec![Span {
            begin_rva: 0x100c,
            end_rva: 0x1010,
        }],
    };
    verify_split_spans(&graph, &rows).unwrap();
    for end in [0x100b, 0x100f, 0x1011, 0x2000] {
        graph.unvisited[0].end_rva = end;
        assert!(verify_split_spans(&graph, &rows).is_err());
    }
    graph.unvisited.clear();
    graph.blocks[0].end_rva = 0x1010;
    verify_split_spans(&graph, &rows).unwrap();
    graph.blocks.insert(1, block(0x1010, 0x2000));
    assert!(verify_split_spans(&graph, &rows).is_err());
    graph.blocks.remove(1);
    graph.blocks[1].begin_rva += 1;
    assert!(verify_split_spans(&graph, &rows).is_err());
}

#[path = "../core/split_fixture.rs"]
mod fixture;

#[test]
fn split_v2_epilogues_are_local_to_each_complete_runtime_row() {
    use fixture::{CODE, PDATA};
    let mut bytes = fixture::image();
    // Remove the unused trailing NOP from the middle row, and make
    // the last child a second return, with its own v2 epilogue.
    bytes[PDATA + 28] = 0x48;
    bytes[PDATA + 40] = 0x51;
    bytes[CODE + 0x50] = 0xc3;
    bytes[PDATA + 0x40..PDATA + 0x48].copy_from_slice(&[2, 0, 2, 0, 1, 0x16, 0, 6]);
    bytes[PDATA + 0x50] = 0x22;
    bytes[PDATA + 0x60..PDATA + 0x68].copy_from_slice(&[0x22, 0, 2, 0, 1, 0x16, 0, 6]);
    bytes.copy_within(PDATA + 24..PDATA + 36, PDATA + 0x68);
    let a = Analyzer::new(&bytes).unwrap();
    let mut image = Image::new(&a).unwrap();
    let primary = a.map().lookup(0x1000).unwrap().range;
    assert!(image.has_split_chain_candidate(primary));
    let rows = image.split_chain_rows(primary).unwrap();
    assert_eq!(rows.len(), 3);
    assert!(image.split_chain_layout(&rows[..2]).is_err());
    let (layout, _) = image.split_chain_layout(&rows).unwrap();
    let last = layout.placement_offset(0x1050).unwrap() as usize;
    assert!(layout.unwind_spans.contains(&(11..12)));
    assert!(layout.unwind_spans.contains(&(last..last + 1)));
    assert!(layout.placement_offset(0x1020).is_err());

    // A loader write to the grandchild's parent triple voids the proof.
    image.fields.insert(0x2068, 4);
    assert!(image.split_chain_rows(primary).is_err());

    // Keep the link valid but omit the child's own RET descriptor.
    bytes[PDATA + 0x62] = 0;
    bytes.copy_within(PDATA + 24..PDATA + 36, PDATA + 0x64);
    let a = Analyzer::new(&bytes).unwrap();
    let image = Image::new(&a).unwrap();
    let rows = image.split_chain_rows(primary).unwrap();
    assert!(image.split_chain_layout(&rows).is_err());
}
