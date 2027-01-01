//! Single-block runtime fixtures. Each slice is exactly one instruction.
//! Callers choose the decoder so slot and ordinary rules stay distinct.
use super::{cfg, x64};

pub fn runtime<'a>(
    begin_rva: u32,
    code: impl IntoIterator<Item = &'a [u8]>,
    decode: impl Fn(&[u8], u32) -> x64::Decoded,
) -> cfg::Graph {
    let mut end_rva = begin_rva;
    let instructions = code
        .into_iter()
        .map(|bytes| {
            let rva = end_rva;
            let instruction = decode(bytes, rva);
            assert_eq!(
                usize::from(instruction.len),
                bytes.len(),
                "fixture boundary at {rva:#x}"
            );
            end_rva += u32::from(instruction.len);
            cfg::Located { rva, instruction }
        })
        .collect();
    cfg::Graph {
        range: cfg::CodeRange {
            begin_rva,
            end_rva,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks: vec![cfg::Block {
            begin_rva,
            end_rva,
            instructions,
            edges: vec![],
        }],
        exception: None,
        issues: vec![],
        unvisited: vec![],
    }
}

pub fn typed(bytes: &[u8], pc: u32) -> x64::Decoded {
    x64::decode_typed(bytes, pc).unwrap()
}
