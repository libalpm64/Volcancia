//! Common inputs for codegen unit tests. Keep nonstandard unwind records,
// frame pointers, exception edges and graph issues explicit at the call site.
use crate::framed::Frame;
use volcanica_core::{cfg, unwind::UnwindInfo};

pub fn frame(allocation: u32) -> Frame {
    Frame {
        allocation,
        saved: vec![],
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    }
}

pub fn unwind() -> UnwindInfo {
    UnwindInfo {
        version: 1,
        epilogues: vec![],
        prologue_size: 0,
        frame_register: None,
        frame_offset: 0,
        codes: vec![],
        stack_bytes: 0,
        exception_handler: false,
        termination_handler: false,
        handler_rva: None,
        chain: None,
    }
}

/// Preserve the recorded end offset and operation fields verbatim.
/// In particular, do not infer sizes or fix inconsistent prologues.
pub mod unwind_code {
    use volcanica_core::unwind::{Code, Operation};

    pub fn allocate(end_offset: u8, bytes: u32) -> Code {
        Code {
            end_offset,
            op: Operation::Allocate { bytes },
        }
    }

    pub fn push(end_offset: u8, register: u8) -> Code {
        Code {
            end_offset,
            op: Operation::Push { register },
        }
    }

    pub fn save(end_offset: u8, register: u8, offset: u32) -> Code {
        Code {
            end_offset,
            op: Operation::Save { register, offset },
        }
    }

    pub fn save_xmm(end_offset: u8, register: u8, offset: u32) -> Code {
        Code {
            end_offset,
            op: Operation::SaveXmm { register, offset },
        }
    }
}

pub fn graph(
    begin_rva: u32,
    end_rva: u32,
    unwind_rva: Option<u32>,
    blocks: Vec<cfg::Block>,
) -> cfg::Graph {
    cfg::Graph {
        origin: cfg::Origin::Runtime,
        range: cfg::CodeRange {
            begin_rva,
            end_rva,
            unwind_rva,
        },
        blocks,
        exception: None,
        issues: vec![],
        unvisited: vec![],
    }
}

pub fn edge(
    from_rva: u32,
    kind: cfg::EdgeKind,
    target_rva: Option<i64>,
    resolution: cfg::Resolution,
) -> cfg::Edge {
    cfg::Edge {
        from_rva,
        kind,
        target_rva,
        resolution,
        target_owner_rva: None,
        slot_rva: None,
    }
}

pub fn located(rva: u32, bytes: &[u8]) -> cfg::Located {
    cfg::Located {
        rva,
        instruction: volcanica_x64::decode_typed(bytes, rva).unwrap(),
    }
}

/// Decode exactly the supplied bytes. Fixtures supply their own boundaries
/// and edges so they can also model intentionally inconsistent graphs.
pub fn block(begin_rva: u32, mut bytes: &[u8]) -> cfg::Block {
    let mut instructions = vec![];
    let mut end_rva = begin_rva;
    while !bytes.is_empty() {
        let item = located(end_rva, bytes);
        end_rva += u32::from(item.instruction.len);
        bytes = &bytes[usize::from(item.instruction.len)..];
        instructions.push(item);
    }
    cfg::Block {
        begin_rva,
        end_rva,
        instructions,
        edges: vec![],
    }
}

pub fn local_block(start: u32, bytes: &[u8], targets: &[(cfg::EdgeKind, u32)]) -> cfg::Block {
    let mut b = block(start, bytes);
    for &(kind, to) in targets {
        let from = b.instructions.last().unwrap().rva;
        b.edges
            .push(edge(from, kind, Some(to.into()), cfg::Resolution::Block));
    }
    b
}
