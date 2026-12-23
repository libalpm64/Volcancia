//! Binding evidence and preconditions for the two bounded memory contracts.
use super::*;
use ir::MemoryRoutine;

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct MemoryImport {
    pub thunk_rva: u32,
    pub slot_rva: u32,
    pub symbol: String,
    pub routine: MemoryRoutine,
}

#[derive(Debug, Serialize)]
pub struct MemoryCall {
    pub import: MemoryImport,
    /// None requires a separately tracked bounded entry argument.
    pub bytes: Option<u32>,
}

fn routine(symbol: &str) -> Option<MemoryRoutine> {
    let (dll, name) = symbol.split_once('!')?;
    if !matches!(
        dll.to_ascii_lowercase().as_str(),
        "msvcrt.dll"
            | "ucrtbase.dll"
            | "vcruntime140.dll"
            | "api-ms-win-crt-string-l1-1-0.dll"
            | "api-ms-win-crt-private-l1-1-0.dll"
    ) {
        return None;
    }
    match name {
        "memset" => Some(MemoryRoutine::Memset),
        "memcpy" => Some(MemoryRoutine::Memcpy),
        _ => None,
    }
}

/// The import declaration identifies a possible contract. This never reads
/// a loaded pointer or claims to identify the implementation at runtime.
pub fn memory_import(a: &Analyzer<'_>, thunk_rva: u32) -> Option<MemoryImport> {
    let (slot_rva, symbol) = import_slot(a, thunk_rva)?;
    Some(MemoryImport {
        thunk_rva,
        slot_rva,
        symbol: symbol.to_owned(),
        routine: routine(symbol)?,
    })
}

pub(super) fn import_slot<'a>(a: &'a Analyzer<'_>, thunk_rva: u32) -> Option<(u32, &'a str)> {
    let graph = a.at(thunk_rva).ok()?;
    if graph.origin != cfg::Origin::ImportThunk
        || graph.range.begin_rva != thunk_rva
        || !graph.issues.is_empty()
        || graph.blocks.len() != 1
    {
        return None;
    }
    let [jump] = graph.blocks[0].instructions.as_slice() else {
        return None;
    };
    let inst = &jump.instruction;
    if jump.rva != thunk_rva
        || inst.flow != Flow::Jump
        || inst.len != 6
        || inst.modifier.is_some()
        || !matches!(inst.operands.as_slice(), [base_mem!("rip", _, 64)])
    {
        return None;
    }
    let slot_rva = graph
        .edges()
        .find(|e| e.kind == cfg::EdgeKind::Jump)?
        .slot_rva?;
    let symbol = a.imports().get(&slot_rva)?;
    Some((slot_rva, symbol))
}

/// Only a literal or its zero extension at this site is a size proof.
/// Branch-dependent and overwritten sizes cannot borrow a prior constant.
pub(super) fn length(block: &ir::Block, site: &ir::DirectCall) -> Result<Option<u32>> {
    let mut id = site.inputs[&Location::R8];
    for d in block.definitions.iter().rev() {
        if d.value != id {
            continue;
        }
        match d.op {
            Op::Constant { bits } => {
                return u32::try_from(bits)
                    .ok()
                    .filter(|&n| n <= 4096)
                    .context("import length outside budget")
                    .map(Some);
            }
            Op::Extend {
                source,
                signed: false,
            } => id = source,
            _ => break,
        }
    }
    Ok(None)
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_library.rs"]
mod tests;
