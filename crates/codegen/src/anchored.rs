//! Source-slot lowering for the identity-preserving fixture check.
//! Keep instruction boundaries and native exceptional behavior invariant.
use super::*;
use volcanica_ir::Value;
use volcanica_x64::{decode_typed, encode};

#[derive(Debug)]
pub struct SourceSlot {
    pub rva: u32,
    pub instruction: Decoded,
    pub ids: Vec<Value>,
    /// None requires exact preservation of the original span.
    pub encoding: Option<Vec<u8>>,
    pub reason: Option<&'static str>,
}

impl SourceSlot {
    /// Independently reproduce a preserved slot. An exact match is required
    /// even when multiple encodings decode to the same operands. Never copy
    /// the reference span as a substitute for encoder output.
    pub fn exact_encoding(&self, original: &[u8]) -> Option<Vec<u8>> {
        if self.encoding.is_some() || original.len() != usize::from(self.instruction.len) {
            return None;
        }
        [encode::encode, encode::anchored, encode::size_before_lock]
            .into_iter()
            .find_map(|emit| {
                let bytes = emit(&self.instruction).ok()?.bytes;
                (bytes == original && decode_typed(&bytes, self.rva).ok()? == self.instruction)
                    .then_some(bytes)
            })
    }
}

fn slot(
    i: &Decoded,
    at: u32,
    prologue_end: u32,
    code: Option<&Decoded>,
) -> Result<(Option<Vec<u8>>, Option<&'static str>)> {
    let keep = |why| Ok((None, Some(why)));
    if at < prologue_end {
        return keep("prologue");
    }
    if matches!(i.mnemonic, "div" | "idiv") {
        return keep("native_division");
    }
    if matches!(i.mnemonic, "nop" | "leave" | "pop")
        || i.operands.iter().any(|o| {
            matches!(
                o,
                Operand::Register {
                    name: "rsp" | "rbp",
                    ..
                }
            )
        })
    {
        return keep("frame_or_padding");
    }
    if i.flow == Flow::Return && !i.operands.is_empty() {
        return keep("return_width");
    }
    let Some(selected) = code else {
        return keep("original_transfer");
    };
    ensure!(
        i.mnemonic == selected.mnemonic && i.flow == selected.flow,
        "transfer or instruction changed"
    );
    let mut native = selected.clone();
    if i.direct_target().is_some() {
        // Local edges, image calls and their return slots stay at their source RVAs.
        native.operands.clone_from(&i.operands);
    }
    native.len = i.len;
    ensure!(&native == i, "selected operands differ at {at:#x}");
    let encoding = encode::anchored(&native)?;
    if encoding.bytes.len() != usize::from(i.len) {
        return keep("encoding_width");
    }
    ensure!(
        decode_typed(&encoding.bytes, at)? == *i,
        "slot mismatch at {at:#x}"
    );
    Ok((Some(encoding.bytes), None))
}

/// Produce only proven, width-identical encodings. The same verified SSA
/// shape must match after optimization. No relayout, relaxation or padding.
pub fn source_layout(a: &Analyzer<'_>, f: &Function) -> Result<Vec<SourceSlot>> {
    Ok(source_layout_with_allocation(a, f)?.0)
}

/// Same no-spill check as source_layout, with the actual register bank peaks
/// after matching machine instructions to the verified SSA.
pub fn source_layout_with_allocation(
    a: &Analyzer<'_>,
    f: &Function,
) -> Result<(Vec<SourceSlot>, Allocation)> {
    f.verify()?;
    let start = f.range.begin_rva;
    let graph = lowering::graph_for_lift(a, start)?;
    let prologue_end = start
        .checked_add(
            a.map()
                .lookup(start)
                .and_then(|r| r.unwind.as_ref())
                .map_or(0, |u| u.prologue_size.into()),
        )
        .context("prologue wraps")?;
    let mut slots = Vec::new();
    let mut stats = Allocation::default();
    let vector_homes = allocate::vector_homes(&graph);
    for (&at, b) in &f.blocks {
        let source = graph
            .blocks
            .iter()
            .find(|s| s.begin_rva == at)
            .context("block lost source")?;
        let (tiles, exit) = select::cover(a, b, source)?;
        let mut forms = tiles
            .iter()
            .map(|t| (t.code.sources[0], t.code.inst.clone()))
            .collect::<BTreeMap<_, _>>();
        if let Some(end) = exit
            && !matches!(b.exit, Exit::UnknownTarget { .. })
        {
            forms.insert(b.exit_rva, end.inst);
        }
        allocate::assign(b, tiles, &mut stats, 14, vector_homes)?;
        for loc in &source.instructions {
            let rva = loc.rva;
            let i = &loc.instruction;
            let (encoding, reason) = slot(i, rva, prologue_end, forms.get(&rva))?;
            slots.push(SourceSlot {
                rva,
                instruction: i.clone(),
                ids: b
                    .definitions
                    .iter()
                    .filter(|d| d.rva == rva)
                    .map(|d| d.value)
                    .collect(),
                encoding,
                reason,
            });
        }
    }
    Ok((slots, stats))
}

#[cfg(test)]
#[path = "../../../tests/unit/codegen/anchored.rs"]
mod tests;
