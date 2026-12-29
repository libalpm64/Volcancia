//! Closed RVA switches with a live target register. Use only unreachable
//! NOP spans inside a frameless leaf, never move an existing instruction.
use super::*;
use crate::structural::{Fragment, StructuralIr};

#[derive(Default)]
pub(super) struct Plan {
    // Source table word -> source-relative entry of a repair sequence.
    words: BTreeMap<u32, u32>,
    patches: BTreeMap<u32, Vec<u8>>,
}

fn branch(pc: u32, target: u32) -> Option<Vec<u8>> {
    let d = i64::from(target) - i64::from(pc);
    if let Ok(short) = i8::try_from(d - 2) {
        return Some(vec![0xeb, short as u8]);
    }
    let mut bytes = vec![0xe9];
    bytes.extend(i32::try_from(d - 5).ok()?.to_le_bytes());
    Some(bytes)
}

// Restore the original zero-extended RVA then replay the very same
// ADD. Direct jumps between the pieces preserve all flags and registers.
fn place(
    space: &mut BTreeMap<u32, usize>,
    plan: &mut Plan,
    reg: u8,
    add: &[u8],
    target: u32,
) -> Option<u32> {
    let mut mov = Vec::new();
    if reg >= 8 {
        mov.push(0x41);
    }
    mov.push(0xb8 | (reg & 7));
    mov.extend(target.to_le_bytes());
    let join = |at: u32, code: &[u8], dest: u32| {
        let mut buf = code.to_vec();
        buf.extend(branch(at.checked_add(code.len() as u32)?, dest)?);
        (buf.len() <= *space.get(&at)?).then_some(buf)
    };
    let mut whole = mov.clone();
    whole.extend(add);
    for &at in space.keys() {
        if let Some(bytes) = join(at, &whole, target) {
            plan.patches.insert(at, bytes);
            space.remove(&at);
            return Some(at);
        }
    }
    for &at in space.keys() {
        for &next in space.keys() {
            if at != next
                && let Some(head) = join(at, &mov, next)
                && let Some(tail) = join(next, add, target)
            {
                plan.patches.insert(at, head);
                plan.patches.insert(next, tail);
                space.remove(&at);
                space.remove(&next);
                return Some(at);
            }
        }
    }
    None
}

fn target_register(block: &cfg::Block, load: u32) -> Option<(u8, &cfg::Located)> {
    use Operand::*;
    let [.., base, mov, add, jmp] = block.instructions.as_slice() else {
        return None;
    };
    let [
        addr @ Register { bits: 64, .. },
        Memory {
            base: Some("rip"),
            index: None,
            segment: None,
            address_bits: 64,
            displacement,
            ..
        },
    ] = base.instruction.operands.as_slice()
    else {
        return None;
    };
    let [
        dst @ Register { bits: 32, .. },
        Memory {
            base: Some(name),
            bits: 32,
            ..
        },
    ] = mov.instruction.operands.as_slice()
    else {
        return None;
    };
    let [wide @ Register { bits: 64, .. }, rhs] = add.instruction.operands.as_slice() else {
        return None;
    };
    let r = reg_num(*dst)?;
    let image = reg_num(*addr)?;
    (mov.rva == load
        && [base, mov, add, jmp].map(|l| l.instruction.mnemonic) == ["lea", "mov", "add", "jmp"]
        && [base, mov, add, jmp]
            .iter()
            .all(|l| l.instruction.modifier.is_none())
        && i64::from(base.rva) + i64::from(base.instruction.len) + i64::from(*displacement) == 0
        && *rhs == *addr
        && image != r
        && image != 4
        && integer_view(name, 64)?.0 == usize::from(image)
        && reg_num(*wide) == Some(r)
        && r != 4
        && !nonvolatile(r)
        && jmp.instruction.operands.as_slice() == [*wide])
    .then_some((r, add))
}

fn build(index: &RangeCompiler<'_, '_>, layout: &StructuralIr<'_>) -> Option<Plan> {
    let g = layout.graph();
    let a = index.image_analyzer();
    let start = g.range.begin_rva;
    let u = a.map().lookup(start)?.unwind.as_ref()?;
    let tables = layout.relocation_tables().ok()?;
    if tables.len() != 1
        || g.exception.is_some()
        || u.handler_rva.is_some()
        || u.version != 1
        || !u.codes.is_empty()
        || u.prologue_size != 0
        || u.chain.is_some()
        || g.instructions().any(|l| l.instruction.flow == Flow::Call)
        || index.placement_delta().ok()? & 0xffff != 0
    {
        return None;
    }
    let (&site, &p) = tables.first_key_value()?;
    if p.remap.is_some() || p.slots > 256 {
        return None;
    }
    let b = g.blocks.iter().find(|b| b.begin_rva == site)?;
    let (r, add) = target_register(b, p.image_load?)?;
    let slots = a.inline_slots(g, p)?;
    let limit = p.table.checked_add(4 * u32::try_from(slots.len()).ok()?)?;
    let add = a
        .code_bytes(add.rva, add.rva.checked_add(add.instruction.len.into())?)
        .ok()?;
    a.preserved_dispatch_bytes(g, tables).ok()?;
    let mut space = BTreeMap::new();
    for gap in &g.unvisited {
        let (lo, hi) = (gap.begin_rva, gap.end_rva);
        if !(7..=15).contains(&hi.checked_sub(lo)?)
            || lo < limit && hi > p.table
            || (lo..hi).any(|at| index.callers.address_taken(at))
            || a.discovery().ok()?.gap_edge_in(lo, hi)
        {
            continue;
        }
        let bytes = a.code_bytes(lo, hi).ok()?;
        if volcanica_x64::decode_slot(bytes, lo).is_ok_and(|i| {
            i.mnemonic == "nop" && i.modifier.is_none() && usize::from(i.len) == bytes.len()
        }) {
            space.insert(lo, bytes.len());
            if space.len() > 64 {
                return None;
            }
        }
    }
    let mut plan = Plan::default();
    let mut redirects = BTreeMap::new();
    for (n, target) in slots.into_iter().enumerate() {
        let arm = &g.blocks[g
            .blocks
            .binary_search_by_key(&target, |b| b.begin_rva)
            .ok()?];
        // In one nonwrapping canonical image both sums have the same
        // sign, neither is zero and neither addition carries or overflows.
        // The 64-KiB delta leaves PF and AF unchanged. Thus an arm killing
        // the register before use already has the original arithmetic flags.
        if dispatch_remainder(&arm.instructions, 1u64 << r) == Some(0) {
            continue;
        }
        let at = match redirects.entry(target) {
            std::collections::btree_map::Entry::Occupied(e) => *e.get(),
            std::collections::btree_map::Entry::Vacant(e) => {
                *e.insert(place(&mut space, &mut plan, r, add, target)?)
            }
        };
        plan.words.insert(p.table.checked_add(n as u32 * 4)?, at);
    }
    Some(plan)
}

impl Plan {
    pub(super) fn target(&self, word: u32, old: u32) -> u32 {
        self.words.get(&word).copied().unwrap_or(old)
    }

    // Decode from the actual relocated table word. Even if branch layout
    // or instruction selection changes, each repair must be exactly
    // MOV dst32, old_rva; [JMP]; original ADD; JMP relocated_arm.
    pub(super) fn verify(
        &self,
        out: &Fragment,
        delta: u32,
        b: &cfg::Block,
        load: u32,
        word: u32,
        target: u32,
    ) -> Result<()> {
        if !self.words.contains_key(&word) {
            return Ok(());
        }
        let (reg, add) = target_register(b, load).context("missing dispatch definition")?;
        let pos = (word + delta - out.begin_rva) as usize;
        let mut pc = u32::from_le_bytes(
            out.bytes
                .get(pos..pos + 4)
                .context("missing repair word")?
                .try_into()?,
        );
        ensure!(
            out.references
                .iter()
                .filter(|r| r.kind == "image_case" && r.source_rva == word)
                .map(|r| (r.relocated_rva, r.target_rva))
                .eq([(word + delta, pc)]),
            "incorrect repair reference"
        );
        let mut moved = false;
        let mut added = false;
        for _ in 0..4 {
            let pos = pc
                .checked_sub(out.begin_rva)
                .context("dispatch branch underflow")? as usize;
            let i = volcanica_x64::decode_typed(
                out.bytes.get(pos..).context("dispatch branch overflow")?,
                pc,
            )?;
            ensure!(i.modifier.is_none(), "modified dispatch repair");
            if i.flow == Flow::Jump && i.mnemonic == "jmp" && moved {
                pc = u32::try_from(i.direct_target().context("indirect dispatch repair")?)?;
                if added {
                    ensure!(
                        pc == target.checked_add(delta).context("case overflow")?,
                        "wrong dispatch destination"
                    );
                    return Ok(());
                }
                continue;
            }
            if !moved {
                ensure!(
                    i.flow == Flow::Next
                        && i.mnemonic == "mov"
                        && matches!(i.operands.as_slice(),
                    [dst @ Operand::Register{bits:32,..},Operand::Immediate{raw,encoded_bits:32,..}]
                    if reg_num(*dst)==Some(reg) && *raw==u64::from(target)),
                    "wrong dispatch value"
                );
                moved = true;
            } else {
                ensure!(
                    !added && i == add.instruction,
                    "changed dispatch arithmetic"
                );
                added = true;
            }
            pc = pc
                .checked_add(i.len.into())
                .context("dispatch PC overflow")?;
        }
        bail!("incomplete dispatch repair")
    }

    pub(super) fn write(&self, start: u32, bytes: &mut [u8]) -> Result<()> {
        for (&at, patch) in &self.patches {
            let pos = (at - start) as usize;
            let dst = bytes
                .get_mut(pos..pos + patch.len())
                .context("invalid dispatch repair")?;
            dst.copy_from_slice(patch);
        }
        Ok(())
    }
}

pub(super) fn plan(
    index: &RangeCompiler<'_, '_>,
    layout: &StructuralIr<'_>,
    b: &cfg::Block,
    load: u32,
    targets: &BTreeSet<u32>,
) -> Result<Plan> {
    match check_dispatch_scratch(layout.graph(), b, load, targets) {
        Ok(()) => Ok(Plan::default()),
        Err(e) => build(index, layout).ok_or(e),
    }
}

pub(in crate::framed) fn emit(
    index: &RangeCompiler<'_, '_>,
    layout: &StructuralIr<'_>,
    out: &mut Fragment,
) -> Result<()> {
    let tables = layout.relocation_tables()?;
    if tables.len() != 1 {
        return Ok(());
    }
    let g = layout.graph();
    let (&site, &p) = tables.first_key_value().context("missing table")?;
    let Some(b) = g.blocks.iter().find(|b| b.begin_rva == site) else {
        return Ok(());
    };
    let Some(slots) = index.image_analyzer().inline_slots(g, p) else {
        return Ok(());
    };
    let Some(load) = p.image_load else {
        return Ok(());
    };
    let plan = plan(index, layout, b, load, &slots.into_iter().collect())?;
    let start = g.range.begin_rva;
    let delta = index.placement_delta()?;
    plan.write(start, &mut out.bytes)?;
    for (&word, &at) in &plan.words {
        let target = at.checked_add(delta).context("case overflow")?;
        let pos = (word - start) as usize;
        let reference = out
            .references
            .iter_mut()
            .find(|x| x.source_rva == word && x.kind == "image_case")
            .context("missing case reference")?;
        reference.target_rva = target;
        out.bytes
            .get_mut(pos..pos + 4)
            .context("bad case offset")?
            .copy_from_slice(&target.to_le_bytes());
    }
    Ok(())
}
