use super::*;
use Operand::*;
use anyhow::bail;
use volcanica_x64::{decode_typed, encode::selected as encode};

// Only these unsigned forms occur in the eligible corpus. Zero high half
// proves the quotient fits for every nonzero divisor. For ECX, also demand
// a preceding 32-bit definition so JRCXZ tests the right quantity.
pub(super) fn guard_divisions(blocks: &mut BTreeMap<u32, Vec<Selected>>) -> Result<()> {
    let mut guards = Vec::new();
    for (&at, block) in blocks.iter_mut() {
        let mut output: Vec<Selected> = Vec::new();
        for s in std::mem::take(block) {
            if matches!(s.inst.mnemonic, "div" | "idiv") {
                let site = s.sources[0];
                let [
                    Register {
                        name: "rcx" | "ecx",
                        bits,
                    },
                ] = s.inst.operands.as_slice()
                else {
                    bail!("unproven divisor")
                };
                ensure!(
                    s.inst.mnemonic == "div"
                        && output.last().is_some_and(|z| z.inst.mnemonic == "mov"
                            && matches!(
                                z.inst.operands.as_slice(),
                                [Register { name: "edx", .. }, Immediate { raw: 0, .. }]
                            )),
                    "unproven quotient range"
                );
                if *bits == 32 {
                    ensure!(
                        output.iter().rev().nth(1).is_some_and(|s| matches!(
                            s.inst.mnemonic,
                            "lea" | "mov"
                        ) && matches!(
                            s.inst.operands.first(),
                            Some(Register { name: "ecx", .. })
                        )),
                        "unproven upper half of RCX"
                    );
                }
                let mut guard = Selected::new(
                    site,
                    instruction("jrcxz", Flow::Conditional, vec![relative(8)]),
                );
                guard.reference = Some(Reference::Guard { source_rva: site });
                output.push(guard);
                guards.push((at, site, *bits));
            }
            output.push(s);
        }
        *block = output;
    }
    for (at, site, width) in guards {
        let islands = blocks.iter().filter_map(|(&r, b)| {
            b.last()
                .filter(|s| matches!(s.inst.flow, Flow::Jump | Flow::Return | Flow::Trap))
                .map(|s| (r, s.sources[0].abs_diff(site)))
        });
        let r = islands
            .min_by_key(|&(r, d)| (d, r == at))
            .context("no non-fallthrough guard island")?
            .0;
        let mut marker = Selected::new(site, instruction("int3", Flow::Trap, vec![]));
        marker.boundary = Some(Boundary::DivideError {
            width,
            resume_offset: 0,
        });
        blocks.get_mut(&r).unwrap().push(marker);
    }
    Ok(())
}

fn position(i: &mut Decoded, target: i64, next: u32) -> Result<u8> {
    let delta = i32::try_from(target - i64::from(next)).context("reference beyond rel32")?;
    for op in &mut i.operands {
        match op {
            Relative {
                encoded_bits,
                displacement,
                target_rva,
            } => {
                *displacement = delta;
                *target_rva = target;
                return Ok(*encoded_bits);
            }
            Memory {
                base: Some("rip" | "eip"),
                displacement,
                ..
            } => {
                *displacement = delta;
                return Ok(32);
            }
            _ => (),
        }
    }
    bail!("fixup without a relative operand")
}

fn offsets(list: &[Selected]) -> Result<Vec<u32>> {
    let mut result = vec![0u32];
    for s in list {
        let raw = encode(&s.inst).with_context(|| format!("encoding {}", s.inst))?;
        result.push(
            result
                .last()
                .unwrap()
                .checked_add(raw.bytes.len() as u32)
                .context("fragment too large")?,
        );
    }
    Ok(result)
}

fn verify_stream(entry: u32, bytes: &[u8], expected: &[Instruction]) -> Result<()> {
    let mut cursor = 0usize;
    for want in expected {
        ensure!(
            cursor == want.offset as usize,
            "instruction boundary mismatch"
        );
        let pc = entry.checked_add(want.offset).context("PC overflow")?;
        let decoded = decode_typed(&bytes[cursor..], pc)
            .with_context(|| format!("decode at {pc:#x} for {}", want.decoded))?;
        ensure!(
            decoded == want.decoded,
            "encode/decode mismatch at {pc:#x}: {:?} vs {decoded:?}",
            want.decoded
        );
        let end = cursor + usize::from(decoded.len);
        ensure!(
            encode(&decoded)?.bytes == bytes[cursor..end],
            "unstable encoding at {pc:#x}"
        );
        cursor = end;
    }
    ensure!(cursor == bytes.len(), "unconsumed bytes");
    Ok(())
}

pub(super) fn emit(
    f: &Function,
    selected: BTreeMap<u32, Vec<Selected>>,
    original: usize,
    allocation: Allocation,
    rsp_deltas: BTreeMap<u32, i64>,
) -> Result<Fragment> {
    let entry = f.range.begin_rva;
    let mut starts = BTreeMap::new();
    let mut list = Vec::new();
    let mut markers = BTreeMap::new();
    for (at, block) in selected {
        starts.insert(at, list.len());
        for s in block {
            if matches!(s.boundary, Some(Boundary::DivideError { .. })) {
                markers.insert(s.sources[0], list.len());
            }
            list.push(s);
        }
    }
    // Start short, grow only out-of-reach branches. Growth is monotone.
    let pos = loop {
        let offsets = offsets(&list)?;
        let mut changed = false;
        for (n, s) in list.iter_mut().enumerate() {
            if let Some(Reference::Local { block_rva }) = s.reference
                && matches!(
                    s.inst.operands[0],
                    Relative {
                        encoded_bits: 8,
                        ..
                    }
                )
                && i8::try_from(i64::from(offsets[starts[&block_rva]]) - i64::from(offsets[n + 1]))
                    .is_err()
            {
                s.inst.operands[0] = relative(32);
                changed = true;
            }
        }
        if !changed {
            break offsets;
        }
    };
    let blocks = starts
        .iter()
        .map(|(&r, &n)| (r, pos[n]))
        .collect::<BTreeMap<_, _>>();
    let resume: BTreeMap<_, _> = list
        .iter()
        .enumerate()
        .filter(|(_, s)| s.inst.mnemonic == "div")
        .map(|(n, s)| (s.sources[0], pos[n + 1]))
        .collect();
    let mut bytes = Vec::new();
    let mut instructions = Vec::new();
    let mut fixups = Vec::new();
    let mut boundaries = BTreeMap::new();
    for (n, mut s) in list.into_iter().enumerate() {
        let offset = pos[n];
        let end = pos[n + 1];
        let next = entry.checked_add(end).context("native position overflow")?;
        s.inst.len = u8::try_from(end - offset)?;
        let target = match &s.reference {
            Some(Reference::Local { block_rva }) => {
                Some(i64::from(entry) + i64::from(blocks[block_rva]))
            }
            Some(Reference::Guard { source_rva }) => {
                Some(i64::from(entry) + i64::from(pos[markers[source_rva]]))
            }
            Some(Reference::Import { slot_rva, .. }) => Some((*slot_rva).into()),
            Some(Reference::Image { rva }) => Some(*rva),
            Some(Reference::Symbol { .. }) => Some(next.into()),
            None => None,
        };
        let bits = target.map(|t| position(&mut s.inst, t, next)).transpose()?;
        let raw = encode(&s.inst).with_context(|| format!("encoding {}", s.inst))?;
        ensure!(
            raw.bytes.len() == s.inst.len as usize,
            "layout changed after fixup"
        );
        match (bits, s.reference, raw.field) {
            (Some(bits), Some(target), Some(field)) => fixups.push(Fixup {
                offset: offset + field as u32,
                bits,
                relative_to_end: end,
                target,
            }),
            (None, None, None) => (),
            _ => bail!("untracked relative operand"),
        }
        if let Some(mut boundary) = s.boundary {
            if let Boundary::DivideError { resume_offset, .. } = &mut boundary {
                *resume_offset = resume[&s.sources[0]];
            }
            boundaries.insert(offset, boundary);
        }
        bytes.extend(raw.bytes);
        instructions.push(Instruction {
            offset,
            sources: s.sources,
            decoded: s.inst,
        });
    }
    for (&at, b) in &f.blocks {
        if let Exit::UnknownTarget { site } = &b.exit
            && site.frontier.kind == volcanica_ir::FrontierKind::Gap
            && site.frontier.transfer == volcanica_ir::Transfer::DirectJump
            // A checked jump back to the original next byte implements
            // the continuation itself and needs no harness marker.
            && !instructions.last().is_some_and(|i| i.sources.first()==Some(&b.exit_rva)
                && i.decoded.flow==Flow::Jump
                && i.decoded.direct_target()==Some(i64::from(f.range.end_rva))
                && fixups.iter().any(|x| x.relative_to_end==bytes.len() as u32
                    && matches!(x.target,Reference::Image{rva} if rva==i64::from(f.range.end_rva))))
            && !boundaries
                .values()
                .any(|v| matches!(v,Boundary::Frontier{site:s} if s.frontier.site_rva==b.exit_rva))
        {
            ensure!(
                f.blocks.last_key_value().map(|(&r, _)| r) == Some(at)
                    && b.exit_rva + u32::from(site.instruction_len) == f.range.end_rva,
                "fallthrough marker must end the fragment"
            );
            boundaries.insert(
                bytes.len() as u32,
                Boundary::EndOfFragment { site: site.clone() },
            );
        }
    }
    verify_stream(entry, &bytes, &instructions)?;
    Ok(Fragment {
        entry_rva: entry,
        original_instructions: original,
        allocation,
        blocks,
        instructions,
        bytes,
        fixups,
        boundaries,
        rsp_deltas,
    })
}

#[cfg(test)]
#[path = "../../../tests/unit/codegen/layout.rs"]
mod tests;
