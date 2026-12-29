//! Exact private writes in a pinned diagnostic observer. The original
//! instruction and its index remain visible to SSA, selection and replay.
use crate::framed::{Access, Frame, nonvolatile, reg_num, slots};
use volcanica_core::cfg;
use volcanica_x64::{Flow, Operand::*};

/// Recognize a zero-extending constant, an in-place multiply, then a
/// disjoint RIP-relative load whose value is stored via the index.
/// All four instructions must share a basic block. No fact flows across
/// a call, branch target or intervening register write.
pub(in crate::framed) fn constant_store(
    frame: &Frame,
    block: &cfg::Block,
    n: usize,
) -> Option<Access> {
    let sequence = block.instructions.get(n.checked_sub(3)?..=n)?;
    let [seed, product, load, store] = sequence else {
        return None;
    };
    if sequence
        .iter()
        .any(|l| l.instruction.flow != Flow::Next || l.instruction.modifier.is_some())
        || sequence
            .windows(2)
            .any(|w| w[0].rva.checked_add(u32::from(w[0].instruction.len)) != Some(w[1].rva))
        || [seed, product, load, store].map(|l| l.instruction.mnemonic)
            != ["mov", "imul", "mov", "mov"]
    {
        return None;
    }
    let [
        init @ Register { bits: 32, .. },
        Immediate {
            raw: value,
            encoded_bits: 32,
            sign_extended: false,
        },
    ] = seed.instruction.operands.as_slice()
    else {
        return None;
    };
    let [
        dst @ Register {
            name: index,
            bits: 64,
        },
        src,
        Immediate {
            raw,
            encoded_bits,
            sign_extended: true,
        },
    ] = product.instruction.operands.as_slice()
    else {
        return None;
    };
    let [data @ Register { bits: 64, .. }, base_mem!("rip", _, 64)] =
        load.instruction.operands.as_slice()
    else {
        return None;
    };
    let [
        Memory {
            address_bits: 64,
            segment: None,
            base: Some("rsp"),
            index: Some(reg),
            scale,
            displacement,
            bits: 64,
        },
        input,
    ] = store.instruction.operands.as_slice()
    else {
        return None;
    };
    let id = reg_num(*dst)?;
    let other = reg_num(*data)?;
    if id == 4
        || other == 4
        || nonvolatile(id)
        || nonvolatile(other)
        || id == other
        || reg_num(*init)? != id
        || dst != src
        || data != input
        || index != reg
        || !matches!(scale, 1 | 2 | 4 | 8)
    {
        return None;
    }
    // Reject negative sign-extended immediates and wraparound instead of
    // treating the low bits of a product as an address proof.
    let factor = match encoded_bits {
        8 => i32::from(i8::try_from(*raw).ok()?),
        32 => i32::try_from(*raw).ok()?,
        _ => return None,
    };
    let delta = u64::from(u32::try_from(*value).ok()?)
        .checked_mul(factor as u64)?
        .checked_mul(u64::from(*scale))?;
    let offset = displacement.checked_add(i32::try_from(delta).ok()?)?;
    // Exclude outgoing shadow space, saved registers and all caller bytes.
    let lo = offset.checked_sub(frame.size())?;
    if offset < 32 || !frame.owns_local(lo, lo.checked_add(8)?) {
        return None;
    }
    let mut view = cfg::Located {
        rva: store.rva,
        instruction: store.instruction.clone(),
    };
    let Memory {
        index,
        scale,
        displacement,
        ..
    } = &mut view.instruction.operands[0]
    else {
        return None;
    };
    *index = None;
    *scale = 1;
    *displacement = offset;
    let event = slots::relocated_access(frame, &view, 4).ok()??;
    (event.write && !event.read && event.entry_offset == lo && event.bytes == 8).then_some(event)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example() -> cfg::Block {
        let mut pc = 0x1000;
        let instructions = [
            &[0xb8, 8, 0, 0, 0][..],         // mov eax,8
            &[0x48, 0x6b, 0xc0, 1],          // imul rax,rax,1
            &[0x48, 0x8b, 0x0d, 0, 0, 0, 0], // mov rcx,[rip]
            &[0x48, 0x89, 0x4c, 0x04, 0x20], // mov [rsp+rax+32],rcx
        ]
        .into_iter()
        .map(|bytes| {
            let rva = pc;
            let instruction = volcanica_x64::decode_typed(bytes, pc).unwrap();
            pc += u32::from(instruction.len);
            cfg::Located { rva, instruction }
        })
        .collect();
        cfg::Block {
            begin_rva: 0x1000,
            end_rva: pc,
            instructions,
            edges: vec![],
        }
    }

    #[test]
    fn constant_indices_prove_only_exact_local_bytes() {
        let frame = Frame {
            allocation: 56,
            saved: vec![],
            frame_pointer: None,
            frame_offset: 0,
            prologue: vec![],
        };
        for (factor, expected) in [
            (0, Some(-24)),
            (1, Some(-16)),
            (2, Some(-8)),
            (3, None),
            (4, None),
            (255, None),
        ] {
            let mut block = example();
            let Immediate { raw, .. } = &mut block.instructions[1].instruction.operands[2] else {
                unreachable!()
            };
            *raw = factor;
            let event = constant_store(&frame, &block, 3);
            assert_eq!(event.map(|e| e.entry_offset), expected);
        }
        let mut block = example();
        block.instructions[2].instruction.operands[0] = Register {
            name: "rax",
            bits: 64,
        };
        block.instructions[3].instruction.operands[1] = Register {
            name: "rax",
            bits: 64,
        };
        assert!(constant_store(&frame, &block, 3).is_none());
        let mut block = example();
        block.instructions.remove(0);
        assert!(constant_store(&frame, &block, 2).is_none());
    }
}
