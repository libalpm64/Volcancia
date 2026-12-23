//! Re-lift the assembled leaf and check its result in guest memory.
//! Only local AMD64 REL32 references to the read-only section are legal.
use crate::{
    cfg,
    ir::{self, Location, Type},
    lang::program::{Program, reduce::Plan},
    x64,
};
use anyhow::{Context, Result, ensure};
use std::collections::BTreeMap;

const BASE: u64 = 0x140000000;
const DATA: u32 = 0x10000;
const TRIALS: u64 = 64;

fn dword(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}

fn content<'a>(obj: &'a [u8], header: &[u8]) -> Result<&'a [u8]> {
    let at = dword(header, 20) as usize;
    obj.get(at..at + dword(header, 16) as usize)
        .context("invalid section")
}

fn lift(bytes: &[u8]) -> Result<ir::Function> {
    let mut instructions = Vec::new();
    let mut pc = 0;
    loop {
        let instruction = x64::decode_typed(&bytes[pc as usize..], pc)?;
        let end = instruction.flow == x64::Flow::Return;
        ensure!(
            end || instruction.flow == x64::Flow::Next,
            "non-leaf control flow"
        );
        let next = pc + u32::from(instruction.len);
        instructions.push(cfg::Located {
            rva: pc,
            instruction,
        });
        pc = next;
        if end {
            break;
        }
        ensure!((pc as usize) < bytes.len(), "missing return");
    }
    let f = ir::lift(&cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: 0,
            end_rva: pc,
            unwind_rva: None,
        },
        origin: cfg::Origin::LeafCandidate,
        blocks: vec![cfg::Block {
            begin_rva: 0,
            end_rva: pc,
            instructions,
            edges: vec![],
        }],
        exception: None,
        issues: vec![],
        unvisited: vec![],
    })?;
    f.verify()?;
    Ok(f)
}

pub(super) fn verify(
    obj: &[u8],
    sections: &[[u8; 40]],
    text: &[u8],
    program: &Program,
    plan: &Plan,
    inputs: &[Vec<u64>],
) -> Result<u64> {
    let mut bytes = content(obj, text)?.to_vec();
    let mut snapshot = ir::Snapshot::default();
    let count = u16::from_le_bytes(text[32..34].try_into()?) as usize;
    if count > 0 {
        let (section, head) = sections
            .iter()
            .enumerate()
            .find(|(_, s)| &s[..8] == b".rdata\0\0")
            .context("missing constants")?;
        snapshot.insert(BASE + u64::from(DATA), content(obj, head)?)?;
        let at = dword(text, 24) as usize;
        for rec in obj
            .get(at..at + 10 * count)
            .context("missing relocation")?
            .as_chunks::<10>()
            .0
        {
            ensure!(rec[8..] == [4, 0], "unsupported relocation");
            let symbol = dword(obj, 8) as usize + 18 * dword(rec, 4) as usize;
            let sym = obj.get(symbol..symbol + 18).context("missing symbol")?;
            ensure!(
                u16::from_le_bytes(sym[12..14].try_into()?) as usize == section + 1,
                "unexpected relocation target"
            );
            let addr = dword(rec, 0);
            let off = addr as usize;
            let field = bytes.get_mut(off..off + 4).context("invalid relocation")?;
            let target = DATA
                .wrapping_add(dword(sym, 8))
                .wrapping_add(dword(field, 0));
            field.copy_from_slice(&target.wrapping_sub(addr + 4).to_le_bytes());
        }
    }
    let f = lift(&bytes)?;
    let mut seed = 0x123456789abcdefu64;
    let trials = TRIALS + inputs.len() as u64;
    for j in 0..trials {
        let mut regs = BTreeMap::from([(Location::ImageBase, BASE), (Location::Rsp, 0x20008)]);
        let mut args = vec![];
        for (i, s) in program
            .entry()
            .slots
            .iter()
            .take(program.entry().parameters)
            .enumerate()
        {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let mut x = match j {
                TRIALS.. => *inputs[(j - TRIALS) as usize]
                    .get(i)
                    .context("missing verification argument")?,
                0..32 => j * (2 * i as u64 + 1),
                32 => u64::MAX,
                33 => 1 << 31,
                34 => 1 << 63,
                _ => seed,
            };
            if s.ty.word_bits() == crate::lang::Type::U32 {
                x = (x as u32 as u64) | 0xdeadbeef00000000;
                args.push(x as u32 as u64)
            } else {
                args.push(x)
            }
            regs.insert(ir::DirectCall::ABI_INPUTS[i], x);
        }
        let expected = program.run(&args, 16384)?.result;
        let out = f.run_with_memory(&regs, &snapshot, 200_000)?;
        ensure!(
            plan.evaluate(&args)? == expected
                && out.return_rva.is_some()
                && out.stores == 0
                && out
                    .outputs
                    .get(&Location::Rax)
                    .and_then(|v| v.concrete(Type::I64))
                    == Some(expected),
            "specialized object disagreed on trial {j}"
        );
    }
    Ok(trials)
}
