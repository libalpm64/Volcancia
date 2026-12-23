//! Deterministic AMD64 COFF for standalone source programs. Relocations
//! refer to local section symbols. The only public symbol is the entry.
use crate::program::Body;
use anyhow::{Context, Result, ensure};

const REL32: u16 = 4;
const ADDR32NB: u16 = 3;
const CODE: u32 = 0x60500020; // read/execute, aligned 16
const DATA: u32 = 0x40300040; // initialized read-only, aligned 4

struct Section {
    name: &'static str,
    flags: u32,
    bytes: Vec<u8>,
    // Offset, target section index, relocation type.
    fixups: Vec<(u32, usize, u16)>,
}

impl Section {
    fn new(name: &'static str, flags: u32, bytes: Vec<u8>) -> Self {
        Self {
            name,
            flags,
            bytes,
            fixups: vec![],
        }
    }
    fn address(&mut self, target: usize, offset: u32) -> Result<()> {
        self.fixups
            .push((self.bytes.len().try_into()?, target, ADDR32NB));
        self.bytes.extend(offset.to_le_bytes());
        Ok(())
    }
}

pub(super) fn leaf(code: Vec<u8>, table: Vec<u8>, refs: Vec<u32>, symbol: &str) -> Result<Vec<u8>> {
    let mut text = Section::new(".text", CODE, code);
    text.fixups = refs.into_iter().map(|at| (at, 1, REL32)).collect();
    let mut sections = vec![text];
    if !table.is_empty() {
        sections.push(Section::new(".rdata", 0x40400040, table))
    }
    write(sections, symbol, 0)
}

pub(super) fn checked(body: &Body, symbol: &str) -> Result<Vec<u8>> {
    let text = Section::new(".text", CODE, body.bytes.clone());
    let mut unwind = Section::new(".xdata", DATA, vec![]);
    let mut ranges = Section::new(".pdata", DATA, vec![]);
    for f in &body.functions {
        ranges.address(0, f.start)?;
        ranges.address(0, f.end)?;
        ranges.address(1, unwind.bytes.len().try_into()?)?;
        let size = f.frame_bytes;
        if size == 0 {
            unwind.bytes.extend([1, 0, 0, 0]);
            continue;
        }
        let first = body
            .instructions
            .iter()
            .find(|inst| inst.offset == f.start)
            .context("missing prologue")?;
        let op = &first.decoded;
        use crate::x64::Operand::*;
        ensure!(
            op.mnemonic == "sub"
                && matches!(op.operands.as_slice(),
            [Register{name:"rsp",bits:64},Immediate{raw,..}] if *raw==u64::from(size))
                && size.is_multiple_of(8),
            "unmodeled frame allocation"
        );
        let len = op.len;
        if size <= 128 {
            // UWOP_ALLOC_SMALL plus one padding slot.
            unwind
                .bytes
                .extend([1, len, 1, 0, len, (((size / 8) - 1) as u8) << 4 | 2, 0, 0]);
        } else {
            // UWOP_ALLOC_LARGE, scaled 16-bit allocation.
            unwind.bytes.extend([1, len, 2, 0, len, 1]);
            unwind.bytes.extend(u16::try_from(size / 8)?.to_le_bytes());
        }
    }
    write(
        vec![text, unwind, ranges],
        symbol,
        body.functions.last().context("missing entry")?.start,
    )
}

fn word(buf: &mut [u8], at: usize, n: u32) {
    buf[at..at + 4].copy_from_slice(&n.to_le_bytes())
}

fn write(sections: Vec<Section>, symbol: &str, entry: u32) -> Result<Vec<u8>> {
    let mut out = vec![0; 20 + 40 * sections.len()];
    out[..2].copy_from_slice(&0x8664u16.to_le_bytes());
    out[2..4].copy_from_slice(&(sections.len() as u16).to_le_bytes());
    let mut symbols = vec![];
    for (i, s) in sections.iter().enumerate() {
        let at = 20 + 40 * i;
        out[at..at + s.name.len()].copy_from_slice(s.name.as_bytes());
        let size = u32::try_from(s.bytes.len())?;
        let start = u32::try_from(out.len())?;
        word(&mut out, at + 16, size);
        word(&mut out, at + 20, start);
        word(&mut out, at + 36, s.flags);
        out.extend(&s.bytes);
        let count = u16::try_from(s.fixups.len())?;
        if count != 0 {
            let relocs = u32::try_from(out.len())?;
            word(&mut out, at + 24, relocs);
            out[at + 32..at + 34].copy_from_slice(&count.to_le_bytes());
            for &(off, target, kind) in &s.fixups {
                ensure!(
                    off + 4 <= size && target < sections.len(),
                    "invalid relocation"
                );
                out.extend(off.to_le_bytes());
                out.extend((2 * target as u32).to_le_bytes());
                out.extend(kind.to_le_bytes());
            }
        }
        // Static section symbol followed by the auxiliary section definition.
        let mut rec = [0u8; 36];
        rec[..s.name.len()].copy_from_slice(s.name.as_bytes());
        rec[12..14].copy_from_slice(&(i as u16 + 1).to_le_bytes());
        rec[16] = 3;
        rec[17] = 1;
        word(&mut rec, 18, size);
        rec[22..24].copy_from_slice(&count.to_le_bytes());
        symbols.extend(rec);
    }
    let symtab = u32::try_from(out.len())?;
    word(&mut out, 8, symtab);
    word(&mut out, 12, (2 * sections.len() + 1) as u32);
    out.extend(symbols);
    let mut external = [0u8; 18];
    let mut strings = vec![0u8; 4];
    if symbol.len() <= 8 {
        external[..symbol.len()].copy_from_slice(symbol.as_bytes());
    } else {
        word(&mut external, 4, 4);
        strings.extend(symbol.as_bytes());
        strings.push(0);
    }
    word(&mut external, 8, entry);
    external[12] = 1;
    external[14] = 0x20;
    external[16] = 2;
    out.extend(external);
    let len = u32::try_from(strings.len())?;
    word(&mut strings, 0, len);
    out.extend(strings);
    Ok(out)
}
