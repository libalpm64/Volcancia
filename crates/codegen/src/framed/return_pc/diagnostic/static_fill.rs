//! Prove the memory footprint for this one aligned 152-byte clear. Walk
//! instruction fragments along actual control transfers. Length branches
//! have concrete outcomes, but every CPU/threshold branch needs both arms.
//! No general memset summary or initialization credit is produced.
use super::Analyzer;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
struct Path<'a, 'i> {
    a: &'a Analyzer<'i>,
    fields: &'a BTreeMap<u32, u32>,
    pc: u32,
}

impl<'a, 'i> Path<'a, 'i> {
    fn stable(self, end: u32) -> Option<()> {
        let span = self.pc.saturating_sub(7)..end;
        if self
            .fields
            .range(span.clone())
            .any(|(&r, &size)| r.saturating_add(size) > self.pc)
            || self.a.imports().range(span).next().is_some()
        {
            return None;
        }
        Some(())
    }

    fn take(&mut self, n: u32) -> Option<&'i [u8]> {
        let end = self.pc.checked_add(n)?;
        self.stable(end)?;
        let bytes = self.a.code_bytes(self.pc, end).ok()?;
        self.pc = end;
        Some(bytes)
    }

    fn op(&mut self, bytes: &[u8]) -> Option<()> {
        (self.take(bytes.len().try_into().ok()?)? == bytes).then_some(())
    }

    fn disp(&mut self) -> Option<i32> {
        Some(i32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn branch(&mut self, opcode: u8) -> Option<Self> {
        let first = self.take(1)?[0];
        let delta = if first == opcode {
            i32::from(self.take(1)?[0] as i8)
        } else if first == 0x0f && opcode < 0x80 {
            self.op(&[opcode + 0x10])?;
            self.disp()?
        } else {
            return None;
        };
        Some(Self {
            pc: self.pc.checked_add_signed(delta)?,
            ..*self
        })
    }

    // No assumption on the value of the dispatch flag or threshold.
    fn config(&mut self, opcode: &[u8], imm: &[u8], width: u32) -> Option<()> {
        self.op(opcode)?;
        let delta = self.disp()?;
        // A register comparison has no immediate. Avoid a zero-length
        // PE read, which is deliberately rejected by code_bytes.
        if !imm.is_empty() {
            self.op(imm)?;
        }
        let rva = self.pc.checked_add_signed(delta)?;
        let section = self.a.map().headers.section(rva)?;
        (!section.executable && section.contains(rva.checked_add(width - 1)?)).then_some(())
    }

    fn rep_choice(&mut self, source: u8) -> Option<()> {
        self.config(&[0xf6, 0x05], &[2], 1)?;
        let mut rep = self.branch(0x75)?;
        // Win64 DF=0. Save/restore RDI below the helper's own return
        // slot. Copy RCX to RDI and R8 to RCX before REP STOSB.
        rep.op(&[0x57, 0x8b, 0xc2, 0x48, 0x8b, 0xf9, 0x49, 0x8b, 0xc8])?;
        rep.op(&[0xf3, 0xaa, 0x49, 0x8b, source, 0x5f, 0xc3])
    }

    fn sse(mut self) -> Option<()> {
        // Save destination in R11. Broadcast DL via R9 into XMM0.
        self.op(&[0x4c, 0x8b, 0xd9, 0x0f, 0xb6, 0xd2, 0x49, 0xb9])?;
        self.op(&[1; 8])?;
        self.op(&[0x4c, 0x0f, 0xaf, 0xca, 0x49, 0x83, 0xf8, 16])?;
        self.branch(0x76)?; // 152 > 16
        self.op(&[0x66, 0x49, 0x0f, 0x6e, 0xc1, 0x66, 0x0f, 0x60, 0xc0])?;
        self.op(&[0x49, 0x81, 0xf8, 128, 0, 0, 0])?;
        // 152 > 128. The cached-only implementation branches to its
        // small tail on JBE and tests bit 1 of the CPU flags inline.
        let mut alternate = self;
        let cached_only = if let Some(large) = alternate.branch(0x77) {
            self = large;
            self.rep_choice(0xc3)?;
            false
        } else {
            self.branch(0x76)?;
            self.config(&[0x0f, 0xba, 0x25], &[1], 4)?;
            let vectors = self.branch(0x73)?;
            // BT can select either path. The string path saves RDI in
            // RDX, copies exactly R8 bytes with DF clear, then restores it.
            self.op(&[
                0x8b, 0xc2, 0x48, 0x8b, 0xd7, 0x48, 0x8b, 0xf9, 0x49, 0x8b, 0xc8,
            ])?;
            self.op(&[0xf3, 0xaa, 0x48, 0x8b, 0xfa, 0x49, 0x8b, 0xc3, 0xc3])?;
            self = vectors;
            true
        };
        // First 16 bytes. Align RCX up to the next vector, leaving
        // R8 = 136 and R9 = 136 >> 7 = 1.
        self.op(&[0x0f, 0x11, 0x01, 0x4c, 0x03, 0xc1])?;
        self.op(&[0x48, 0x83, 0xc1, 16, 0x48, 0x83, 0xe1, 0xf0])?;
        self.op(&[0x4c, 0x2b, 0xc1, 0x4d, 0x8b, 0xc8, 0x49, 0xc1, 0xe9, 7])?;
        self.branch(0x74)?;
        if cached_only {
            self.op(&[0x66, 0x0f, 0x1f, 0x44, 0, 0])?;
            return self.chunk(false);
        }
        self.config(&[0x4c, 0x3b, 0x0d], &[], 8)?;
        let streaming = self.branch(0x77)?;
        self.chunk(false)?;
        streaming.chunk(true)
    }

    fn chunk(mut self, streaming: bool) -> Option<()> {
        // One 128-byte iteration. The stores do not alter DEC's flags.
        let store = if streaming { 0x2b } else { 0x29 };
        self.op(&[0x0f, store, 1, 0x0f, store, 0x41, 16])?;
        self.op(&[0x48, 0x81, 0xc1, 128, 0, 0, 0])?;
        for displacement in [0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0] {
            if displacement == 0xc0 {
                self.op(&[0x49, 0xff, 0xc9])?;
            }
            if !streaming && displacement == 0xf0 {
                self.op(&[0x66])?;
            }
            self.op(&[0x0f, store, 0x41, displacement])?;
        }
        self.branch(0x75)?;
        if streaming {
            self.op(&[0x0f, 0xae, 0xf8])?;
        }
        self.op(&[0x49, 0x83, 0xe0, 127])?;
        if streaming {
            self = self.branch(0xeb)?;
        }
        // R8=8. Skip full vectors and store [RCX+8-16, RCX+8).
        self.op(&[0x4d, 0x8b, 0xc8, 0x49, 0xc1, 0xe9, 4])?;
        self = self.branch(0x74)?;
        self.op(&[0x49, 0x83, 0xe0, 15])?;
        self.branch(0x74)?;
        // Either register can be the base when the scale is one.
        match self.take(6)? {
            [0x42, 0x0f, 0x11, 0x44, 1, 0xf0] | [0x41, 0x0f, 0x11, 0x44, 8, 0xf0] => (),
            _ => return None,
        }
        self.op(&[0x49, 0x8b, 0xc3, 0xc3])
    }

    fn dispatch(mut self) -> Option<()> {
        // RAX and R9 save RCX, R10 must be the image base.
        self.op(&[0x48, 0x8b, 0xc1, 0x4c, 0x8b, 0xc9, 0x4c, 0x8d, 0x15])?;
        let delta = self.disp()?;
        (self.pc.checked_add_signed(delta)? == 0).then_some(())?;
        self.op(&[0x0f, 0xb6, 0xd2, 0x49, 0xbb])?;
        self.op(&[1; 8])?;
        self.op(&[0x4c, 0x0f, 0xaf, 0xda, 0x66, 0x49, 0x0f, 0x6e, 0xc3])?;
        self.op(&[0x49, 0x83, 0xf8, 15])?;
        self = self.branch(0x77)?;
        self.op(&[0x66, 0x0f, 0x6c, 0xc0, 0x49, 0x83, 0xf8, 32])?;
        self = self.branch(0x77)?;
        self.config(&[0x83, 0x3d], &[3], 4)?;
        let mut narrow = self.branch(0x72)?;
        // Both thresholds can skip the REP test. Both edges must rejoin
        // exactly where fallthrough starts the vector path.
        self.config(&[0x4c, 0x3b, 5], &[], 8)?;
        let low = self.branch(0x76)?;
        self.config(&[0x4c, 0x3b, 5], &[], 8)?;
        let high = self.branch(0x77)?;
        self.rep_choice(0xc1)?;
        (low.pc == self.pc && high.pc == self.pc).then_some(())?;
        self.op(&[0xc4, 0xe3, 0x7d, 0x18, 0xc0, 1])?;
        self.aligned(32)?;
        narrow.config(&[0x4c, 0x3b, 5], &[], 8)?;
        let skip = narrow.branch(0x76)?;
        narrow.rep_choice(0xc1)?;
        (skip.pc == narrow.pc).then_some(())?;
        narrow.aligned(16)
    }

    fn aligned(mut self, width: u8) -> Option<()> {
        // Advance RCX to the next vector boundary using negative R9.
        // The 32-byte variant has 120 or 136 bytes remaining. The
        // 16-byte variant has 136 and executes one 128-byte iteration.
        self.op(&[0x4c, 0x8b, 0xc9, 0x49, 0x83, 0xe1, width - 1])?;
        self.op(&[0x49, 0x83, 0xe9, width, 0x49, 0x2b, 0xc9])?;
        self.op(&[0x49, 0x2b, 0xd1, 0x4d, 0x03, 0xc1, 0x49, 0x81, 0xf8])?;
        self.op(&(8 * u32::from(width)).to_le_bytes())?;
        let skip = self.branch(0x76)?;
        if width == 32 {
            self = skip;
        } else {
            self.op(&[
                0x66, 0x66, 0x66, 0x66, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0,
            ])?;
            self.op(&[0x66, 0x0f, 0x7f, 1])?;
            for offset in (16..128).step_by(16) {
                self.op(&[0x66, 0x0f, 0x7f, 0x41, offset])?;
            }
            for op in [0xc1, 0xe8, 0xf8] {
                self.op(&[if op == 0xc1 { 0x48 } else { 0x49 }, 0x81, op, 128, 0, 0, 0])?;
            }
            self.branch(0x73)?;
        }
        // R9=round_up(R8,width), R11=R9/width. Table entries are
        // immutable image-relative RVAs, zero extended by MOV R11D.
        self.op(&[
            0x4d,
            0x8d,
            0x48,
            width - 1,
            0x49,
            0x83,
            0xe1,
            width.wrapping_neg(),
        ])?;
        self.op(&[0x4d, 0x8b, 0xd9, 0x49, 0xc1, 0xeb, width.ilog2() as u8])?;
        self.op(&[0x47, 0x8b, 0x9c, 0x9a])?;
        let table = u32::try_from(self.disp()?).ok()?;
        self.op(&[0x4d, 0x03, 0xda, 0x41, 0xff, 0xe3])?;
        if width == 16 {
            let mut end = self.slot(table, 1)?;
            end.op(&[0xf3, 0x42, 0x0f, 0x7f, 0x44, 1, 0xf0])?;
            end.op(&[0xf3, 0x0f, 0x7f, 0, 0xc3])
        } else {
            // Check both possible alignments. Descend from the rounded
            // end in RCX+R9, then write the exact tail and head.
            for count in [4, 5] {
                let mut end = self.slot(table, count)?;
                if count == 5 {
                    end.op(&[0xc4, 0xa1, 0x7e, 0x7f, 0x84, 9, 0x60, 0xff, 0xff, 0xff])?;
                }
                for d in [0x80, 0xa0, 0xc0] {
                    end.op(&[0xc4, 0xa1, 0x7e, 0x7f, 0x44, 9, d])?;
                }
                end.op(&[0xc4, 0xa1, 0x7e, 0x7f, 0x44, 1, 0xe0])?;
                end.op(&[0xc5, 0xfe, 0x7f, 0, 0xc5, 0xf8, 0x77, 0xc3])?;
            }
            Some(())
        }
    }

    fn slot(mut self, table: u32, index: u32) -> Option<Self> {
        self.pc = table.checked_add(index.checked_mul(4)?)?;
        self.stable(self.pc.checked_add(4)?)?;
        self.pc = u32::try_from(self.a.relative_word(self.pc)?).ok()?;
        Some(self)
    }
}

pub(super) fn proves(a: &Analyzer<'_>, target: u32, setup: u32, end: u32) -> Option<()> {
    let fields = a.loader_fields().ok()?;
    let path = Path {
        a,
        fields: &fields,
        pc: target,
    };
    Path { pc: setup, ..path }.stable(end)?;
    path.sse().or_else(|| path.dispatch())
}
