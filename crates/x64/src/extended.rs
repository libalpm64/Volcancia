//! Legacy 0F opcode maps.
use super::{CMOV, Flow, JCC, Operand, Reader, SET};
use anyhow::{Result, bail, ensure};

impl Reader<'_> {
    pub(super) fn escaped(&mut self) -> Result<(&'static str, Vec<Operand>, Flow)> {
        let prefix = self.prefix;
        let op = self.byte()?;
        let width = self.integer_width();
        let next = Flow::Next;
        ensure!(
            !self.count16 || matches!(op, 0xb8 | 0xbc | 0xbd),
            "invalid combined 66/F3 prefix"
        );
        let key = if matches!(op, 0x38 | 0x3a) {
            u16::from(op) << 8
                | u16::from(
                    *self
                        .data
                        .get(self.at)
                        .ok_or_else(|| anyhow::anyhow!("truncated SIMD opcode"))?,
                )
        } else {
            u16::from(op)
        };
        if let Some(form) = super::sse::decode(prefix, key) {
            if key > 255 {
                self.byte()?;
            }
            let m = self.byte()?;
            ensure!(
                m < 0xc0 || !form.memory_only,
                "expected memory source for {}",
                form.name
            );
            let src = self.rm(m, if m >= 0xc0 { 128 } else { form.mem_bits })?;
            let mut args = vec![self.reg_field(m, 128), src];
            if form.immediate {
                args.push(self.immediate(8, false)?);
            }
            return Ok((form.name, args, next));
        }
        let streaming = match (prefix, op) {
            (0, 0xc3) => Some(("movnti", width)),
            (0, 0x2b) => Some(("movntps", 128)),
            (0x66, 0x2b) => Some(("movntpd", 128)),
            (0x66, 0xe7) => Some(("movntdq", 128)),
            _ => None,
        };
        if self.slot_effects
            && let Some((name, bits)) = streaming
        {
            let operands = self.two_operands(bits, bits, false)?;
            ensure!(
                matches!(operands[0], Operand::Memory { .. }),
                "expected streaming destination"
            );
            return Ok((name, operands, next));
        }
        if op == 0x38 && matches!(prefix, 0x66 | 0xf3) && self.data.get(self.at) == Some(&0xf6) {
            self.byte()?;
            let width = if self.rex & 8 != 0 { 64 } else { 32 };
            let name = if prefix == 0x66 { "adcx" } else { "adox" };
            return Ok((name, self.two_operands(width, width, true)?, next));
        }
        if op == 0x70 && prefix != 0 {
            let name = match prefix {
                0x66 => "pshufd",
                0xf3 => "pshufhw",
                _ => "pshuflw",
            };
            let mut args = self.two_operands(128, 128, true)?;
            args.push(self.immediate(8, false)?);
            return Ok((name, args, next));
        }
        if prefix == 0xf3 && matches!(op, 0xb8 | 0xbc | 0xbd) {
            let width = if self.count16 && width != 64 {
                16
            } else {
                width
            };
            return Ok((
                match op {
                    0xb8 => "popcnt",
                    0xbc => "tzcnt",
                    _ => "lzcnt",
                },
                self.two_operands(width, width, true)?,
                next,
            ));
        }
        if matches!(prefix, 0 | 0x66) {
            match op {
                0x01 if prefix == 0 && self.byte()? == 0xd0 => {
                    return Ok(("xgetbv", vec![], next));
                }
                0x0b if prefix == 0 => return Ok(("ud2", vec![], Flow::Trap)),
                // UD1 consumes ModR/M, SIB and displacement even though its
                // nominal operands are never read before the invalid-opcode fault.
                0xb9 => return Ok(("ud1", self.two_operands(width, width, true)?, Flow::Trap)),
                0x0d if prefix == 0 => {
                    let m = self.byte()?;
                    ensure!(
                        m < 0xc0 && m & 0x38 == 8,
                        "expected PREFETCHW memory operand"
                    );
                    return Ok(("prefetchw", vec![self.rm(m, 8)?], next));
                }
                0x18 if prefix == 0 => {
                    let m = self.byte()?;
                    ensure!(m < 0xc0, "prefetch requires a memory operand");
                    let name = match (m >> 3) & 7 {
                        0 => "prefetchnta",
                        1 => "prefetcht0",
                        2 => "prefetcht1",
                        3 => "prefetcht2",
                        _ => bail!("unsupported 0f 18 group"),
                    };
                    return Ok((name, vec![self.rm(m, 8)?], next));
                }
                // Recognize the boundary only. EMMS changes the x87 tag
                // word and must remain unsupported by integer SSA.
                0x77 if prefix == 0 && self.data.starts_with(&[0x0f, 0x77]) => {
                    return Ok(("emms", vec![], next));
                }
                0x1f => {
                    let m = self.byte()?;
                    ensure!(m & 0x38 == 0, "unsupported 0f 1f group");
                    return Ok((
                        "nop",
                        vec![self.rm(m, if m >= 0xc0 { width } else { 0 })?],
                        next,
                    ));
                }
                0xc7 if prefix == 0 => {
                    let m = self.byte()?;
                    ensure!(m < 0xc0 && (m >> 3) & 7 == 1, "unsupported 0f c7 group");
                    let (name, bits) = if width == 64 {
                        ("cmpxchg16b", 128)
                    } else {
                        ("cmpxchg8b", 64)
                    };
                    return Ok((name, vec![self.rm(m, bits)?], next));
                }
                0x38 => {
                    let name = match (prefix, self.byte()?) {
                        (0x66, 0x00) => "pshufb",
                        (0, 0xcb) => "sha256rnds2",
                        (0, 0xcc) => "sha256msg1",
                        (0, 0xcd) => "sha256msg2",
                        (_, n) => bail!("unsupported 0f 38 {n:02x} (prefix {prefix:02x})"),
                    };
                    return Ok((name, self.two_operands(128, 128, true)?, next));
                }
                0x3a if prefix == 0x66 => {
                    let code = self.byte()?;
                    if matches!(code, 0x14..=0x17 | 0x20 | 0x22) {
                        let m = self.byte()?;
                        let (name, mem_bits) = match code {
                            0x14 => ("pextrb", 8),
                            0x15 => ("pextrw", 16),
                            0x16 if self.rex & 8 != 0 => ("pextrq", 64),
                            0x16 => ("pextrd", 32),
                            0x17 => ("extractps", 32),
                            0x20 => ("pinsrb", 8),
                            0x22 if self.rex & 8 != 0 => ("pinsrq", 64),
                            _ => ("pinsrd", 32),
                        };
                        let rm = self.rm(
                            m,
                            if m >= 0xc0 {
                                mem_bits.max(32)
                            } else {
                                mem_bits
                            },
                        )?;
                        let reg = self.reg_field(m, 128);
                        let mut args = if code >= 0x20 {
                            vec![reg, rm]
                        } else {
                            vec![rm, reg]
                        };
                        args.push(self.immediate(8, false)?);
                        return Ok((name, args, next));
                    }
                    let name = match code {
                        0x0e => "pblendw",
                        0x63 if self.slot_effects => "pcmpistri",
                        n => bail!("unsupported 0f 3a {n:02x}"),
                    };
                    let mut args = self.two_operands(128, 128, true)?;
                    args.push(self.immediate(8, false)?);
                    return Ok((name, args, next));
                }
                0x50 => {
                    let m = self.byte()?;
                    ensure!(m >= 0xc0, "expected xmm source for movmsk");
                    return Ok((
                        if prefix == 0x66 {
                            "movmskpd"
                        } else {
                            "movmskps"
                        },
                        vec![self.reg_field(m, 32), self.rm(m, 128)?],
                        next,
                    ));
                }
                // Only canonical, register-direct CR8 transfers in exact relocation slots.
                0x20 | 0x22
                    if self.slot_effects
                        && prefix == 0
                        && matches!(self.rex, 0x44 | 0x45)
                        && self.at == 3 =>
                {
                    let m = self.byte()?;
                    ensure!(m & 0xf8 == 0xc0, "expected CR8 register transfer");
                    ensure!(
                        self.rex != 0x44 || m != 0xc4,
                        "stack pointer in CR8 transfer"
                    );
                    let name = if op == 0x20 { "read_cr8" } else { "write_cr8" };
                    return Ok((name, vec![self.rm(m, 64)?], next));
                }
                0x30 | 0x32 | 0x33 if self.slot_effects && prefix == 0 && self.rex == 0 => {
                    let name = match op {
                        0x30 => "wrmsr",
                        0x32 => "rdmsr",
                        _ => "rdpmc",
                    };
                    return Ok((name, vec![], next));
                }
                0x31 if prefix == 0 => return Ok(("rdtsc", vec![], next)),
                0xa2 if prefix == 0 => return Ok(("cpuid", vec![], next)),
                0xc8..=0xcf if prefix == 0 => {
                    return Ok((
                        "bswap",
                        vec![self.reg((op & 7) as usize | self.b(), width)],
                        next,
                    ));
                }
                0xa4 | 0xa5 | 0xac | 0xad => {
                    let mut args = self.two_operands(width, width, false)?;
                    args.push(if op & 1 == 0 {
                        self.immediate(8, false)?
                    } else {
                        self.reg(1, 8)
                    });
                    return Ok((if op < 0xac { "shld" } else { "shrd" }, args, next));
                }
                0x12 | 0x13 | 0x17 => {
                    let m = self.byte()?;
                    if op == 0x12 && m >= 0xc0 && prefix == 0 {
                        return Ok((
                            "movhlps",
                            vec![self.reg_field(m, 128), self.rm(m, 128)?],
                            next,
                        ));
                    }
                    ensure!(m < 0xc0, "expected memory operand for low/high vector move");
                    let name = match (op, prefix) {
                        (0x17, 0) => "movhps",
                        (0x17, _) => "movhpd",
                        (_, 0) => "movlps",
                        _ => "movlpd",
                    };
                    let reg = self.reg_field(m, 128);
                    let mem = self.rm(m, 64)?;
                    return Ok((
                        name,
                        if op == 0x12 {
                            vec![reg, mem]
                        } else {
                            vec![mem, reg]
                        },
                        next,
                    ));
                }
                0xc4 if prefix == 0x66 => {
                    let m = self.byte()?;
                    let src = self.rm(m, if m >= 0xc0 { 32 } else { 16 })?;
                    return Ok((
                        "pinsrw",
                        vec![self.reg_field(m, 128), src, self.immediate(8, false)?],
                        next,
                    ));
                }
                0xc6 => {
                    let mut args = self.two_operands(128, 128, true)?;
                    args.push(self.immediate(8, false)?);
                    return Ok((if prefix == 0 { "shufps" } else { "shufpd" }, args, next));
                }
                0xd7 if prefix == 0x66 => {
                    let m = self.byte()?;
                    ensure!(m >= 0xc0, "expected XMM source for pmovmskb");
                    return Ok((
                        "pmovmskb",
                        vec![self.reg_field(m, 32), self.rm(m, 128)?],
                        next,
                    ));
                }
                0x40..=0x4f => {
                    return Ok((
                        CMOV[(op & 15) as usize],
                        self.two_operands(width, width, true)?,
                        next,
                    ));
                }
                0x80..=0x8f if prefix == 0 => {
                    return Ok((
                        JCC[(op & 15) as usize],
                        vec![self.relative(false)?],
                        Flow::Conditional,
                    ));
                }
                0x90..=0x9f => {
                    let m = self.byte()?;
                    return Ok((SET[(op & 15) as usize], vec![self.rm(m, 8)?], next));
                }
                0xaf => return Ok(("imul", self.two_operands(width, width, true)?, next)),
                0xbc | 0xbd => {
                    return Ok((
                        if op == 0xbc { "bsf" } else { "bsr" },
                        self.two_operands(width, width, true)?,
                        next,
                    ));
                }
                0xb0 | 0xb1 | 0xc0 | 0xc1 => {
                    let bits = if op & 1 == 0 { 8 } else { width };
                    return Ok((
                        if op < 0xc0 { "cmpxchg" } else { "xadd" },
                        self.two_operands(bits, bits, false)?,
                        next,
                    ));
                }
                0xa3 | 0xab | 0xb3 | 0xbb => {
                    let name = ["bt", "bts", "btr", "btc"][((op >> 3) & 3) as usize];
                    return Ok((name, self.two_operands(width, width, false)?, next));
                }
                0xba => {
                    let m = self.byte()?;
                    let group = (m >> 3) & 7;
                    ensure!(group >= 4, "unsupported 0f ba group");
                    let name = ["bt", "bts", "btr", "btc"][(group - 4) as usize];
                    return Ok((
                        name,
                        vec![self.rm(m, width)?, self.immediate(8, false)?],
                        next,
                    ));
                }
                0xae if prefix == 0 => {
                    let name = match self.byte()? {
                        m if self.slot_effects
                            && m < 0xc0
                            && matches!((m >> 3) & 7, 2 | 3)
                            && self.rex == 0
                            && !self.addr32
                            && self.segment.is_none() =>
                        {
                            let slot = self.rm(m, 32)?;
                            ensure!(
                                matches!(
                                    slot,
                                    Operand::Memory {
                                        base: Some("rsp"),
                                        index: None,
                                        ..
                                    }
                                ),
                                "unsupported MXCSR slot"
                            );
                            if m & 8 == 0 {
                                // Keep control loads clear of the stack-top qword.
                                ensure!(
                                    matches!(
                                        slot,
                                        Operand::Memory {
                                            displacement: 8..,
                                            ..
                                        }
                                    ),
                                    "unsupported MXCSR source"
                                );
                                return Ok(("ldmxcsr", vec![slot], next));
                            }
                            return Ok(("stmxcsr", vec![slot], next));
                        }
                        0xe8 => "lfence",
                        0xf0 => "mfence",
                        0xf8 => "sfence",
                        _ => bail!("unsupported 0f ae form"),
                    };
                    return Ok((name, vec![], next));
                }
                0x6e | 0x7e if prefix == 0x66 => {
                    let bits = if width == 64 { 64 } else { 32 };
                    return Ok((
                        if bits == 64 { "movq" } else { "movd" },
                        self.two_operands(128, bits, op == 0x6e)?,
                        next,
                    ));
                }
                0x71..=0x73 if prefix == 0x66 => {
                    let m = self.byte()?;
                    ensure!(m >= 0xc0, "expected XMM shift register");
                    let name = match (op, (m >> 3) & 7) {
                        (0x71, 2) => "psrlw",
                        (0x71, 4) => "psraw",
                        (0x71, 6) => "psllw",
                        (0x72, 2) => "psrld",
                        (0x72, 4) => "psrad",
                        (0x72, 6) => "pslld",
                        (0x73, 2) => "psrlq",
                        (0x73, 3) => "psrldq",
                        (0x73, 6) => "psllq",
                        (0x73, 7) => "pslldq",
                        _ => bail!("unsupported packed shift"),
                    };
                    return Ok((
                        name,
                        vec![self.rm(m, 128)?, self.immediate(8, false)?],
                        next,
                    ));
                }
                0xc5 if prefix == 0x66 => {
                    let m = self.byte()?;
                    ensure!(m >= 0xc0, "expected XMM source for pextrw");
                    return Ok((
                        "pextrw",
                        vec![
                            self.reg_field(m, 32),
                            self.rm(m, 128)?,
                            self.immediate(8, false)?,
                        ],
                        next,
                    ));
                }
                0x16 if prefix == 0 => {
                    let m = self.byte()?;
                    let (name, bits) = if m >= 0xc0 {
                        ("movlhps", 128)
                    } else {
                        ("movhps", 64)
                    };
                    return Ok((name, vec![self.reg_field(m, 128), self.rm(m, bits)?], next));
                }
                0xb6 | 0xb7 | 0xbe | 0xbf => {
                    let bits = if op & 1 == 0 { 8 } else { 16 };
                    ensure!(bits < width, "unsupported extension widths");
                    return Ok((
                        if op < 0xbe { "movzx" } else { "movsx" },
                        self.two_operands(width, bits, true)?,
                        next,
                    ));
                }
                _ => {}
            }
        }
        {
            // Scalar operations name an XMM register even when a memory source
            // would contain just 32 or 64 bits.
            let scalar = match (prefix, op) {
                (0xf2 | 0xf3, 0x2a) => {
                    let name = if prefix == 0xf2 {
                        "cvtsi2sd"
                    } else {
                        "cvtsi2ss"
                    };
                    return Ok((name, self.two_operands(128, width, true)?, next));
                }
                (0xf2, 0x12) => Some(("movddup", 128, 64)),
                (0xf2, 0x2d) => Some(("cvtsd2si", width, 64)),
                (0xf3, 0x2d) => Some(("cvtss2si", width, 32)),
                (0xf2, 0x2c) => Some(("cvttsd2si", width, 64)),
                (0xf3, 0x2c) => Some(("cvttss2si", width, 32)),
                (0xf3, 0xe6) => Some(("cvtdq2pd", 128, 64)),
                _ => None,
            };
            if let Some((name, dest, bits)) = scalar {
                let m = self.byte()?;
                let src = self.rm(m, if m >= 0xc0 { 128 } else { bits })?;
                return Ok((name, vec![self.reg_field(m, dest), src], next));
            }
        }
        let (plain, mem_bits) = match (prefix, op) {
            (0xf3, 0x7e) | (0x66, 0xd6) => ("movq", 64),
            (0, 0x10 | 0x11) => ("movups", 128),
            (0, 0x28 | 0x29) => ("movaps", 128),
            (0x66, 0x10 | 0x11) => ("movupd", 128),
            (0x66, 0x28 | 0x29) => ("movapd", 128),
            (0x66, 0x6f | 0x7f) => ("movdqa", 128),
            (0xf3, 0x6f | 0x7f) => ("movdqu", 128),
            (0xf2, 0x10 | 0x11) => ("movsd", 64),
            (0xf3, 0x10 | 0x11) => ("movss", 32),
            _ => bail!("unsupported opcode 0f {op:02x} (prefix {prefix:02x})"),
        };
        let m = self.byte()?;
        let reg = self.reg_field(m, 128);
        let rm = self.rm(m, if m >= 0xc0 { 128 } else { mem_bits })?;
        let operands = if matches!(op, 0x10 | 0x28 | 0x6f | 0x7e) {
            vec![reg, rm]
        } else {
            vec![rm, reg]
        };
        Ok((plain, operands, next))
    }
}
