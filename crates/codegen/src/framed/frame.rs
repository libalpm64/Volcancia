//! Translate Win64 frame setup between machine operands, entry-relative
//! stack slots and the displacement stored in UNWIND_INFO.
use super::*;

#[derive(Debug, Serialize)]
pub struct Frame {
    pub saved: Vec<u8>,
    pub allocation: u32,
    /// RBP relative to entry RSP. A later stack allocation does not change it.
    pub frame_pointer: Option<i32>,
    /// Bytes added to the RSP at SET_FPREG. Stored in units of 16 on disk.
    pub frame_offset: u8,
    /// Operations in prologue order. Offsets are relative to the new entry.
    pub prologue: Vec<Code>,
}

impl Frame {
    pub(super) fn size(&self) -> i32 {
        self.allocation as i32 + 8 * self.saved.len() as i32
    }

    /// The ABI stack delta includes pushed registers. Only the part of
    /// the allocation below the first save can serve as outgoing space.
    pub(super) fn valid_call_frame(&self) -> bool {
        self.usable() >= 32 && allocate::valid_call_frame(-i64::from(self.size()))
    }

    /// Fixed base displacement from the stack pointer on entry.
    pub(super) fn entry_base(&self, name: &str) -> Option<i32> {
        match name {
            "rsp" => Some(-self.size()),
            "rbp" => self.frame_pointer,
            _ => None,
        }
    }

    /// Translate to the completed allocation, where unwind slots and outgoing arguments live.
    pub(super) fn allocated_base(&self, name: &str) -> Option<i32> {
        self.entry_base(name)?.checked_add(self.size())
    }

    // UWOP_SAVE_XMM128 locations are relative to the final RSP, including
    // when the machine operand uses a biased RBP frame register.
    pub(super) fn xmm_slot(&self, mem: Operand) -> Option<u32> {
        let base_mem!(base, displacement, 128) = mem else {
            return None;
        };
        let bias = self.allocated_base(base)?;
        u32::try_from(bias.checked_add(displacement)?).ok()
    }

    pub(super) fn xmm_saves(&self) -> impl Iterator<Item = (u8, u32)> + '_ {
        self.prologue.iter().filter_map(|c| match c.op {
            Operation::SaveXmm { register, offset } => Some((register, offset)),
            _ => None,
        })
    }

    pub(super) fn usable(&self) -> u32 {
        self.xmm_saves()
            .map(|(_, offset)| offset)
            .chain(self.local_saves())
            .min()
            .unwrap_or(self.allocation)
    }

    fn local_saves(&self) -> impl Iterator<Item = u32> + '_ {
        self.prologue.iter().filter_map(|c| match c.op {
            Operation::Save { offset, .. } if c.end_offset != 0 && offset < self.allocation => {
                Some(offset)
            }
            _ => None,
        })
    }

    pub(super) fn private_end(&self) -> i32 {
        self.usable() as i32 - self.size()
    }

    /// Entry-RSP-relative half-open interval. The outgoing call area
    /// still needs a contiguous prefix (usable), but a local may live
    /// between two noncontiguous vector saves.
    pub(super) fn owns_local(&self, start: i32, end: i32) -> bool {
        let lo = i64::from(start) + i64::from(self.size());
        let hi = i64::from(end) + i64::from(self.size());
        lo >= 0
            && lo < hi
            && hi <= i64::from(self.allocation)
            && self
                .local_saves()
                .all(|slot| hi <= i64::from(slot) || lo >= i64::from(slot) + 8)
            && self.xmm_saves().all(|(_, slot)| {
                let slot = i64::from(slot);
                hi <= slot || lo >= slot + 16
            })
    }

    pub(super) fn xmm(op: Operand) -> Option<u8> {
        let Operand::Register { name, bits: 128 } = op else {
            return None;
        };
        name.strip_prefix("xmm")?
            .parse()
            .ok()
            .filter(|n| (6..16).contains(n))
    }

    // YMM and ZMM writes also overwrite the nonvolatile low 128 bits.
    // Keep this distinct from xmm(): wide reads cannot restore a 16-byte save.
    fn written_xmm(op: Operand) -> Option<u8> {
        let Operand::Register { name, bits } = op else {
            return None;
        };
        let prefix = match bits {
            128 => "xmm",
            256 => "ymm",
            512 => "zmm",
            _ => return None,
        };
        name.strip_prefix(prefix)?
            .parse()
            .ok()
            .filter(|n| (6..16).contains(n))
    }

    pub(super) fn restore(&self, i: &Decoded) -> Option<u8> {
        let [dst, src] = i.operands.as_slice() else {
            return None;
        };
        if !matches!(
            i.mnemonic,
            "movaps"
                | "movapd"
                | "movdqa"
                | "movups"
                | "movdqu"
                | "vmovdqu"
                | "vmovaps"
                | "vmovdqa"
                | "vmovapd"
        ) || i.modifier.is_some()
        {
            return None;
        }
        let r = Self::xmm(*dst)?;
        let at = self.xmm_slot(*src)?;
        self.xmm_saves().any(|pair| pair == (r, at)).then_some(r)
    }

    // A restore may be separated from the stack release by a shared exit
    // block. Track the last write to each saved lane on every incoming path.
    // active_frame_exits contains only independently validated continuations
    // or verified fault and breakpoint sites. Their unwind slots are still live.
    pub(super) fn verify_restores(
        &self,
        f: &Function,
        blocks: &BTreeMap<u32, Vec<Selected>>,
        active_frame_exits: &BTreeSet<u32>,
        release_vectors: &BTreeMap<u32, u8>,
    ) -> Result<()> {
        let saved = self.xmm_saves().fold(0u16, |mask, (r, _)| mask | (1 << r));
        if saved == 0 {
            return Ok(());
        }
        let root = f.range.begin_rva;
        let mut flow = Worklist::new(root, 0u16, dataflow::intersect);
        while let Some(at) = flow.pop() {
            let mut restored = flow.state(at);
            for s in &blocks[&at] {
                let i = &s.inst;
                if let Some(r) = self.restore(i).or_else(|| match s.sources.as_slice() {
                    [site] => release_vectors.get(site).copied(),
                    _ => None,
                }) {
                    restored |= 1 << r;
                } else if !matches!(
                    i.mnemonic,
                    "comiss"
                        | "comisd"
                        | "ucomiss"
                        | "ucomisd"
                        | "vcomisd"
                        | "vcomiss"
                        | "vucomiss"
                        | "vucomisd"
                        | "vtestps"
                ) && let Some(r) =
                    i.operands.first().and_then(|op| Self::written_xmm(*op))
                {
                    ensure!(saved & (1 << r) != 0, "unpreserved XMM register");
                    restored &= !(1 << r);
                }
            }
            let exit = &f.blocks[&at].exit;
            if let Exit::UnknownTarget { site } = exit
                && !active_frame_exits.contains(&at)
            {
                ensure!(
                    // Conditional split branches keep the frame active.
                    // tail::validate compares every save in the target unwind
                    // record. Only the local continuation needs propagation.
                    (site.condition.is_none()
                        || (site.frontier.transfer == ir::Transfer::DirectJump
                            && site.continuation.is_some()
                            && self.size() > 0))
                        && (site.frontier.kind != ir::FrontierKind::Gap
                            || site.frontier.transfer == ir::Transfer::DirectCall),
                    "split range with vector saves"
                );
            }
            let mut edges = exit.edges(None).peekable();
            // A fault leaves the saved registers in their unwind slots.
            // Only a returning or tail path must restore them itself.
            if edges.peek().is_none()
                && !active_frame_exits.contains(&at)
                && !matches!(exit, Exit::Finding {site} if site.finding.kind == ir::FindingKind::Trap && site.finding.mnemonic == "ud2")
            {
                ensure!(restored == saved, "missing XMM restore");
            }
            for edge in edges {
                flow.send(edge.rva, &restored);
            }
        }
        ensure!(flow.len() == f.blocks.len(), "unvisited XMM restore state");
        Ok(())
    }

    fn establish_rbp(&mut self, displacement: i32) -> Result<Operation> {
        ensure!(
            self.saved.contains(&5) && self.frame_pointer.is_none(),
            "unsaved or duplicate frame register"
        );
        ensure!(
            (0..=240).contains(&displacement) && displacement % 16 == 0,
            "unencodable frame offset"
        );
        self.frame_pointer = Some(displacement - self.size());
        self.frame_offset = displacement as u8;
        Ok(Operation::SetFrame)
    }

    /// Cold entries already have a frame. Follow straight-line preparation
    /// and call continuations up to a fault or the verified final resume PC.
    /// The narrower inherited() proof is still used for transitive tails.
    pub(super) fn cold(g: &cfg::Graph, u: &UnwindInfo) -> Result<Self> {
        if let Ok(frame) = Self::inherited(g, u) {
            return Ok(frame);
        }
        ensure!(
            g.unvisited.is_empty() && !u.exception_handler && !u.termination_handler,
            "invalid cold entry"
        );
        let mut call = false;
        let mut code = g.instructions().peekable();
        while let Some(item) = code.next() {
            let i = &item.instruction;
            if code.peek().is_none() {
                ensure!(
                    (i.flow == Flow::Trap && i.mnemonic == "ud2" && i.len == 2)
                        || (call && i.mnemonic == "nop" && i.len == 1),
                    "unsupported inherited frame body"
                );
                return Self::inherited_record(u, call, None);
            }
            match i.flow {
                Flow::Next if cfg::preserves_frame(i) && i.modifier.is_none() => {}
                Flow::Call => call = true,
                _ => bail!("unsupported inherited frame body"),
            }
        }
        bail!("empty inherited range")
    }

    /// A split range starts *after* the allocation. Require explicit
    /// final-RSP-relative saves and a terminal path with no frame edits.
    pub(super) fn inherited(g: &cfg::Graph, u: &UnwindInfo) -> Result<Self> {
        let mut code = g.instructions();
        let first = &code.next().context("empty inherited range")?.instruction;
        let last = &code.next().context("short inherited range")?.instruction;
        let trap = matches!(first.mnemonic, "mov" | "movzx")
            && first.operands.iter().any(|o| {
                matches!(
                    o,
                    Operand::Memory {
                        address_bits: 64,
                        segment: None,
                        base: None,
                        index: None,
                        ..
                    }
                )
            })
            && last.mnemonic == "ud2"
            && last.flow == Flow::Trap;
        let call = first.flow == Flow::Call
            && first.direct_target().is_some()
            && last.mnemonic == "nop"
            && g.blocks.len() == 2;
        ensure!(
            code.next().is_none() && (trap || call) && g.unvisited.is_empty(),
            "unsupported inherited frame body"
        );
        ensure!(
            !u.exception_handler && !u.termination_handler,
            "unexpected inherited handler"
        );
        Self::inherited_record(u, call, None)
    }

    /// A cold entry inherits its established frame. Zero-offset saves
    /// describe the incoming stack and must never be emitted as pushes.
    pub(super) fn inherited_record(
        u: &UnwindInfo,
        call: bool,
        handler: Option<u32>,
    ) -> Result<Self> {
        let bytes = u32::try_from(u.stack_bytes)?;
        ensure!(
            bytes >= 8
                && bytes % 8 == 0
                && (!call || (bytes >= 40 && bytes % 16 == 8))
                && bytes <= i32::MAX as u32
                && u.codes.iter().all(|c| c.end_offset == 0),
            "invalid inherited frame"
        );
        let mut frame = Self {
            saved: vec![],
            allocation: bytes,
            frame_pointer: None,
            frame_offset: 0,
            prologue: vec![],
        };
        let mut occupied = BTreeSet::new();
        let mut regs = BTreeSet::new();
        for c in u.codes.iter().rev() {
            let (reg, offset, width, op) = match c.op {
                Operation::Allocate { bytes: n } if n == bytes && frame.prologue.is_empty() => {
                    frame.prologue.push(Code {
                        end_offset: 0,
                        op: Operation::Allocate { bytes },
                    });
                    continue;
                }
                Operation::Save { register, offset } if nonvolatile(register) => {
                    (register, offset, 8, Operation::Save { register, offset })
                }
                Operation::SaveXmm { register, offset } if (6..16).contains(&register) => (
                    register + 16,
                    offset,
                    16,
                    Operation::SaveXmm { register, offset },
                ),
                _ => bail!("unsupported inherited save"),
            };
            ensure!(
                !frame.prologue.is_empty()
                    && regs.insert(reg)
                    && offset % width == 0
                    && width <= bytes
                    && offset <= bytes - width
                    && (!call || offset >= 32)
                    && (offset..offset + width).all(|n| occupied.insert(n)),
                "invalid inherited save"
            );
            frame.prologue.push(Code { end_offset: 0, op });
        }
        ensure!(!frame.prologue.is_empty(), "missing inherited allocation");
        frame.check_record(u, handler)?;
        Ok(frame)
    }

    /// Callers choose the verified instruction span. A first block and
    /// a complete graph need not expose the same prefix.
    pub(super) fn checked_prefix<'a>(
        code: impl Iterator<Item = &'a cfg::Located>,
        u: &UnwindInfo,
        handler: Option<u32>,
    ) -> Result<Self> {
        let f = Self::decode(code.map(|l| &l.instruction), u.codes.len())?;
        f.check_record(u, handler)?;
        Ok(f)
    }

    pub(super) fn decode<'a>(
        code: impl Iterator<Item = &'a Decoded>,
        count: usize,
    ) -> Result<Self> {
        Self::decode_frame(code, count, None)
    }

    /// The caller has already checked the complete probe
    /// and the unique continuation containing SUB RSP,RAX.
    pub(super) fn decode_frame<'a>(
        mut code: impl Iterator<Item = &'a Decoded>,
        count: usize,
        probe: Option<u32>,
    ) -> Result<Self> {
        use Operand::*;
        let mut frame = Self {
            saved: vec![],
            allocation: 0,
            frame_pointer: None,
            frame_offset: 0,
            prologue: vec![],
        };
        let mut end = 0u8;
        let mut loaded = false;
        let mut called = false;
        let mut applied = false;
        while frame.prologue.len() < count {
            let i = code.next().context("short prologue")?;
            ensure!(i.modifier.is_none(), "modified prologue");
            end = end.checked_add(i.len).context("prologue too long")?;
            let op = match (i.mnemonic, i.operands.as_slice()) {
                ("endbr64", []) if end == i.len => continue,
                (
                    "mov",
                    [
                        Register {
                            name: "eax",
                            bits: 32,
                        },
                        Immediate { raw, .. },
                    ],
                ) if probe.is_some_and(|n| u64::from(n) == *raw)
                    && !loaded
                    && frame.allocation == 0 =>
                {
                    loaded = true;
                    continue;
                }
                ("call", _) if loaded && !called && i.flow == Flow::Call => {
                    called = true;
                    continue;
                }
                (
                    "sub",
                    [
                        Register {
                            name: "rsp",
                            bits: 64,
                        },
                        _,
                    ],
                ) if called && !applied && frame.allocation == 0 => {
                    let bytes = probe.context("missing probe size")?;
                    ensure!(
                        // Both verified helpers touch the final page even for
                        // sub-page requests. Saved registers are separate.
                        bytes != 0
                            && bytes <= i32::MAX as u32 - 128
                            && bytes % 8 == 0
                            && allocate::probe_subtraction(i, bytes),
                        "invalid probe allocation"
                    );
                    applied = true;
                    frame.allocation = bytes;
                    Operation::Allocate { bytes }
                }
                ("push", [r @ Register { bits: 64, .. }]) => {
                    let register = reg_num(*r).context("bad push")?;
                    ensure!(
                        nonvolatile(register)
                            && !frame.saved.contains(&register)
                            && frame.allocation == 0
                            && frame.frame_pointer.is_none(),
                        "unsupported save"
                    );
                    frame.saved.push(register);
                    Operation::Push { register }
                }
                (
                    "mov",
                    [
                        Register {
                            name: "rbp",
                            bits: 64,
                        },
                        Register {
                            name: "rsp",
                            bits: 64,
                        },
                    ],
                ) => frame.establish_rbp(0)?,
                (
                    "lea",
                    [
                        Register {
                            name: "rbp",
                            bits: 64,
                        },
                        base_mem!("rsp", displacement, 0),
                    ],
                ) => frame.establish_rbp(*displacement)?,
                (
                    "movaps" | "movapd" | "movdqa" | "movdqu" | "vmovdqu" | "vmovaps" | "movups",
                    [mem, src],
                ) => {
                    let register = Self::xmm(*src).context("invalid XMM save")?;
                    let offset = frame.xmm_slot(*mem).context("invalid XMM save address")?;
                    ensure!(
                        frame.size() % 16 == 8
                            && offset.is_multiple_of(16)
                            && offset
                                .checked_add(16)
                                .is_some_and(|end| end <= frame.allocation)
                            && !frame.xmm_saves().any(|(r, n)| r == register || n == offset),
                        "invalid or duplicate XMM save"
                    );
                    Operation::SaveXmm { register, offset }
                }
                _ => {
                    let bytes = allocate::stack_adjustment(i)
                        .filter(|delta| *delta < 0 && delta % 8 == 0)
                        .map(|delta| -delta as u32)
                        .context("unsupported frame operation")?;
                    ensure!(
                        frame.allocation == 0 && bytes <= 4096,
                        "unsupported allocation"
                    );
                    frame.allocation = bytes;
                    Operation::Allocate { bytes }
                }
            };
            frame.prologue.push(Code {
                end_offset: end,
                op,
            });
        }
        ensure!(probe.is_none() || applied, "incomplete stack probe");
        Ok(frame)
    }

    // The count is in two-byte slots. Large allocations consume two slots,
    // and trailing alignment is excluded from the count.
    pub(super) fn encode_unwind(&self) -> Result<Vec<u8>> {
        let prologue = self.prologue.last().map_or(0, |c| c.end_offset);
        let mut bytes = vec![
            1,
            prologue,
            0,
            // A working RBP can be present even when the unwind record
            // has no SET_FPREG and remains relative to RSP.
            if self
                .prologue
                .iter()
                .any(|c| matches!(c.op, Operation::SetFrame))
            {
                (self.frame_offset / 16) << 4 | 5
            } else {
                0
            },
        ];
        for code in self.prologue.iter().rev() {
            bytes.push(code.end_offset);
            match code.op {
                Operation::Push { register } => bytes.push(register << 4),
                Operation::Save { register, offset } => {
                    bytes.push((register << 4) | 4);
                    bytes.extend(u16::try_from(offset / 8)?.to_le_bytes());
                }
                Operation::SetFrame => bytes.push(3),
                Operation::SaveXmm { register, offset } => {
                    bytes.push((register << 4) | 8);
                    bytes.extend(u16::try_from(offset / 16)?.to_le_bytes());
                }
                Operation::Allocate { bytes: n } if n <= 128 => {
                    bytes.push((((n / 8 - 1) as u8) << 4) | 2)
                }
                Operation::Allocate { bytes: n } => {
                    bytes.push(1);
                    bytes.extend(u16::try_from(n / 8)?.to_le_bytes());
                }
                _ => bail!("unsupported unwind operation"),
            }
        }
        bytes[2] = u8::try_from((bytes.len() - 4) / 2)?;
        bytes.resize(bytes.len().next_multiple_of(4), 0);
        Ok(bytes)
    }

    /// Verify the source record or the linker's independently generated record.
    pub fn check_unwind(&self, u: &UnwindInfo) -> Result<()> {
        // A pushed RBP can serve as a working address without being
        // declared as an unwind frame register in a SAVE_NONVOL frame.
        if self.frame_pointer.is_some()
            && self.saved.contains(&5)
            && self.homes().next().is_some()
            && u.version == 1
        {
            return self.check_fixed_record(u, None);
        }
        self.check_record(u, None)
    }

    pub(super) fn check_record(&self, u: &UnwindInfo, handler: Option<u32>) -> Result<()> {
        ensure!(u.version == 1, "requires fixed layout for unwind version 2");
        ensure!(
            u.frame_register == self.frame_pointer.map(|_| 5),
            "unwind data does not describe frame"
        );
        self.check_fixed_record(u, handler)
    }

    // Called for v2 only after StructuralIr has validated the original
    // epilogue offsets. The slot emitter verifies their bytes after encoding.
    pub(super) fn check_fixed_record(&self, u: &UnwindInfo, handler: Option<u32>) -> Result<()> {
        ensure!(
            matches!(u.version, 1 | 2)
                && u.chain.is_none()
                && u.handler_rva == handler
                && u.frame_register
                    == self
                        .frame_pointer
                        .filter(|_| self.prologue.iter().any(|op| op.op == Operation::SetFrame))
                        .map(|_| 5)
                && u.frame_offset == u32::from(self.frame_offset)
                && u.stack_bytes == self.size() as u64
                && u.prologue_size == self.prologue.last().map_or(0, |c| c.end_offset)
                && u.codes.len() == self.prologue.len()
                && u.codes
                    .iter()
                    .rev()
                    .zip(&self.prologue)
                    .all(|(a, b)| a.op == b.op && a.end_offset == b.end_offset),
            "unwind data does not describe frame"
        );
        Ok(())
    }

    pub(super) fn epilogue(&self, code: &[&Decoded]) -> Result<usize> {
        self.return_prefix(code, false)
    }

    pub(super) fn return_prefix(
        &self,
        code: &[&Decoded],
        allow_frame_release: bool,
    ) -> Result<usize> {
        let (ret, prior) = code.split_last().context("empty return block")?;
        ensure!(
            (ret.mnemonic == "ret" && ret.operands.is_empty()) || ret.is_ret_imm_zero(),
            "nonstandard return"
        );
        self.restored_prefix(prior, allow_frame_release)
    }

    pub(super) fn tail_epilogue(&self, code: &[&Decoded]) -> Result<usize> {
        let (jmp, prior) = code.split_last().context("empty tail block")?;
        ensure!(
            jmp.flow == Flow::Jump && jmp.mnemonic == "jmp" && jmp.modifier.is_none(),
            "nonstandard tail jump"
        );
        self.restored_prefix(prior, false)
    }

    /// A shared suffix can start in a predecessor. The state is the
    /// number of completed unwind steps, which uniquely determines RSP
    /// and the restored GPR set. An unknown incoming edge cannot inherit
    /// a partially discharged frame.
    pub(super) fn shared_epilogues(&self, g: &cfg::Graph) -> Option<BTreeMap<u32, usize>> {
        self.release_paths(g, None)
    }

    pub(super) fn release_paths(
        &self,
        g: &cfg::Graph,
        guard: Option<EntrySplit>,
    ) -> Option<BTreeMap<u32, usize>> {
        use cfg::{EdgeKind, Resolution};
        if self.size() == 0
            || self.frame_pointer.is_some()
            || self.xmm_saves().next().is_some()
            || g.exception.is_some()
            || g.edges()
                .any(|e| e.kind == EdgeKind::Jump && e.resolution == Resolution::Indirect)
        {
            return None;
        }
        if !g.blocks.iter().any(|b| {
            b.edges.iter().any(|e| e.resolution == Resolution::Block)
                && b.instructions.iter().any(|l| {
                    l.instruction.mnemonic == "pop"
                        || allocate::stack_adjustment(&l.instruction).is_some_and(|v| v > 0)
                })
        }) {
            return None;
        }
        let entry = g.range.begin_rva;
        let allocation = usize::from(self.allocation > 0);
        let complete = allocation + self.saved.len();
        let mut incoming = BTreeMap::from([(entry, 0usize)]);
        let mut pending = vec![entry];
        let mut ends = BTreeMap::new();
        let mut shared = false;
        while let Some(at) = pending.pop() {
            let b = &g.blocks[g.blocks.binary_search_by_key(&at, |b| b.begin_rva).ok()?];
            let mut step = incoming[&at];
            let start = if let Some(split) = guard {
                if at >= split.setup {
                    // A checked probe splits setup across two blocks. Its
                    // size load and call have no unwind codes of their own.
                    let end = entry.checked_add(u32::from(self.prologue.last()?.end_offset))?;
                    b.instructions.partition_point(|l| l.rva < end)
                } else {
                    0
                }
            } else if at == entry {
                self.body_start(b)
            } else {
                0
            };
            let mut end = b.instructions.len();
            for (n, l) in b.instructions.iter().enumerate().skip(start) {
                let i = &l.instruction;
                let release = allocate::stack_adjustment(i);
                if release.is_some() || i.mnemonic == "pop" {
                    if step >= complete || i.modifier.is_some() {
                        return None;
                    }
                    if step < allocation {
                        if i.mnemonic != "add" || release != Some(self.allocation.into()) {
                            return None;
                        }
                    } else {
                        let expected = self.saved.iter().rev().nth(step - allocation)?;
                        if i.mnemonic != "pop"
                            || !matches!(i.operands.as_slice(),[r@Operand::Register{bits:64,..}] if reg_num(*r)==Some(*expected))
                        {
                            return None;
                        }
                    }
                    step += 1;
                    end = end.min(n);
                } else if step > 0 {
                    if n + 1 != b.instructions.len() || !matches!(i.flow, Flow::Jump | Flow::Return)
                    {
                        return None;
                    }
                    end = end.min(n);
                }
            }
            let last = &b.instructions.last()?.instruction;
            if last.flow == Flow::Return
                && (step != complete
                    || last.mnemonic != "ret"
                    || !last.operands.is_empty()
                    || last.modifier.is_some())
            {
                return None;
            }
            for e in &b.edges {
                if e.kind == EdgeKind::Call {
                    continue;
                }
                if e.resolution != Resolution::Block {
                    if step != complete
                        || e.kind != EdgeKind::Jump
                        || last.mnemonic != "jmp"
                        || last.direct_target().is_none()
                    {
                        return None;
                    }
                    continue;
                }
                if step > 0 {
                    if !matches!(e.kind, EdgeKind::Jump | EdgeKind::Fallthrough) {
                        return None;
                    }
                    shared = true;
                }
                let dest = u32::try_from(e.target_rva?).ok()?;
                if dest == entry {
                    return None;
                }
                // Only the taken entry edge bypasses setup. Every other
                // predecessor of this RET must finish the physical release.
                let outgoing = if at == entry && guard.is_some_and(|s| dest == s.leaf) {
                    complete
                } else {
                    step
                };
                if let Some(old) = incoming.insert(dest, outgoing) {
                    if old != outgoing {
                        return None;
                    }
                } else {
                    pending.push(dest)
                }
            }
            ends.insert(at, end);
        }
        (shared && ends.len() == g.blocks.len()).then_some(ends)
    }

    fn restored_prefix(&self, prior: &[&Decoded], allow_frame_release: bool) -> Result<usize> {
        let mut iter = prior.iter().rev();
        for &r in &self.saved {
            let i = iter.next().context("missing restore")?;
            ensure!(
                i.mnemonic == "pop"
                    && matches!(i.operands.as_slice(),[op@Operand::Register{bits:64,..}] if reg_num(*op)==Some(r)),
                "wrong register restore order"
            );
        }
        if self.allocation != 0 {
            let release = iter.next().context("incorrect frame release")?;
            // LEA uses the established frame base, not the current RSP.
            // It must point exactly at the first saved register to pop.
            let via_frame = allow_frame_release
                && self.frame_pointer.is_some_and(|fp| {
                    allocate::rbp_release(release).and_then(|disp| fp.checked_add(disp))
                        == Some(-8 * self.saved.len() as i32)
                });
            ensure!(
                via_frame
                    || allocate::stack_adjustment(release) == Some(i64::from(self.allocation)),
                "incorrect frame release"
            );
        }
        Ok(iter.len())
    }
}

// A conditional entry can return before establishing a frame. Treat this
// as a different state from a branch after the matching epilogue.
#[derive(Clone, Copy)]
pub(super) struct EntrySplit {
    pub setup: u32,
    pub leaf: u32,
    pub captured: bool,
}
// A guard may return before any stack operation. The fallthrough can
// capture RSP once to address the nonvolatile saves. Its register must
// be killed on the straight-line path before any read or transfer.
fn killed_capture(g: &cfg::Graph, end: u32, reg: u8) -> bool {
    let mask = 1u64 << reg;
    for b in g.blocks.iter().skip(1).take(2) {
        for loc in b.instructions.iter().filter(|l| l.rva >= end) {
            let i = &loc.instruction;
            if i.flow != Flow::Next || i.modifier.is_some() {
                return false;
            }
            let (reads, writes) = structural::effects(i);
            if reads & mask != 0 {
                return false;
            }
            if writes & mask != 0 {
                return true;
            }
        }
        if !matches!(b.edges.as_slice(),[e] if e.kind==cfg::EdgeKind::Fallthrough && e.resolution==cfg::Resolution::Block && e.target_rva==Some(i64::from(b.end_rva)))
        {
            return false;
        }
    }
    false
}
impl EntrySplit {
    // A split RET may also be reached by falling through from the end
    // of an epilogue in another recorded range. Check the physical
    // release against the unwind operations in reverse execution order.
    pub fn released(
        self,
        b: &cfg::Block,
        u: &UnwindInfo,
        child: &BTreeMap<u8, (u32, u32)>,
    ) -> bool {
        if b.end_rva != self.leaf || u.stack_bytes == 0 {
            return false;
        }
        let mut ops = b.instructions.iter().rev();
        let mut saves = child.clone();
        // Walk backward from MOV RSP,R11 to the unique LEA that
        // reconstitutes RSP + allocation. Only checked restores may
        // intervene. R11 is volatile and cannot itself be a restore.
        let mut r11 = None;
        let mut allocated = false;
        let mut depth = 0u64;
        for c in u.codes.iter().rev() {
            match c.op {
                Operation::Push { register } => {
                    if r11.is_some() || !ops.next().map(|l| &l.instruction).is_some_and(|i| i.mnemonic=="pop" && i.modifier.is_none()
                        && matches!(i.operands.as_slice(),[op@Operand::Register{bits:64,..}] if reg_num(*op)==Some(register))) {return false}
                    depth += 8;
                }
                Operation::Allocate { bytes } => {
                    let Some(i) = ops.next().map(|l| &l.instruction) else {
                        return false;
                    };
                    if i.flow != Flow::Next || i.modifier.is_some() || r11.is_some() {
                        return false;
                    }
                    if i.mnemonic == "mov"
                        && u.version == 1
                        && !allocated
                        && bytes > 0
                        && matches!(
                            i.operands.as_slice(),
                            [
                                Operand::Register {
                                    name: "rsp",
                                    bits: 64
                                },
                                Operand::Register {
                                    name: "r11",
                                    bits: 64
                                }
                            ]
                        )
                    {
                        let Ok(bias) = i32::try_from(bytes) else {
                            return false;
                        };
                        r11 = Some(bias);
                    } else if i.mnemonic != "add"
                        || allocate::stack_adjustment(i) != Some(i64::from(bytes))
                    {
                        return false;
                    }
                    allocated = true;
                    depth += u64::from(bytes);
                }
                Operation::Save { register, offset } if nonvolatile(register) => {
                    if saves.insert(register, (offset, self.setup)).is_some() {
                        return false;
                    }
                }
                Operation::SaveXmm { register, offset } if (6..16).contains(&register) => {
                    if saves.insert(16 + register, (offset, self.setup)).is_some() {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        // All reloads precede the physical release, so every slot has
        // the final frame's RSP as its base. The order can vary, but
        // no intervening operation may clobber a restored register.
        while !saves.is_empty() || r11.is_some() {
            let Some(loc) = ops.next() else { return false };
            let i = &loc.instruction;
            if i.flow != Flow::Next || i.modifier.is_some() {
                return false;
            }
            if i.mnemonic == "lea"
                && matches!(
                    i.operands.as_slice(),
                    [Operand::Register { name: "r11", bits: 64 }, base_mem!("rsp", off, 0)]
                        if Some(*off) == r11
                )
            {
                r11 = None;
                continue;
            }
            let (reg, slot) = match (i.mnemonic, i.operands.as_slice()) {
                (
                    "mov",
                    [
                        dst @ Operand::Register { bits: 64, .. },
                        base_mem!("r11", off, 64),
                    ],
                ) => {
                    let Some(at) = r11.and_then(|bias| bias.checked_add(*off)) else {
                        return false;
                    };
                    (reg_num(*dst).filter(|&r| nonvolatile(r)), at)
                }
                (
                    "mov",
                    [
                        dst @ Operand::Register { bits: 64, .. },
                        base_mem!("rsp", off, 64),
                    ],
                ) => (reg_num(*dst).filter(|&r| nonvolatile(r)), *off),
                (
                    "movaps" | "movapd" | "movdqa" | "movups" | "movdqu" | "vmovaps" | "vmovdqa"
                    | "vmovdqu",
                    [dst, base_mem!("rsp", off, 128)],
                ) => (Frame::xmm(*dst).map(|r| r + 16), *off),
                _ => return false,
            };
            let Some((expected, active)) = reg.and_then(|r| saves.remove(&r)) else {
                return false;
            };
            if u32::try_from(slot) != Ok(expected) || loc.rva < active {
                return false;
            }
        }
        depth == u.stack_bytes
    }

    pub(super) fn relocated(g: &cfg::Graph, u: &UnwindInfo) -> Option<Self> {
        if u.version != 1
            || u.chain.is_some()
            || u.handler_rva.is_some()
            || u.frame_register.is_some()
            || u.stack_bytes == 0
            || !g.unvisited.is_empty()
            || g.exception.is_some()
            || !u.codes.iter().all(|c| {
                matches!(
                    c.op,
                    Operation::Push { .. } | Operation::Allocate { .. } | Operation::Save { .. }
                )
            })
        {
            return None;
        }
        let split = Self::prove(g, u)?;
        let end = g.range.begin_rva.checked_add(u.prologue_size.into())?;
        let setup = &g.blocks[1];
        let prefix = setup.instructions.partition_point(|l| l.rva < end);
        let alias = homes::capture(&setup.instructions.first()?.instruction);
        let extra = usize::from(alias.is_some());
        if let Some(name) = alias
            && (!killed_capture(g, end, integer_view(name, 64)?.0 as u8) || prefix <= 1)
        {
            return None;
        }
        let physical = |l: &cfg::Located| {
            let i = &l.instruction;
            match (i.mnemonic, i.operands.as_slice()) {
                ("push" | "sub", _) => true,
                (
                    "mov",
                    [
                        base_mem!(base, _, 64),
                        src @ Operand::Register { bits: 64, .. },
                    ],
                ) => {
                    (*base == "rsp" || Some(*base) == alias)
                        && reg_num(*src).is_some_and(nonvolatile)
                }
                _ => false,
            }
        };
        if setup.end_rva < end
            || prefix != u.codes.len() + extra
            || g.blocks[0].instructions.iter().any(|l| {
                l.instruction
                    .operands
                    .iter()
                    .any(|op| matches!(op, Operand::Memory { .. }))
            })
            || !setup.instructions[extra..prefix].iter().all(physical)
        {
            return None;
        }
        Some(Self {
            captured: alias.is_some(),
            ..split
        })
    }

    pub fn prove(g: &cfg::Graph, u: &UnwindInfo) -> Option<Self> {
        Self::with_probe(g, u, None)
    }

    pub(super) fn with_probe(
        g: &cfg::Graph,
        u: &UnwindInfo,
        probe: Option<allocate::Probe>,
    ) -> Option<Self> {
        use cfg::{EdgeKind, Resolution};
        let [first, next, ..] = g.blocks.as_slice() else {
            return None;
        };
        let start = g.range.begin_rva;
        let end = start.checked_add(u32::from(u.prologue_size))?;
        let (branch, prior) = first.instructions.split_last()?;
        if let Some(p) = probe {
            let call = next.instructions.last()?;
            if p.call != call.rva
                || call.instruction.flow != Flow::Call
                || p.subtract != next.end_rva
                || p.subtract >= end
                || p.subtract != g.blocks.get(2)?.begin_rva
            {
                return None;
            }
        }
        let i = &branch.instruction;
        if first.begin_rva != start
            || next.begin_rva != first.end_rva
            || first.end_rva >= end
            || i.flow != Flow::Conditional
            || !i.mnemonic.starts_with('j')
            || i.modifier.is_some()
            || !prior.iter().all(|l| {
                l.instruction.flow == Flow::Next
                    && l.instruction.modifier.is_none()
                    && matches!(l.instruction.mnemonic, "test" | "cmp" | "nop" | "endbr64")
            })
            || u.codes
                .iter()
                .any(|c| u32::from(c.end_offset) <= first.end_rva - start)
            || first.edges.len() != 2
        {
            return None;
        }
        let leaf = u32::try_from(i.direct_target()?).ok()?;
        if leaf < end {
            return None;
        }
        for (kind, pc) in [
            (EdgeKind::Taken, leaf),
            (EdgeKind::Fallthrough, next.begin_rva),
        ] {
            if !first.edges.iter().any(|e| {
                e.kind == kind
                    && e.resolution == Resolution::Block
                    && e.from_rva == branch.rva
                    && e.target_rva == Some(i64::from(pc))
            }) {
                return None;
            }
        }
        let dest = &g.blocks[g.blocks.binary_search_by_key(&leaf, |b| b.begin_rva).ok()?];
        let [ret] = dest.instructions.as_slice() else {
            return None;
        };
        if ret.instruction.flow != Flow::Return
            || ret.instruction.mnemonic != "ret"
            || ret.instruction.len != 1
            || !ret.instruction.operands.is_empty()
            || !dest.edges.is_empty()
        {
            return None;
        }
        if g.edges().any(|e| {
            e.resolution == Resolution::Block
                && e.from_rva != branch.rva
                && e.target_rva
                    .is_some_and(|t| (i64::from(start)..i64::from(end)).contains(&t))
                && !(e.kind == EdgeKind::Call && e.target_rva == Some(i64::from(start)))
                && !probe.is_some_and(|p| {
                    e.kind == EdgeKind::Continuation
                        && e.from_rva == p.call
                        && e.target_rva == Some(i64::from(p.subtract))
                })
        }) {
            return None;
        }
        Some(Self {
            captured: false,
            setup: next.begin_rva,
            leaf,
        })
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_frame.rs"]
mod tests;
