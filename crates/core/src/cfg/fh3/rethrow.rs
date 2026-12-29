//! FH3 group placement preserves the original IP comparisons and appends
//! relocated thresholds. Only terminal rethrows permit owner-only emission.
//! A returning catch must rebind its resume PC into the same moved group.
use super::*;

// The descriptor is only a lookup hint. A caller must still recover the
// parent's full placement proof and find this exact row in rethrow_sources.
impl Analyzer<'_> {
    pub fn fh3_catch_candidate(&self, entry: u32) -> Option<RuntimeFunction> {
        let row = self.map.lookup(entry)?;
        let u = row.unwind.as_ref()?;
        if row.range.begin_rva != entry
            || !u.termination_handler
            || !u.exception_handler
            || u.chain.is_some()
            || u.version != 1
            || u.frame_register.is_some()
            || !self
                .pe
                .code(entry, row.range.end_rva)
                .ok()?
                .starts_with(&[0x48, 0x89, 0x54, 0x24, 0x10])
        {
            return None;
        }
        let descriptor = |r: RuntimeFunction| {
            let n = crate::unwind::trailer_offset(self.pe.readonly_data(r.unwind_rva, 4)?[2]);
            Some(word(&self.pe.readonly_data(r.unwind_rva, n + 8)?[n..], 1))
        };
        let info = descriptor(row.range)?;
        let data = self.pe.readonly_data(info, 40)?;
        if word(data, 0) != 0x19930522 || word(data, 3) == 0 || word(data, 5) == 0 {
            return None;
        }
        let first = word(self.pe.readonly_data(word(data, 6), 8)?, 0);
        let parent = self.map.lookup(first)?;
        (parent.range.begin_rva == first
            && parent.range.end_rva <= entry
            && descriptor(parent.range)? == info
            && parent.unwind.as_ref()?.handler_rva == u.handler_rva)
            .then_some(parent.range)
    }
}

pub(super) struct Record {
    pub(super) row: RuntimeFunction,
    pub(super) unwind: Vec<u8>,
    pub(super) region: [u8; 20],
    pub(super) handler: [u8; 20],
    pub(super) resume_load: Option<u32>,
    pub(super) last_call: Option<u32>,
}

impl CleanupMap {
    /// Single-handler convenience for the aligned-owner verifier. For a
    /// complete group, query each catch separately with catch_continuation.
    pub fn group_continuation(&self) -> Option<u32> {
        let pcs = &self.rethrow.as_ref()?.resumes;
        if pcs.len() == 1 {
            pcs.values().next().copied()
        } else {
            None
        }
    }
    /// Frame-based catches use a common placement even if every exit
    /// rethrows. This keeps the owner and all catch entry results identical.
    pub fn frame_catch_group(&self) -> bool {
        self.rethrow.is_some() && self.prefix[3] & 15 == 5
    }
    pub fn has_returning_catches(&self) -> bool {
        self.rethrow.as_ref().is_some_and(|p| !p.resumes.is_empty())
    }
    pub fn catch_continuation(&self, entry: u32) -> Option<u32> {
        self.rethrow.as_ref()?.resumes.get(&entry).copied()
    }
    /// The catch derives RBX from the establisher. Placement must prove
    /// the same 64-byte alignment and restore sequence in the owner.
    pub fn requires_aligned_owner(&self) -> bool {
        self.rethrow.as_ref().is_some_and(|p| p.aligned)
    }
    /// The owner must prove separate outgoing space at each call. Only
    /// such frames can keep fixed locals at the bottom of the allocation.
    pub fn requires_scoped_calls(&self) -> bool {
        self.rethrow.as_ref().is_some_and(|p| p.scoped_calls)
    }
    pub fn rethrow_sources(&self) -> Option<Vec<RuntimeFunction>> {
        if self.has_returning_catches() {
            return None;
        }
        self.group_sources()
    }
    pub fn group_sources(&self) -> Option<Vec<RuntimeFunction>> {
        let p = self.rethrow.as_ref()?;
        Some(
            std::iter::once(p.owner)
                .chain(p.records.iter().map(|r| r.row))
                .collect(),
        )
    }

    /// Build a single FH3 scope for a relocated owner and every terminal
    /// or returning catch. Keep source thresholds for pinned actions. Preserve ordering
    /// and PC+1 comparisons so inherited catch entry states are unchanged.
    pub fn relocate_rethrows(
        &self,
        starts: &[u32],
        base: u32,
    ) -> Result<(Vec<RuntimeFunction>, Vec<u8>)> {
        ensure!(
            !self.has_returning_catches(),
            "returning catch requires grouped code"
        );
        self.relocate_group(starts, base)
    }
    /// Place the table and runtime records for all emitted group members.
    /// Returning groups also require the emitter to rebind the catch LEA.
    pub fn relocate_group(
        &self,
        starts: &[u32],
        base: u32,
    ) -> Result<(Vec<RuntimeFunction>, Vec<u8>)> {
        let p = self.rethrow.as_ref().context("missing rethrow proof")?;
        let rows = self.group_sources().context("missing FH3 rows")?;
        ensure!(
            rows.len() == starts.len()
                && rows.len() > 1
                && base.is_multiple_of(4)
                && p.records.len() == p.children.len()
                && self.ips.len() <= 8192 * 8,
            "invalid FH3 bundle"
        );
        let mut end = p.image_size;
        let mut runtime = Vec::new();
        for (row, &start) in rows.iter().zip(starts) {
            ensure!(
                start >= end && start % 16 == row.begin_rva % 16,
                "invalid FH3 member placement"
            );
            end = start
                .checked_add(row.end_rva - row.begin_rva)
                .context("FH3 member overflow")?;
            runtime.push(RuntimeFunction {
                begin_rva: start,
                end_rva: end,
                unwind_rva: base,
            });
        }
        ensure!(end <= base, "overlapping FH3 records");
        let rva = |len: usize| {
            base.checked_add(u32::try_from(len).ok()?)
                .filter(|&v| v <= i32::MAX as u32)
        };
        let mut out = self.prefix.clone();
        let off = out.len();
        let info = rva(off).context("FH3 descriptor overflow")?;
        out[off - 4..].copy_from_slice(&info.to_le_bytes());
        out.extend(self.info);
        let map = rva(out.len()).context("FH3 IP overflow")?;
        out.extend(&self.ips);
        let mut index = 0;
        for pair in self.ips.as_chunks::<8>().0 {
            let pc = word(pair, 0);
            while index + 1 < rows.len() && rows[index + 1].begin_rva <= pc {
                index += 1;
            }
            let row = rows[index];
            ensure!(
                (row.begin_rva..row.end_rva).contains(&pc)
                    || (index == 0
                        && pc == row.end_rva
                        && word(pair, 1) == u32::MAX
                        && runtime[0].end_rva < starts[1]),
                "unowned FH3 threshold"
            );
            out.extend((starts[index] + (pc - row.begin_rva)).to_le_bytes());
            out.extend(&pair[4..]);
        }
        let table = rva(out.len()).context("FH3 try overflow")?;
        out[off + 16..off + 20].copy_from_slice(&table.to_le_bytes());
        out[off + 20..off + 24].copy_from_slice(&(self.ips.len() as u32 / 4).to_le_bytes());
        out[off + 24..off + 28].copy_from_slice(&map.to_le_bytes());
        // The runtime table and PC thresholds follow code order. The try
        // table must instead retain the compiler's original nesting order.
        let mut handlers = Vec::new();
        let tries = word(&self.info, 3) as usize;
        // Each try owns one contiguous list of handlers in source order.
        let first_handler = out.len() + 20 * tries;
        let mut remaining = 0;
        let mut regions = 0;
        for &pc in &p.children {
            let i = p
                .records
                .binary_search_by_key(&pc, |r| r.row.begin_rva)
                .map_err(|_| anyhow::anyhow!("missing FH3 handler"))?;
            let r = &p.records[i];
            ensure!(word(&r.handler, 3) == pc, "inconsistent FH3 handler");
            if remaining == 0 {
                ensure!(
                    regions < tries && word(&r.region, 3) > 0,
                    "invalid FH3 region"
                );
                let at =
                    rva(first_handler + 20 * handlers.len()).context("FH3 handler overflow")?;
                out.extend(&r.region[..16]);
                out.extend(at.to_le_bytes());
                remaining = word(&r.region, 3);
                regions += 1;
            }
            remaining -= 1;
            handlers.push((&r.handler, starts[i + 1]));
        }
        ensure!(
            remaining == 0 && regions == tries,
            "incomplete FH3 handler list"
        );
        for (handler, start) in handlers {
            out.extend(&handler[..12]);
            out.extend(start.to_le_bytes());
            out.extend(&handler[16..]);
        }
        for (r, row) in p.records.iter().zip(&mut runtime[1..]) {
            row.unwind_rva = rva(out.len()).context("FH3 unwind overflow")?;
            out.extend(&r.unwind[..r.unwind.len() - 4]);
            out.extend(info.to_le_bytes());
        }
        rva(out.len()).context("FH3 bundle overflow")?;
        Ok((runtime, out))
    }
}

pub(super) struct Proof {
    owner: RuntimeFunction,
    records: Vec<Record>,
    children: Vec<u32>,
    aligned: bool,
    scoped_calls: bool,
    resumes: BTreeMap<u32, u32>,
    owner_len: usize,
    image_size: u32,
}

impl Proof {
    pub(super) fn owner_table<'a>(&self, destination: u32, ips: &'a [u8]) -> Result<&'a [u8]> {
        ensure!(
            self.resumes.is_empty() && destination >= self.image_size,
            "overlapping FH3 placement"
        );
        ips.get(..self.owner_len)
            .context("invalid FH3 owner prefix")
    }
}

impl CleanupMap {
    /// The only supported multi-contribution placement is independently
    /// certified during parsing. A caller-provided scope map cannot opt in.
    pub fn permits_rethrow(&self, entry: u32, destination: u32, scopes: &ScopeMap) -> bool {
        !self.has_returning_catches() && self.permits_group(entry, destination, scopes)
    }

    pub fn permits_group(&self, entry: u32, destination: u32, scopes: &ScopeMap) -> bool {
        let Some(proof) = &self.rethrow else {
            return false;
        };
        self.start == entry
            && destination >= proof.image_size
            && scopes.continuations
                == proof
                    .resumes
                    .values()
                    .copied()
                    .filter(|&pc| pc < proof.owner.end_rva)
                    .collect()
            && scopes.regions.len() == word(&self.info, 3) as usize
            && (if proof.children.len() == scopes.regions.len() {
                scopes.regions.iter().all(|t| t.handlers.len() == 1)
            } else {
                scopes.regions.len() == 1
                    && scopes.regions[0].handlers.len() == proof.children.len()
            })
            && scopes
                .regions
                .iter()
                .flat_map(|t| &t.handlers)
                .zip(&proof.children)
                .all(|(catch, &pc)| {
                    catch.funclet == pc
                        && catch.continuations.iter().eq(proof.resumes.get(&pc))
                        && catch.from_funclet_return == proof.resumes.contains_key(&pc)
                        && scopes.contributions.contains_key(&pc)
                })
            && scopes.contributions.len() == 1 + proof.children.len()
            && scopes
                .contributions
                .get(&entry)
                .is_some_and(|c| c.len() * 8 == proof.owner_len)
    }
}

// Check the entire entry sequence against the catch's own unwind row.
// RDX carries the establisher, not the catch's current RSP.
fn frame_prefix(
    u: &UnwindInfo,
    base: u32,
    code: &[u8],
    terminal: bool,
) -> Result<(usize, Vec<u8>)> {
    let n = u
        .codes
        .iter()
        .take_while(|c| matches!(c.op, Operation::SaveXmm { .. }))
        .count();
    let (vectors, rest) = u.codes.split_at(n);
    let (alloc, pushes) = rest.split_first().context("missing catch allocation")?;
    let Operation::Allocate { bytes } = alloc.op else {
        anyhow::bail!("expected catch allocation")
    };
    ensure!(
        ((32..=120).contains(&bytes)
            || (!terminal && !vectors.is_empty() && bytes >= 128 && i32::try_from(bytes).is_ok()))
            && !pushes.is_empty()
            && pushes.len() <= 8
            && u.stack_bytes % 16 == 8,
        "invalid catch depth"
    );
    let mut enter = vec![0x48, 0x89, 0x54, 0x24, 0x10];
    let (allocation, mut leave) = if bytes <= 127 {
        (
            vec![0x48, 0x83, 0xec, bytes as u8],
            vec![0x48, 0x83, 0xc4, bytes as u8],
        )
    } else {
        let adjust = |op| {
            let mut v = vec![0x48, 0x81, op];
            v.extend(bytes.to_le_bytes());
            v
        };
        (adjust(0xec), adjust(0xc4))
    };
    let mut seen = BTreeSet::new();
    for c in pushes.iter().rev() {
        let Operation::Push { register: r } = c.op else {
            anyhow::bail!("unsupported catch save")
        };
        ensure!(
            matches!(r, 3 | 5 | 6 | 7 | 12..=15) && seen.insert(r),
            "invalid catch save"
        );
        if r >= 8 {
            enter.push(0x41);
        }
        enter.push(0x50 + (r & 7));
        ensure!(
            usize::from(c.end_offset) == enter.len(),
            "catch save offset"
        );
    }
    for c in pushes {
        if let Operation::Push { register: r } = c.op {
            if r >= 8 {
                leave.push(0x41);
            }
            leave.push(0x58 + (r & 7));
        }
    }
    leave.push(0xc3);
    enter.extend(allocation);
    ensure!(
        usize::from(alloc.end_offset) == enter.len() && seen.contains(&5),
        "catch prologue mismatch"
    );
    if base <= 127 {
        enter.extend([0x48, 0x8d, 0x6a, base as u8]);
    } else {
        enter.extend([0x48, 0x8d, 0xaa]);
        enter.extend(base.to_le_bytes());
    }
    let mut slots = BTreeSet::new();
    for c in vectors.iter().rev() {
        let Operation::SaveXmm { register, offset } = c.op else {
            anyhow::bail!("invalid vector unwind")
        };
        ensure!(
            (6..=15).contains(&register)
                && seen.insert(register + 16)
                && offset >= 32
                && offset.is_multiple_of(16)
                && offset <= bytes - 16
                && slots.insert(offset),
            "invalid vector save slot"
        );
        let end = usize::from(c.end_offset);
        let inst = x64::decode_typed(
            code.get(enter.len()..end).context("missing vector save")?,
            0,
        )?;
        ensure!(
            inst.len as usize + enter.len() == end
                && inst.modifier.is_none()
                && matches!(inst.mnemonic, "movaps" | "movdqa")
                && matches!(inst.operands.as_slice(),[x64::Operand::Memory{base:Some("rsp"),index:None,address_bits:64,segment:None,bits:128,displacement,..},x64::Operand::Register{name,bits:128}]
             if *displacement==offset as i32 && name.strip_prefix("xmm").and_then(|n|n.parse::<u8>().ok())==Some(register)),
            "invalid vector save"
        );
        enter.extend(&code[enter.len()..end]);
    }
    ensure!(
        code.starts_with(&enter) && usize::from(u.prologue_size) == enter.len(),
        "catch base mismatch"
    );
    Ok((enter.len(), leave))
}
pub(super) fn return_frame(u: &UnwindInfo, base: u32, code: &[u8]) -> Result<u32> {
    let (start, leave) = frame_prefix(u, base, code, false)?;
    let body = code[start..]
        .strip_suffix(leave.as_slice())
        .context("catch frame mismatch")?;
    ensure!(
        body.len() >= 7 && body[body.len() - 7..].starts_with(&[0x48, 0x8d, 0x05]),
        "missing catch continuation load"
    );
    Ok(u32::try_from(start + body.len() - 7)?)
}

impl Analyzer<'_> {
    // A catch-all can leave by a noncontinuable rethrow. A trap alone
    // is insufficient. Follow the two zero arguments to the runtime.
    pub(super) fn frame_rethrow(
        &self,
        g: &Graph,
        owner: &UnwindInfo,
        child: &UnwindInfo,
        slot: u32,
    ) -> Result<()> {
        use x64::Operand::*;
        let pc = g.range.begin_rva;
        self.unpatched_fh3(pc, g.range.end_rva)?;
        let code = self
            .pe
            .rx_bytes(pc, g.range.end_rva)
            .context("mutable rethrow body")?;
        let (start, _) = frame_prefix(child, owner.frame_offset, code, true)?;
        // Some assemblers keep a two-byte jump to the immediately
        // following trap. It is not a branch to another scope.
        let jump = code.ends_with(&[0xeb, 0, 0xcc]);
        let stop = code
            .len()
            .checked_sub(if jump { 12 } else { 10 })
            .context("short rethrow body")?;
        ensure!(
            g.issues.is_empty()
                && stop >= start
                && code[stop..].starts_with(&[0x31, 0xc9, 0x31, 0xd2, 0xe8])
                && code.ends_with(&[0xcc]),
            "unverified rethrow suffix"
        );
        let target = cookie::relative(pc, code, stop + 9)?;
        if let Ok((crt, name)) = self.fh3_thunk(target) {
            let (dll, handler) = self.fh3_thunk(owner.handler_rva.context("missing handler")?)?;
            ensure!(
                name == "_CxxThrowException"
                    && handler == "__CxxFrameHandler3"
                    && crt.eq_ignore_ascii_case(dll),
                "wrong rethrow import"
            );
        } else {
            self.local_rethrow(target)?;
        }
        let mut cursor = start;
        let mut pointers = BTreeSet::new();
        let mut zero = false;
        let mut tail = 0;
        for loc in g.instructions().filter(|l| l.rva >= pc + start as u32) {
            let i = &loc.instruction;
            ensure!(
                loc.rva - pc == cursor as u32 && i.modifier.is_none(),
                "invalid rethrow step"
            );
            if cursor >= stop {
                ensure!(
                    matches!(
                        (cursor - stop, i.len, i.flow),
                        (0 | 2, 2, Flow::Next) | (4, 5, Flow::Call)
                    ) || (cursor + 1 == code.len() && i.len == 1 && i.flow == Flow::Trap)
                        || (jump && cursor == stop + 9 && i.len == 2 && i.flow == Flow::Jump),
                    "invalid rethrow boundary"
                );
                tail += 1;
            } else if i.flow == Flow::Call {
                let dest = u32::try_from(i.direct_target().context("indirect cleanup")?)?;
                ensure!(
                    self.map
                        .lookup(dest)
                        .is_some_and(|r| r.range.begin_rva == dest && r.unwind.is_some())
                        || self.fh3_thunk(dest).is_ok(),
                    "unknown cleanup"
                );
                pointers.clear();
                zero = false;
            } else {
                ensure!(i.flow == Flow::Next, "branched rethrow");
                let local = |d: i32| {
                    let s = i64::from(owner.frame_offset) + i64::from(d);
                    s >= 32 && s + 8 <= i64::from(slot)
                };
                match (i.mnemonic, i.operands.as_slice()) {
                    (
                        "mov" | "cmove",
                        [
                            Register {
                                name: dst @ ("rax" | "rdx" | "rcx"),
                                bits: 64,
                            },
                            Memory {
                                base: Some("rbp"),
                                index: None,
                                segment: None,
                                address_bits: 64,
                                displacement,
                                bits: 64,
                                ..
                            },
                        ],
                    ) if local(*displacement)
                        && (i.mnemonic == "mov" || pointers.contains(dst)) =>
                    {
                        pointers.insert(*dst);
                    }
                    (
                        "add",
                        [
                            Register {
                                name: "rdx",
                                bits: 64,
                            },
                            Immediate {
                                encoded_bits: 8,
                                sign_extended: true,
                                ..
                            },
                        ],
                    ) if pointers.contains("rdx") => {
                        pointers.remove("rdx");
                    }
                    (
                        "lea",
                        [
                            Register {
                                name: "rdx",
                                bits: 64,
                            },
                            Memory {
                                base: Some("rbp"),
                                index: None,
                                segment: None,
                                address_bits: 64,
                                displacement,
                                ..
                            },
                        ],
                    ) if local(*displacement) => {
                        pointers.remove("rdx");
                    }
                    (
                        "cmp" | "mov",
                        [
                            Memory {
                                base: Some(base),
                                index: None,
                                segment: None,
                                address_bits: 64,
                                bits: 64,
                                ..
                            },
                            Register { name, bits: 64 },
                        ],
                    ) if pointers.contains(base) && pointers.contains(name) => {}
                    (
                        "cmove",
                        [
                            Register {
                                name: dst,
                                bits: 64,
                            },
                            Register {
                                name: src,
                                bits: 64,
                            },
                        ],
                    ) if pointers.contains(dst) && pointers.contains(src) => {}
                    (
                        "xorps" | "pxor",
                        [
                            Register {
                                name: "xmm0",
                                bits: 128,
                            },
                            Register {
                                name: "xmm0",
                                bits: 128,
                            },
                        ],
                    ) => zero = true,
                    (
                        "movups" | "movdqu",
                        [
                            Memory {
                                base: Some(base),
                                index: None,
                                segment: None,
                                address_bits: 64,
                                bits: 128,
                                ..
                            },
                            Register {
                                name: "xmm0",
                                bits: 128,
                            },
                        ],
                    ) if zero && pointers.contains(base) => {}
                    _ => anyhow::bail!("unverified frame rethrow instruction: {}", i.mnemonic),
                }
            }
            cursor += usize::from(i.len);
        }
        ensure!(
            cursor == code.len() && tail == 4 + usize::from(jump),
            "incomplete frame rethrow"
        );
        Ok(())
    }
}

// Only a straight-line body can reach the checked restoration sequence.
// The catch can use caller-local data and its own outgoing arguments, but
// cannot replace a saved register, the state slot or either return address.
pub(super) fn return_body(
    g: &Graph,
    owner: &UnwindInfo,
    catch: &UnwindInfo,
    slot: u32,
) -> Result<(bool, bool)> {
    use x64::Operand::*;
    let allocation = |u: &UnwindInfo| {
        u.codes
            .iter()
            .find_map(|c| match c.op {
                Operation::Allocate { bytes } => Some(i64::from(bytes)),
                _ => None,
            })
            .context("missing FH3 allocation")
    };
    let parent_bytes = allocation(owner)?;
    let local_bytes = allocation(catch)?;
    let begin = g.range.begin_rva + u32::from(catch.prologue_size);
    let mut epilogue = false;
    let mut body = g.instructions().filter(|l| l.rva >= begin).peekable();
    let aligned = body.peek().is_some_and(|l| l.instruction.mnemonic == "and");
    if aligned {
        let mask = &body.next().context("missing catch alignment")?.instruction;
        let copy = &body
            .next()
            .context("missing aligned catch base")?
            .instruction;
        ensure!(
            owner.stack_bytes % 16 == 8
                && catch
                    .codes
                    .iter()
                    .any(|c| matches!(c.op, Operation::Push { register: 3 }))
                && mask.modifier.is_none()
                && copy.modifier.is_none()
                && matches!(
                    mask.operands.as_slice(),
                    [
                        Register {
                            name: "rdx",
                            bits: 64
                        },
                        Immediate {
                            raw: 192,
                            encoded_bits: 8,
                            sign_extended: true
                        }
                    ]
                )
                && copy.mnemonic == "mov"
                && matches!(
                    copy.operands.as_slice(),
                    [
                        Register {
                            name: "rbx",
                            bits: 64
                        },
                        Register {
                            name: "rdx",
                            bits: 64
                        }
                    ]
                ),
            "invalid aligned catch base"
        );
    }
    // A straight-line funclet may subtract a temporary outgoing area
    // after its prologue. Require exactly one call and its immediate,
    // matching release before accepting any low parent-local offsets.
    let scoped = g.instructions().any(|l| {
        l.rva >= begin
            && l.instruction.mnemonic == "sub"
            && matches!(
                l.instruction.operands.first(),
                Some(Register { name: "rsp", .. })
            )
    });
    // The unwind codes are in reverse prologue order. Each saved
    // vector must be loaded once from that exact slot before the resume
    // LEA. Do not allow other local accesses or calls in this profile.
    let mut restores = catch
        .codes
        .iter()
        .take_while(|c| matches!(c.op, Operation::SaveXmm { .. }))
        .peekable();
    let vectors = restores.peek().is_some();
    ensure!(
        !vectors || !(aligned || scoped),
        "dynamic vector catch frame"
    );
    let mut restoring = false;
    let mut outgoing = None;
    let mut called = false;
    for l in body {
        let i = &l.instruction;
        if vectors && !epilogue {
            if matches!(i.mnemonic, "movaps" | "movdqa") {
                let saved = restores.next().context("unexpected catch vector reload")?;
                let Operation::SaveXmm { register, offset } = saved.op else {
                    anyhow::bail!("invalid catch restore")
                };
                ensure!(
                    i.modifier.is_none()
                        && i.flow == Flow::Next
                        && matches!(i.operands.as_slice(),[Register{name,bits:128},Memory{base:Some("rsp"),index:None,address_bits:64,segment:None,bits:128,displacement,..}]
                    if *displacement==offset as i32 && name.strip_prefix("xmm").and_then(|n|n.parse::<u8>().ok())==Some(register)),
                    "incorrect catch vector reload"
                );
                restoring = true;
                continue;
            }
            if restoring {
                ensure!(
                    restores.peek().is_none() && matches!(i.mnemonic, "lea" | "add"),
                    "interrupted vector restore"
                );
            }
            ensure!(
                i.flow == Flow::Next
                    && !i.operands.iter().any(|op| matches!(
                        op,
                        Memory {
                            base: Some("rsp"),
                            ..
                        }
                    )),
                "unverified vector catch access"
            );
        }
        if scoped && !epilogue {
            ensure!(i.modifier.is_none(), "modified scoped catch");
            if let [
                Register {
                    name: "rsp",
                    bits: 64,
                },
                Immediate {
                    raw,
                    encoded_bits: 8,
                    sign_extended: true,
                },
            ] = i.operands.as_slice()
            {
                if i.mnemonic == "sub" {
                    ensure!(
                        !called
                            && outgoing.is_none()
                            && (32..=112).contains(raw)
                            && raw.is_multiple_of(16),
                        "invalid catch call area"
                    );
                    outgoing = Some(*raw as i64);
                    continue;
                }
                if i.mnemonic == "add" && outgoing.is_some() {
                    ensure!(
                        called && outgoing.take() == Some(*raw as i64),
                        "unbalanced catch call area"
                    );
                    continue;
                }
            }
            ensure!(!called || outgoing.is_none(), "missing catch call release");
            if i.flow == Flow::Call {
                ensure!(
                    outgoing.is_some() && !called && i.direct_target().is_some(),
                    "unscoped catch call"
                );
                called = true;
            }
        }
        if i.mnemonic == "add" && matches!(i.operands.first(), Some(Register { name: "rsp", .. })) {
            ensure!(!epilogue, "multiple catch releases");
            epilogue = true;
            continue;
        }
        if epilogue {
            ensure!(
                matches!(i.mnemonic, "pop" | "ret"),
                "unexpected catch release"
            );
            continue;
        }
        ensure!(
            i.modifier.is_none()
                && (matches!(
                    i.mnemonic,
                    "mov" | "lea" | "movsxd" | "add" | "call" | "nop"
                ) || (i.mnemonic == "xor"
                    && matches!(i.operands.as_slice(),[Register{name:"ecx"|"edx",bits:32},other] if &i.operands[0]==other))),
            "unsupported returning catch operation"
        );
        if i.flow == Flow::Call || i.mnemonic == "nop" {
            continue;
        }
        if let Some(Register { name, bits }) = i.operands.first() {
            ensure!(
                x64::integer_view(name, *bits)
                    .is_some_and(|(r, _)| matches!(r, 0 | 1 | 2 | 8 | 9 | 10 | 11)),
                "nonvolatile catch destination"
            );
        }
        for op in &i.operands {
            if let Memory {
                base,
                index,
                address_bits,
                segment,
                displacement,
                bits,
                ..
            } = op
            {
                ensure!(
                    *address_bits == 64 && segment.is_none() && index.is_none(),
                    "indexed catch access"
                );
                let off = i64::from(*displacement);
                let width = if i.mnemonic == "lea" {
                    1
                } else {
                    i64::from(*bits / 8)
                };
                let ok = match base {
                    // The fixed frame is 16-aligned. Rounding down can
                    // subtract 0, 16, 32 or 48 bytes. Keep the whole interval
                    // inside parent locals, away from the saved frame link
                    // immediately below the state slot.
                    Some("rbx") if aligned && scoped => {
                        off >= 0 && off + width <= i64::from(slot) - 8
                    }
                    Some("rbx") if aligned => off >= 32 + 48 && off + width <= i64::from(slot) - 8,
                    Some("rbp") if aligned => false,
                    Some("rsp") if scoped => {
                        outgoing.is_some_and(|n| off >= 32 && off + width <= n)
                    }
                    Some("rsp") => off >= 32 && off + width <= local_bytes,
                    Some("rbp") => {
                        let start = i64::from(owner.frame_offset) + off;
                        start >= if scoped { 0 } else { 32 }
                            && start + width <= parent_bytes
                            && (start + width <= i64::from(slot) || start >= i64::from(slot) + 8)
                    }
                    Some("rip") => i.mnemonic == "lea",
                    Some("rax" | "rcx" | "rdx") if !aligned => {
                        !matches!(i.operands.first(), Some(Memory { .. }))
                    }
                    _ => false,
                };
                ensure!(ok, "unowned catch access");
            }
        }
    }
    ensure!(
        epilogue && restores.next().is_none(),
        "missing catch epilogue"
    );
    ensure!(
        !scoped || (called && outgoing.is_none()),
        "incomplete catch call area"
    );
    Ok((aligned, scoped))
}

pub(super) fn return_proof(
    row: RuntimeFunction,
    scopes: &ScopeMap,
    actions: &[u8],
    records: Vec<Record>,
    aligned: bool,
    scoped_calls: bool,
    image_size: u32,
) -> Result<Proof> {
    let owner = &scopes.contributions[&row.begin_rva];
    let mut resumes = BTreeMap::new();
    let mut children = Vec::new();
    let pairs = actions.as_chunks::<8>().0;
    let siblings = records.len() > 1 && scopes.regions.len() == 1;
    ensure!(
        !records.is_empty()
            && records.len()
                == scopes
                    .regions
                    .iter()
                    .map(|t| t.handlers.len())
                    .sum::<usize>()
            && owner.get(&row.begin_rva) == Some(&None),
        "invalid returning FH3 owner"
    );
    let terminal = scopes.continuations.is_empty();
    let mut previous = None;
    let mut nested = BTreeSet::new();
    let handlers = scopes
        .regions
        .iter()
        .flat_map(|t| t.handlers.iter().map(move |h| (t, h)));
    for (record, (region, catch)) in records.iter().zip(handlers) {
        let child = record.row;
        let states = &scopes.contributions[&child.begin_rva];
        if siblings {
            // Disjoint alternatives for one try share its single catch
            // state. Each one returns directly into the owner.
            ensure!(
                states.len() == 1
                    && region.catch_last == region.last + 1
                    && matches!(catch.continuations.as_slice(), [pc] if *pc<row.end_rva),
                "invalid sibling FH3 continuation"
            );
        }
        if terminal {
            let state = region.catch_last;
            ensure!(
                catch.funclet == child.begin_rva
                    && catch.continuations.is_empty()
                    && record.resume_load.is_none()
                    && !catch.from_funclet_return
                    && previous.is_none_or(|hi| region.first > hi)
                    && region.last + 1 == state
                    && pairs[state as usize][..4] == pairs[region.first as usize][..4]
                    && word(&pairs[state as usize], 1) == 0
                    && !owner.values().any(|s| *s == Some(state))
                    && owner
                        .values()
                        .any(|s| s.is_some_and(|s| (region.first..=region.last).contains(&s)))
                    && states.len() == 1
                    && states.get(&child.begin_rva) == Some(&Some(state))
                    && pairs
                        .iter()
                        .all(|pair| !(child.begin_rva..child.end_rva).contains(&word(pair, 1))),
                "invalid terminal catch state"
            );
            previous = Some(state);
            children.push(child.begin_rva);
            continue;
        }
        let [pc] = catch.continuations.as_slice() else {
            anyhow::bail!("missing FH3 continuation")
        };
        ensure!(
            catch.funclet == child.begin_rva
                && !owner.values().any(|s| *s == Some(region.catch_last))
                && pairs
                    .iter()
                    .all(|pair| !(child.begin_rva..child.end_rva).contains(&word(pair, 1))),
            "invalid returning FH3 states"
        );
        let active = |s: &Option<u32>| s.is_some_and(|v| (region.first..=region.last).contains(&v));
        if states.len() == 1 {
            ensure!(
                states.get(&child.begin_rva) == Some(&Some(region.catch_last)),
                "invalid catch state"
            );
        } else {
            // An outlined try can rethrow into a second catch. Require
            // entry, one protected call interval, and restoration at the
            // exact LEA that starts this catch's checked epilogue.
            let load = record.resume_load.context("missing parent load")?;
            let base = region.last + 1;
            let inner = base + 1;
            let call = record.last_call.context("missing nested call")?;
            ensure!(
                states.len() == 3
                    && region.catch_last == inner + 1
                    && states.get(&child.begin_rva) == Some(&Some(base))
                    && states
                        .iter()
                        .nth(1)
                        .is_some_and(|(&ip, &state)| ip <= call && state == Some(inner))
                    && call < load
                    && states.last_key_value() == Some((&load, &Some(base)))
                    && *pc < row.end_rva
                    && nested.insert(load),
                "invalid nested FH3 states"
            );
        }
        if *pc < row.end_rva {
            ensure!(owner.values().any(active), "inactive FH3 try");
            if records.len() > 1 {
                // The catch unwinds to the same enclosing state as the
                // try. A containing try can follow it in table order,
                // but partially overlapping siblings cannot.
                let catch_state = &pairs[(region.last + 1) as usize];
                ensure!(
                    (if siblings {
                        // Outlined blocks can follow the common resume PC.
                        // Check the effective state there, independent of
                        // address order, and require every sibling to agree.
                        resumes.values().all(|prior| prior == pc)
                            && owner.range(..=*pc).next_back().is_some_and(|(_, state)| {
                                state.is_none()
                                    || *state == Some(word(&pairs[region.first as usize], 0))
                            })
                    } else {
                        owner
                            .iter()
                            .filter(|(_, s)| active(s))
                            .all(|(&ip, _)| ip < *pc)
                    }) && word(catch_state, 0) == word(&pairs[region.first as usize], 0)
                        && word(catch_state, 1) == 0
                        && (states.len() > 1 || region.catch_last == region.last + 1)
                        && !owner.values().any(|s| s
                            .is_some_and(|v| (region.last + 1..=region.catch_last).contains(&v))),
                    "invalid FH3 owner transition"
                );
                let prior = if siblings { 0 } else { children.len() };
                for earlier in &scopes.regions[..prior] {
                    ensure!(
                        earlier.catch_last < region.first
                            || (region.first < earlier.first && earlier.catch_last <= region.last),
                        "overlapping FH3 try states"
                    );
                }
            }
        } else {
            let parent = records
                .iter()
                .position(|r| r.resume_load == Some(*pc))
                .context("invalid nested catch PC")?;
            let outer = &scopes.regions[parent];
            let base = outer.last + 1;
            ensure!(
                nested.remove(pc)
                    && region.first == base + 1
                    && region.last == region.first
                    && region.catch_last == region.last + 1
                    && region.catch_last == outer.catch_last
                    && !owner.values().any(active)
                    && [region.first, region.catch_last].iter().all(|&s| word(
                        &pairs[s as usize],
                        0
                    ) == base
                        && word(&pairs[s as usize], 1) == 0),
                "invalid nested FH3 return"
            );
        }
        children.push(child.begin_rva);
        resumes.insert(child.begin_rva, *pc);
    }
    ensure!(nested.is_empty(), "missing nested FH3 return");
    let mut records = records;
    records.sort_by_key(|r| r.row.begin_rva);
    ensure!(
        records
            .windows(2)
            .all(|w| w[0].row.end_rva <= w[1].row.begin_rva),
        "overlapping FH3 catches"
    );
    Ok(Proof {
        children,
        owner: row,
        records,
        aligned,
        scoped_calls,
        resumes,
        owner_len: owner.len() * 8,
        image_size,
    })
}

// MOV/LEA of one Win64 argument or cursor from the original establisher. Only
// recognize RBP-relative memory operands without index, segment or scale.
fn argument(code: &[u8], reg: u8, stack: u64) -> Result<Option<usize>> {
    let (rex, field) = match reg {
        8 => (0x4c, 0x45),
        2 => (0x48, 0x55),
        1 => (0x48, 0x4d),
        3 | 6 | 7 => (0x48, 0x45 + reg * 8),
        _ => return Ok(None),
    };
    let (len, disp) = match code {
        [r, 0x8b | 0x8d, m, d, ..] if *r == rex && *m == field && *d < 128 => (4, u32::from(*d)),
        [r, 0x8b | 0x8d, m, a, b, c, d, ..] if *r == rex && *m == field + 0x40 => {
            (7, u32::from_le_bytes([*a, *b, *c, *d]))
        }
        _ => return Ok(None),
    };
    let offset = u64::from(disp);
    ensure!(
        offset >= 32 && (offset + 8 <= stack || (offset >= stack + 8 && offset + 8 <= stack + 40)),
        "invalid FH3 rethrow argument"
    );
    Ok(Some(len))
}

// A pinned destructor loop has two exits from the iterator comparison,
// both to the same terminal rethrow. All its loads use the establisher,
// the only call is direct, and there are no body stores or stack changes.
fn destructor_loop(code: &[u8], unwind: &[u8], stack: u64) -> Result<usize> {
    let saves: &[u8] = if code.starts_with(&[0x48, 0x89, 0x54, 0x24, 0x10, 0x53, 0x55, 0x56, 0x57])
    {
        &[3, 5, 6, 7]
    } else {
        ensure!(
            code.starts_with(&[0x48, 0x89, 0x54, 0x24, 0x10, 0x53, 0x55, 0x57]),
            "invalid FH3 loop saves"
        );
        &[3, 5, 7]
    };
    let end = 9 + saves.len();
    let bytes = *code.get(end - 1).context("short FH3 loop frame")?;
    ensure!(
        (32..=120).contains(&bytes)
            && bytes.is_multiple_of(8)
            && (usize::from(bytes) + saves.len() * 8) % 16 == 8
            && code[end - 4..].starts_with(&[0x48, 0x83, 0xec, bytes, 0x48, 0x8b, 0xea]),
        "invalid FH3 loop allocation"
    );
    let mut expected = vec![
        0x19,
        end as u8,
        (saves.len() + 1) as u8,
        0,
        end as u8,
        (bytes / 8 - 1) * 16 + 2,
    ];
    for (index, &reg) in saves.iter().enumerate().rev() {
        expected.extend([6 + index as u8, reg * 16]);
    }
    ensure!(unwind.starts_with(&expected), "mismatched FH3 loop unwind");
    let mut at = end + 3;
    for reg in [3, 7] {
        ensure!(
            code[at..].starts_with(&[0x48, 0x8b]),
            "missing FH3 loop cursor"
        );
        at += argument(&code[at..], reg, stack)?.context("invalid FH3 loop cursor")?;
    }
    ensure!(
        code[at..].starts_with(&[0x48, 0x3b, 0xdf, 0x74])
            && code.len() >= at + 5
            && (at + 5).checked_add_signed(isize::from(code[at + 4] as i8)) == Some(code.len()),
        "invalid FH3 loop exit"
    );
    at += 5;
    if saves.contains(&6) {
        ensure!(
            code[at..].starts_with(&[0x48, 0x8b]),
            "missing FH3 loop argument"
        );
        at += argument(&code[at..], 6, stack)?.context("invalid FH3 loop argument")?;
    }
    let last = code.len().checked_sub(9).context("short FH3 loop")?;
    ensure!(
        last >= at
            && code[last..].starts_with(&[0x48, 0x83, 0xc3])
            && (1..=127).contains(&code[last + 3])
            && code[last + 4..last + 8] == [0x48, 0x3b, 0xdf, 0x75],
        "invalid FH3 loop increment"
    );
    let head = code
        .len()
        .checked_add_signed(isize::from(code[last + 8] as i8))
        .context("invalid FH3 loop backedge")?;
    let args: &[u8] = if saves.contains(&6) {
        &[0x48, 0x8b, 0xd3, 0x48, 0x8b, 0xce]
    } else {
        &[0x48, 0x8b, 0xcb]
    };
    ensure!(
        head >= at
            && head - at <= 15
            && head.checked_add(args.len() + 5) == Some(last)
            && (head == at || canonical_nops(&code[at..head]))
            && code[head..].starts_with(args)
            && code[last - 5] == 0xe8,
        "invalid FH3 loop call or backedge"
    );
    Ok(last)
}

impl Analyzer<'_> {
    pub(in crate::cfg) fn unpatched_fh3(&self, lo: u32, hi: u32) -> Result<()> {
        let fields = self
            .cached_loader_fields()
            .context("unknown FH3 relocations")?;
        ensure!(
            !fields
                .range(lo.saturating_sub(7)..hi)
                .any(|(&r, &w)| r.saturating_add(w) > lo),
            "loader field in FH3 record"
        );
        Ok(())
    }

    pub(in crate::cfg) fn fh3_thunk(&self, pc: u32) -> Result<(&str, &str)> {
        let end = pc.checked_add(6).context("FH3 import overflow")?;
        self.unpatched_fh3(pc, end)?;
        let code = self
            .pe
            .rx_bytes(pc, end)
            .context("missing FH3 import thunk")?;
        ensure!(code.starts_with(&[0xff, 0x25]), "expected direct FH3 thunk");
        self.imports()
            .get(&cookie::relative(pc, code, 6)?)
            .and_then(|s| s.split_once('!'))
            .context("unknown FH3 import")
    }

    pub(super) fn fh3_rethrow(
        &self,
        row: RuntimeFunction,
        child: RuntimeFunction,
        owner: &UnwindInfo,
        tail: &[u8],
        body: &Graph,
    ) -> Result<()> {
        let handler = owner.handler_rva.context("missing FH3 handler")?;
        self.fh3_import(handler, false)?;
        let (crt, name) = self.fh3_thunk(handler)?;
        ensure!(name == "__CxxFrameHandler3", "unknown FH3 dispatch");
        let pc = child.begin_rva;
        self.unpatched_fh3(pc, child.end_rva)?;
        let code = self
            .pe
            .rx_bytes(pc, child.end_rva)
            .context("unverified FH3 rethrow")?;
        ensure!(
            body.issues.is_empty()
                && body.range.begin_rva == pc
                && body.range.end_rva == child.end_rva
                && code.len() >= 23,
            "invalid FH3 rethrow extent"
        );
        let stop = code.len() - 10;
        let check_call = |i| -> Result<()> {
            let target = cookie::relative(pc, code, i)?;
            ensure!(
                !(row.begin_rva..row.end_rva).contains(&target)
                    && !(pc..child.end_rva).contains(&target)
                    && (self
                        .map
                        .lookup(target)
                        .is_some_and(|f| f.range.begin_rva == target && f.unwind.is_some())
                        || self.fh3_thunk(target).is_ok()),
                "unverified FH3 cleanup call"
            );
            Ok(())
        };
        let mut i = if code[5] == 0x53 {
            check_call(destructor_loop(&code[..stop], tail, owner.stack_bytes)?)?;
            stop
        } else {
            ensure!(
                code[..9] == [0x48, 0x89, 0x54, 0x24, 0x10, 0x55, 0x48, 0x83, 0xec]
                    && (32..=112).contains(&code[9])
                    && code[9].is_multiple_of(16)
                    && code[10..13] == [0x48, 0x8b, 0xea]
                    && tail.starts_with(&[0x19, 10, 2, 0, 10, (code[9] / 8 - 1) * 16 + 2, 6, 0x50]),
                "invalid FH3 rethrow frame"
            );
            13
        };
        // Decode a straight-line sequence of optional destructor calls.
        // Only argument registers are loaded from the original frame.
        // No branch or stack adjustment can bypass the final rethrow.
        while i < stop {
            for reg in [8, 2] {
                if let Some(len) = argument(&code[i..stop], reg, owner.stack_bytes)? {
                    i += len;
                }
            }
            i += argument(&code[i..stop], 1, owner.stack_bytes)?
                .context("unsupported FH3 rethrow body")?;
            ensure!(i + 5 <= stop && code[i] == 0xe8, "missing FH3 cleanup call");
            i += 5;
            check_call(i)?;
        }
        ensure!(
            code[stop..].starts_with(&[0x33, 0xd2, 0x33, 0xc9, 0xe8]) && code[stop + 9] == 0x90,
            "FH3 catch needs continuation rebinding"
        );
        let throw = cookie::relative(pc, code, stop + 9)?;
        let (dll, name) = self.fh3_thunk(throw)?;
        ensure!(
            name == "_CxxThrowException" && dll.eq_ignore_ascii_case(crt),
            "unverified FH3 rethrow import"
        );
        Ok(())
    }

    pub(super) fn fh3_rethrow_states(
        &self,
        row: RuntimeFunction,
        scopes: &ScopeMap,
        actions: &[u8],
        ranges: &[(u32, u32)],
        records: Vec<Record>,
    ) -> Result<Proof> {
        for &(lo, hi) in ranges {
            self.unpatched_fh3(lo, hi)?;
        }
        let owner = &scopes.contributions[&row.begin_rva];
        let mut children = Vec::new();
        let mut prior = None;
        let mut end = row.end_rva;
        let mut inherited = *owner
            .last_key_value()
            .context("missing FH3 owner states")?
            .1;
        ensure!(
            owner.get(&row.begin_rva) == Some(&None) && scopes.regions[0].first == 0,
            "invalid FH3 rethrow entry"
        );
        let pairs = actions.as_chunks::<8>().0;
        for region in &scopes.regions {
            let pc = region.handlers[0].funclet;
            let f = self.map.lookup(pc).context("missing FH3 catch")?;
            let child = f.range;
            // Both certified prologues finish with mov rbp,rdx immediately
            // after the final unwind instruction.
            let ready = pc
                .checked_add(
                    u32::from(
                        f.unwind
                            .as_ref()
                            .context("missing catch unwind")?
                            .prologue_size,
                    ) + 3,
                )
                .context("FH3 state overflow")?;
            let states = &scopes.contributions[&pc];
            // The prologue is in state zero, either explicitly at entry or
            // inherited from the preceding threshold. Entry to the catch
            // body transitions exactly to this try's sole catch state.
            let active = states.get(&pc).copied().unwrap_or(inherited);
            ensure!(
                pc >= end
                    && prior.is_none_or(|s| region.first > s)
                    && region.catch_last == region.last + 1
                    && pairs
                        .iter()
                        .all(|pair| !(pc..child.end_rva).contains(&word(pair, 1)))
                    && pairs[region.catch_last as usize] == [255, 255, 255, 255, 0, 0, 0, 0]
                    && owner
                        .values()
                        .any(|s| s.is_some_and(|s| (region.first..=region.last).contains(&s)))
                    && !owner.values().any(|s| *s == Some(region.catch_last))
                    && active == Some(0)
                    && states.get(&ready) == Some(&Some(region.catch_last))
                    && states.len() == 1 + usize::from(states.contains_key(&pc)),
                "invalid FH3 rethrow states"
            );
            inherited = Some(region.catch_last);
            prior = inherited;
            end = child.end_rva;
            children.push(pc);
        }
        Ok(Proof {
            children,
            aligned: false,
            scoped_calls: false,
            resumes: BTreeMap::new(),
            owner: row,
            records,
            owner_len: owner.len() * 8,
            image_size: self.map.headers.image_size,
        })
    }
}

#[cfg(test)]
#[path = "../../../../../tests/unit/core/fh3_siblings.rs"]
mod sibling_tests;
