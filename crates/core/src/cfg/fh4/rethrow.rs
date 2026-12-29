//! Terminal C++ catches in function-relative FH4 maps. Only placement
//! can reuse a catch that never returns a continuation to the dispatcher.
use super::*;
use crate::unwind::Operation;

impl Analyzer<'_> {
    // An indexed continuation alone says nothing about parent-frame
    // accesses. Admit only a private dispatcher frame returning index zero,
    // with no calls, no loads through the establisher and no nested handler.
    pub(in crate::cfg) fn fh4_index_return(&self, entry: u32) -> Result<usize> {
        let row = self
            .map
            .lookup(entry)
            .context("missing FH4 tail catch")?
            .range;
        ensure!(
            row.begin_rva == entry && row.end_rva - entry <= 32,
            "invalid FH4 tail catch extent"
        );
        let at = row.unwind_rva;
        self.unpatched_fh3(at, at.checked_add(8).context("catch unwind overflow")?)?;
        self.unpatched_fh3(entry, row.end_rva)?;
        let unwind = self
            .pe
            .readonly_data(at, 8)
            .context("mutable catch unwind")?;
        let code = self
            .pe
            .rx_bytes(entry, row.end_rva)
            .context("mutable catch body")?;
        let (body, saved) = catch_prefix(code, unwind)?;
        ensure!(saved == [5], "unexpected FH4 catch saves");
        let bytes = code[body - 4];
        let rest = &code[body..];
        let exit = rest.strip_suffix(&[0xcc]).unwrap_or(rest);
        ensure!(
            exit == [
                0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x83, 0xc4, bytes, 0x5d, 0xc3
            ],
            "unverified FH4 catch return"
        );
        Ok(code.len())
    }

    pub(super) fn fh4_rethrow(
        &self,
        row: RuntimeFunction,
        child: RuntimeFunction,
        reference: Option<u32>,
    ) -> Result<()> {
        let owner = self
            .map
            .lookup(row.begin_rva)
            .and_then(|f| f.unwind.as_ref())
            .context("missing FH4 owner")?;
        let handler = owner.handler_rva.context("missing FH4 personality")?;
        if self.personality(handler).is_err() {
            let (common, dispatch) = self.gs_wrapper(self.forwarding_end(handler)?)?;
            self.cookie_common(self.forwarding_end(common)?)?;
            self.personality(dispatch)?;
            if let Some(offset) = reference {
                let trailer = crate::unwind::trailer_offset(
                    self.pe
                        .readonly_data(row.unwind_rva, 4)
                        .context("missing GS unwind")?[2],
                );
                let descriptor = self
                    .pe
                    .readonly_data(row.unwind_rva, trailer + 12)
                    .context("missing GS descriptor")?;
                let value = u32::from_le_bytes(descriptor[trailer + 8..].try_into()?);
                ensure!(
                    value & 4 == 0 && (value & !7) != offset,
                    "catch reference overlaps cookie"
                );
            }
        }
        if let Some(offset) = reference {
            ensure!(
                offset >= 32 && offset.is_multiple_of(8),
                "invalid reference alignment"
            );
            // A reference catch materializes one pointer. It must fit in
            // the allocation, excluding all nonvolatile saves and the cookie.
            let end = offset.checked_add(8).context("catch reference overflow")?;
            ensure!(
                owner.frame_register.is_none()
                    && owner
                        .codes
                        .iter()
                        .any(|c| matches!(c.op,Operation::Allocate{bytes}if end<=bytes))
                    && owner.codes.iter().all(|c| match c.op {
                        Operation::Save { offset: at, .. } => offset != at,
                        Operation::SaveXmm { offset: at, .. } =>
                            end <= at || u64::from(offset) >= u64::from(at) + 16,
                        _ => true,
                    }),
                "invalid FH4 reference slot"
            );
        }
        let at = child.unwind_rva;
        let header = self
            .pe
            .readonly_data(at, 4)
            .context("missing catch unwind")?;
        let n = crate::unwind::trailer_offset(header[2]);
        ensure!(
            header[0] == 1
                && (2..=5).contains(&header[2])
                && child.end_rva - child.begin_rva <= 512,
            "unsupported catch frame"
        );
        self.unpatched_fh3(at, at.checked_add(n as u32).context("catch extent")?)?;
        let unwind = self
            .pe
            .readonly_data(at, n)
            .context("mutable catch unwind")?;
        let target = self.rethrow_code(row, child, unwind, owner.stack_bytes)?;
        // The body proof ends in xor edx,edx / xor ecx,ecx / call.
        // A direct import and a local runtime need different evidence.
        if self.fh3_thunk(target).is_ok_and(|(dll, name)| {
            dll.eq_ignore_ascii_case("VCRUNTIME140.dll") && name == "_CxxThrowException"
        }) {
            return Ok(());
        }
        self.local_rethrow(target)
    }
    pub(in crate::cfg) fn local_rethrow(&self, pc: u32) -> Result<()> {
        let range = self.map.lookup(pc).context("missing throw routine")?.range;
        ensure!(range.begin_rva == pc, "throw target inside routine");
        let at = range.unwind_rva;
        self.unpatched_fh3(at, at.checked_add(16).context("throw unwind extent")?)?;
        self.unpatched_fh3(pc, range.end_rva)?;
        let unwind = self
            .pe
            .readonly_data(at, 16)
            .context("mutable throw unwind")?;
        let code = self
            .pe
            .rx_bytes(pc, range.end_rva)
            .context("mutable throw routine")?;
        let [lookup, raise] = throw_slots(pc, code, unwind)?;
        let import = |slot| {
            self.imports()
                .get(&slot)
                .and_then(|s| s.split_once('!'))
                .context("unverified throw import")
        };
        let (dll, name) = import(lookup)?;
        ensure!(
            name == "RtlPcToFileHeader"
                && [
                    "kernel32.dll",
                    "ntdll.dll",
                    "api-ms-win-core-rtlsupport-l1-1-0.dll"
                ]
                .iter()
                .any(|d| dll.eq_ignore_ascii_case(d)),
            "invalid image lookup"
        );
        let (dll, name) = import(raise)?;
        ensure!(
            name == "RaiseException"
                && ["kernel32.dll", "api-ms-win-core-errorhandling-l1-1-0.dll"]
                    .iter()
                    .any(|d| dll.eq_ignore_ascii_case(d)),
            "invalid raise import"
        );
        Ok(())
    }
}

// With RCX and RDX zero, the first conditional skips all object handling.
// RBX retains the null type across RtlPcToFileHeader, so the next branch
// must skip the alternate magic value. Verify both destinations exactly.
fn throw_slots(pc: u32, code: &[u8], unwind: &[u8]) -> Result<[u32; 2]> {
    ensure!(
        unwind
            == [
                1, 15, 6, 0, 15, 0x64, 15, 0, 15, 0x34, 14, 0, 15, 0x92, 11, 0x70
            ],
        "wrong throw unwind"
    );
    ensure!(
        matches!(code.len(), 160 | 170)
            && code.starts_with(&[
                0x48, 0x89, 0x5c, 0x24, 0x18, 0x48, 0x89, 0x74, 0x24, 0x20, 0x57, 0x48, 0x83, 0xec,
                0x50, 0x48, 0x8b, 0xda, 0x48, 0x8b, 0xf1, 0xbf, 0x20, 0x05, 0x93, 0x19, 0x48, 0x85,
                0xd2, 0x74,
            ]),
        "wrong rethrow entry"
    );
    let start = code.len() - 100;
    let lookup = start + 14;
    let raise = code.len() - 16;
    ensure!(
        31 + usize::from(code[30]) == start
            && code[start..]
                .starts_with(&[0x48, 0x8d, 0x54, 0x24, 0x20, 0x48, 0x8b, 0xcb, 0xff, 0x15])
            && code[lookup..]
                .starts_with(&[0x48, 0x89, 0x44, 0x24, 0x20, 0x48, 0x85, 0xdb, 0x74, 0x0f])
            && code[lookup + 25..].starts_with(&[
                0xba, 1, 0, 0, 0, 0x48, 0x89, 0x7c, 0x24, 0x28, 0x4c, 0x8d, 0x4c, 0x24, 0x28, 0x48,
                0x89, 0x74, 0x24, 0x30, 0xb9, 0x63, 0x73, 0x6d, 0xe0, 0x48, 0x89, 0x5c, 0x24, 0x38,
                0x48, 0x89, 0x44, 0x24, 0x40, 0x44, 0x8d, 0x42, 3, 0xff, 0x15
            ])
            && code[raise..]
                == [
                    0x48, 0x8b, 0x5c, 0x24, 0x70, 0x48, 0x8b, 0x74, 0x24, 0x78, 0x48, 0x83, 0xc4,
                    0x50, 0x5f, 0xc3
                ],
        "invalid noncontinuable throw path"
    );
    Ok([
        cookie::relative(pc, code, lookup)?,
        cookie::relative(pc, code, raise)?,
    ])
}

// Certify only the absence of a normal continuation. Calls execute in
// the original funclet. This does not summarize their memory effects.
fn argument_setup(op: &Decoded, stack: u64, saved: &[u8]) -> bool {
    use x64::Operand::*;
    let [Register { name, bits }, src, rest @ ..] = op.operands.as_slice() else {
        return false;
    };
    if op.flow != Flow::Next || op.modifier.is_some() {
        return false;
    }
    let valid = |reg: &str, width: u16| {
        x64::integer_view(reg, width).is_some_and(|(n, _)| {
            matches!(n, 0 | 1 | 2 | 8 | 9)
                || n == 3 && saved.contains(&3)
                || n == 7 && saved.contains(&7)
        })
    };
    if !valid(name, *bits) || !matches!(bits, 32 | 64) {
        return false;
    }
    if rest.is_empty() {
        match (op.mnemonic, src) {
            ("mov", Register { name: n, bits: w }) if w == bits && valid(n, *w) => return true,
            (
                "mov",
                Immediate {
                    encoded_bits: 32, ..
                },
            ) if *bits == 32 => return true,
            ("xor", r) if *bits == 32 && *r == op.operands[0] => return true,
            (
                "mov" | "lea",
                Memory {
                    base: Some(b),
                    displacement,
                    index: None,
                    segment: None,
                    address_bits: 64,
                    ..
                },
            ) if valid(b, 64) && *displacement >= 0 => return true,
            (
                "mov",
                Memory {
                    base: Some("rbp"),
                    displacement,
                    index: None,
                    segment: None,
                    address_bits: 64,
                    bits: 32,
                    ..
                },
            ) if *bits == 32 => {
                return u64::try_from(*displacement).is_ok_and(|d| d >= 32 && d + 4 <= stack);
            }
            _ => {}
        }
    }
    if *bits != 64 || !matches!(*name, "rax" | "rcx" | "rdx" | "r8" | "r9" | "rdi" | "rbx") {
        return false;
    }
    let slot = matches!(src,Memory{base:Some("rbp"),displacement,index:None,address_bits:64,segment:None,bits:64|0,..}
        if u64::try_from(*displacement).is_ok_and(|n|n>=32 && (n+8<=stack || (n>=stack+8 && n+8<=stack+40))));
    match (op.mnemonic, src, rest) {
        ("mov" | "lea", _, []) if slot => true,
        (
            "mov" | "add",
            Register {
                name: "rax" | "rcx" | "rdx" | "r8" | "r9",
                bits: 64,
            },
            [],
        ) => true,
        (
            "lea",
            Memory {
                base: None | Some("rax"),
                index: Some("rax"),
                address_bits: 64,
                segment: None,
                bits: 0,
                ..
            },
            [],
        ) => true,
        ("shl", Immediate { .. } | Constant { .. }, []) => true,
        ("imul", _, [Immediate { .. }]) => slot,
        _ => false,
    }
}
fn catch_prefix(code: &[u8], unwind: &[u8]) -> Result<(usize, &'static [u8])> {
    ensure!(
        code.starts_with(&[0x48, 0x89, 0x54, 0x24, 0x10]),
        "invalid establisher save"
    );
    let saved: &[u8] = match &code[5..] {
        [0x55, ..] => &[5],
        [0x53, 0x55, 0x57, ..] => &[3, 5, 7],
        [0x53, 0x55, ..] => &[3, 5],
        _ => anyhow::bail!("invalid catch saves"),
    };
    let end = 9 + saved.len();
    let size = *code.get(end - 1).context("short catch frame")?;
    ensure!(
        (32..=120).contains(&size)
            && (size as usize + 8 * saved.len()) % 16 == 8
            && code[end - 4..].starts_with(&[0x48, 0x83, 0xec, size, 0x48, 0x8b, 0xea]),
        "unsupported catch prologue"
    );
    let mut expected = vec![
        1,
        end as u8,
        (saved.len() + 1) as u8,
        0,
        end as u8,
        (size / 8 - 1) * 16 + 2,
    ];
    for (i, reg) in saved.iter().enumerate().rev() {
        expected.extend([6 + i as u8, reg * 16]);
    }
    ensure!(unwind.starts_with(&expected), "catch unwind mismatch");
    Ok((end + 3, saved))
}

impl Analyzer<'_> {
    fn rethrow_code(
        &self,
        row: RuntimeFunction,
        child: RuntimeFunction,
        unwind: &[u8],
        stack: u64,
    ) -> Result<u32> {
        let pc = child.begin_rva;
        self.unpatched_fh3(pc, child.end_rva)?;
        let code = self
            .pe
            .rx_bytes(pc, child.end_rva)
            .context("mutable catch code")?;
        let (mut pos, saved) = catch_prefix(code, unwind)?;
        let stop = code.len().checked_sub(10).context("short rethrow")?;
        ensure!(
            pos <= stop
                && code[stop..].starts_with(&[0x33, 0xd2, 0x33, 0xc9, 0xe8])
                && code[stop + 9] == 0x90,
            "invalid terminal rethrow"
        );
        let mut prepared = false;
        while pos < stop {
            // The back edge must start at the two argument moves. Each
            // iteration preserves the establisher and the call area. The
            // sole exit falls directly through to the terminal rethrow.
            if let [
                0xb2,
                1,
                0x48,
                0x8b,
                0xcb,
                0xe8,
                _,
                _,
                _,
                _,
                0x84,
                0xc0,
                0x75,
                0xf2,
            ] = &code[pos..stop]
            {
                let dest = cookie::relative(pc, code, pos + 10)?;
                ensure!(
                    prepared
                        && saved.contains(&3)
                        && !(row.begin_rva..row.end_rva).contains(&dest)
                        && !(pc..child.end_rva).contains(&dest)
                        && self.cleanup_entry(dest, row, child),
                    "invalid cleanup loop"
                );
                prepared = false;
                break;
            }
            let op = x64::decode_typed(&code[pos..stop], pc + pos as u32)?;
            if op.flow == Flow::Call {
                ensure!(
                    prepared && code[pos] == 0xe8 && op.len == 5,
                    "expected direct cleanup call"
                );
                let dest = cookie::relative(pc, code, pos + 5)?;
                ensure!(
                    !(row.begin_rva..row.end_rva).contains(&dest)
                        && !(pc..child.end_rva).contains(&dest)
                        && self.cleanup_entry(dest, row, child),
                    "unverified cleanup call"
                );
                prepared = false;
            } else {
                ensure!(
                    argument_setup(&op, stack, saved),
                    "unsupported catch argument"
                );
                prepared = true;
            }
            pos += usize::from(op.len);
        }
        ensure!(!prepared, "incomplete cleanup");
        cookie::relative(pc, code, stop + 9)
    }
    // Straight-line arithmetic and forward branches over volatile registers.
    // Check every destination and all fallthroughs. No implicit stack effects,
    // memory stores, calls or nonvolatile clobbers are admitted here.
    fn cleanup_leaf(&self, pc: u32) -> Result<()> {
        use x64::Operand::*;
        let mut at = pc;
        let mut targets = BTreeSet::new();
        let volatile = |r: &str, w: u16| {
            x64::integer_view(r, w).is_some_and(|(n, _)| matches!(n, 0 | 1 | 2 | 8..=11))
        };
        for _ in 0..32 {
            targets.remove(&at);
            let code = self
                .pe
                .rx_bytes(at, at.checked_add(15).context("leaf overflow")?)
                .context("missing leaf")?;
            let i = x64::decode_typed(code, at)?;
            ensure!(i.modifier.is_none(), "prefixed leaf");
            at += u32::from(i.len);
            match i.flow {
                Flow::Return if i.mnemonic == "ret" && i.operands.is_empty() => {
                    if targets.is_empty() {
                        self.unpatched_fh3(pc, at)?;
                        ensure!(
                            (pc..at).all(|p| self.map.lookup(p).is_none())
                                && !self.referenced_span(pc + 1, at)?,
                            "overlapping leaf"
                        );
                        return Ok(());
                    }
                    ensure!(targets.contains(&at), "unreachable leaf bytes");
                }
                Flow::Conditional => {
                    let target = u32::try_from(i.direct_target().context("unknown leaf branch")?)?;
                    ensure!(target >= at, "backwards leaf branch");
                    targets.insert(target);
                }
                Flow::Next
                    if matches!(
                        i.mnemonic,
                        "mov" | "and" | "xor" | "cmp" | "test" | "bt" | "cmove" | "add" | "shl"
                    ) =>
                {
                    ensure!(
                        matches!(i.operands.as_slice(),[Register{name,bits},src] if volatile(name,*bits) && match src {
                            Register{name,bits}=>volatile(name,*bits),
                            Immediate{..}|Constant{..}=>true,
                            Memory{base:Some(b),index:None,address_bits:64,segment:None,..}=>volatile(b,64),
                            _=>false,
                        }),
                        "unsupported leaf operation"
                    );
                }
                _ => anyhow::bail!("unexpected leaf transfer"),
            }
        }
        anyhow::bail!("incomplete cleanup leaf")
    }
    fn cleanup_adapter(&self, pc: u32, row: RuntimeFunction, child: RuntimeFunction) -> Result<()> {
        use x64::Operand::*;
        let mut at = pc;
        for _ in 0..=5 {
            let end = at.checked_add(5).context("adapter overflow")?;
            let bytes = self.pe.rx_bytes(at, end).context("missing adapter")?;
            if bytes[0] == 0xe9 {
                let dest = self.forwarding_end(if at == pc {
                    pc
                } else {
                    cookie::relative(at, bytes, 5)?
                })?;
                ensure!(
                    !(pc..end).contains(&dest)
                        && !(row.begin_rva..row.end_rva).contains(&dest)
                        && !(child.begin_rva..child.end_rva).contains(&dest)
                        && (self.fh3_thunk(dest).is_ok()
                            || self
                                .map
                                .lookup(dest)
                                .is_some_and(|r| r.range.begin_rva == dest && r.unwind.is_some())),
                    "missing cleanup target"
                );
                self.unpatched_fh3(pc, end)?;
                ensure!(
                    (pc..end).all(|q| self.map.lookup(q).is_none())
                        && !self.referenced_span(pc + 1, end)?,
                    "conflicting cleanup adapter"
                );
                return Ok(());
            }
            let i = x64::decode_typed(bytes, at)?;
            let arg = |r: &str, w: u16| {
                matches!(w, 32 | 64)
                    && x64::integer_view(r, w).is_some_and(|(n, _)| matches!(n, 0 | 1 | 2 | 8 | 9))
            };
            ensure!(
                i.flow == Flow::Next
                    && i.modifier.is_none()
                    && i.mnemonic == "mov"
                    && matches!(i.operands.as_slice(),[Register{name,bits},src]if arg(name,*bits) && match src{
                        Register{name:r,bits:w}=>w==bits && arg(r,*w),
                        Immediate{encoded_bits:32,..}=>*bits==32,
                        _=>false
                    }),
                "invalid adapter transfer"
            );
            at += u32::from(i.len);
        }
        anyhow::bail!("long adapter")
    }
    fn cleanup_entry(&self, pc: u32, row: RuntimeFunction, child: RuntimeFunction) -> bool {
        if let Some(f) = self.map.lookup(pc) {
            return f.range.begin_rva == pc && f.unwind.is_some();
        }
        if self.fh3_thunk(pc).is_ok() {
            return true;
        }
        // Only register arguments change in these leaf adapters. Require
        // a direct tail to an existing entry and retain the original calls.
        if self.cleanup_adapter(pc, row, child).is_ok() || self.cleanup_leaf(pc).is_ok() {
            return true;
        }
        // A leaf identity helper can forward the first argument into RAX.
        pc.checked_add(4).is_some_and(|end| {
            self.unpatched_fh3(pc, end).is_ok()
                && self.pe.rx_bytes(pc, end) == Some(&[0x48, 0x8b, 0xc1, 0xc3][..])
        })
    }
}
