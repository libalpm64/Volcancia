//! Extra frame accesses of stationary MSVC catches. The tail destination
//! and all its children remain at their source addresses. Never use this
//! evidence to relocate a funclet or redirect a continuation.
use super::*;

const DISPATCH: &[u8] = &[0x48, 0x89, 0x54, 0x24, 16, 0x55, 0x48, 0x83, 0xec, 32];
const EXIT: &[u8] = &[0x48, 0x83, 0xc4, 32, 0x5d, 0xc3];
const ZERO: &[u8] = &[0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0];

// The child saves the establisher in its second home, pushes RBP and
// allocates 32 call bytes. FH3 biases RBP by the parent's frame offset.
fn body<'a>(code: &'a [u8], unwind: &[u8], fh3: bool) -> Result<&'a [u8]> {
    let prologue = if fh3 { 14 } else { 10 };
    ensure!(
        matches!(unwind,[1|25,offset,2,0,10,0x32,6,0x50] if *offset==prologue),
        "catch unwind mismatch"
    );
    let prefix: &[u8] = if fh3 {
        &[0x48, 0x8d, 0x6a, 48]
    } else {
        &[0x48, 0x8b, 0xea]
    };
    code.strip_prefix(DISPATCH)
        .and_then(|b| b.strip_prefix(prefix))
        .context("wrong catch establisher")
}

// Advance only after matching an entire instruction with a rel32 operand.
fn rel(pc: u32, code: &[u8], rest: &mut &[u8], prefix: &[u8]) -> Result<u32> {
    let n = prefix.len() + 4;
    let end = code.len() - rest.len() + n;
    ensure!(
        rest.starts_with(prefix) && rest.len() >= n,
        "missing catch operand"
    );
    *rest = &rest[n..];
    cookie::relative(pc, code, end)
}

// Bytes 0..32 belong to outgoing calls. Stop before any unwind slot or saved register.
fn object_slot(slot: u32, bytes: u32) -> bool {
    matches!(bytes, 4 | 8) && slot >= 32 && slot.is_multiple_of(bytes) && slot <= 40 - bytes
}
fn index_return(rest: &[u8]) -> bool {
    rest.strip_prefix(ZERO)
        .and_then(|b| b.strip_prefix(EXIT))
        .is_some_and(|b| matches!(b, [] | [0xcc]))
}

impl Analyzer<'_> {
    fn fixed_data(&self, pc: u32, n: usize) -> Result<&[u8]> {
        self.unpatched_fh3(
            pc,
            pc.checked_add(u32::try_from(n)?)
                .context("catch data overflow")?,
        )?;
        self.pe
            .readonly_data(pc, n)
            .context("mutable catch metadata")
    }

    fn check_counter(&self, pc: u32) -> Result<()> {
        let last = pc.checked_add(3).context("counter overflow")?;
        ensure!(
            self.pe.section_writable(pc)
                && self
                    .map
                    .headers
                    .section(pc)
                    .is_some_and(|s| !s.executable && s.contains(last)),
            "invalid counter slot"
        );
        Ok(())
    }
    fn catch_import(&self, pc: u32, dll: &str, symbol: &str) -> Result<()> {
        let (lib, name) = self.fh3_thunk(pc)?;
        let slot = cookie::relative(pc, self.pe.code(pc, pc + 6)?, 6)?;
        ensure!(
            lib.eq_ignore_ascii_case(dll)
                && name == symbol
                && slot.is_multiple_of(8)
                && !self.delay_slots.contains(&slot),
            "unverified catch import"
        );
        self.unpatched_fh3(slot, slot.checked_add(8).context("catch slot overflow")?)
    }

    fn catch_call(&self, pc: u32) -> Result<()> {
        if self.map.lookup(pc).is_none() {
            return self.catch_import(pc, "api-ms-win-crt-stdio-l1-1-0.dll", "puts");
        }

        ensure!(
            self.map.lookup(pc).is_some_and(|r| r.range.begin_rva == pc
                && r.unwind
                    .as_ref()
                    .is_some_and(|u| u.chain.is_none() && u.version == 1)),
            "invalid direct catch call"
        );
        Ok(())
    }

    // Destructor actions take the address of an empty automatic object in
    // the first home. Only accept leaf actions which never dereference it.
    pub(in crate::cfg) fn stationary_destructor(&self, pc: u32) -> Result<()> {
        let end = pc.checked_add(7).context("destructor overflow")?;
        let code = self.pe.rx_bytes(pc, end).context("missing destructor")?;
        self.unpatched_fh3(pc, end)?;
        ensure!(self.map.lookup(pc).is_none(), "framed destructor");
        if matches!(code, [0xff, 0x0d, _, _, _, _, 0xc3]) {
            self.check_counter(cookie::relative(pc, code, 6)?)?;
        } else {
            let end = pc.checked_add(12).context("cleanup overflow")?;
            self.unpatched_fh3(pc, end)?;
            let code = self.pe.rx_bytes(pc, end).context("missing cleanup")?;
            ensure!(
                code.starts_with(&[0x48, 0x8d, 0x0d]) && code[7] == 0xe9,
                "unverified cleanup"
            );
            self.fixed_data(cookie::relative(pc, code, 7)?, 1)?;
            self.catch_call(cookie::relative(pc, code, 12)?)?;
        }
        Ok(())
    }

    pub(in crate::cfg) fn stationary_cleanup(&self, pc: u32) -> Result<()> {
        let row = self.map.lookup(pc).context("missing FH3 cleanup")?.range;
        ensure!(
            row.begin_rva == pc && row.end_rva - pc <= 64,
            "invalid cleanup extent"
        );
        let u = self.fixed_data(row.unwind_rva, 8)?;
        self.unpatched_fh3(pc, row.end_rva)?;
        let code = self
            .pe
            .rx_bytes(pc, row.end_rva)
            .context("invalid cleanup")?;
        let mut rest = body(code, u, true)?;
        ensure!(u[0] == 1, "nested FH3 cleanup");
        self.fixed_data(rel(pc, code, &mut rest, &[0x48, 0x8d, 0x0d])?, 1)?;
        self.catch_call(rel(pc, code, &mut rest, &[0xe8])?)?;
        ensure!(
            rest.strip_prefix(&[0x90]) == Some(EXIT),
            "unverified cleanup exit"
        );
        Ok(())
    }

    // One non-virtual catchable type at offset zero, with an independently
    // recorded four-byte extent. No class size is inferred from its name.
    fn throw_object(&self, info: u32) -> Result<()> {
        let word = |b: &[u8], i: usize| u32::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]]);
        let header = self.fixed_data(info, 16)?;
        ensure!(
            word(header, 0) == 0 && word(header, 8) == 0,
            "unsupported throw descriptor"
        );
        let table = self.fixed_data(word(header, 12), 8)?;
        ensure!(word(table, 0) == 1, "multiple throw conversions");
        let ty = self.fixed_data(word(table, 4), 28)?;
        ensure!(
            word(ty, 0) <= 1
                && word(ty, 8) == 0
                && word(ty, 12) == u32::MAX
                && word(ty, 16) == 0
                && word(ty, 20) == 4,
            "unverified throw extent"
        );
        ensure!(
            word(ty, 4) != 0 && self.pe.read(word(ty, 4), 17)?[16] != 0,
            "missing thrown type"
        );
        for pc in [word(header, 4), word(ty, 24)] {
            if pc != 0 {
                self.catch_call(pc)?;
            }
        }
        Ok(())
    }

    pub(in crate::cfg) fn stationary_handlers(
        &self,
        row: RuntimeFunction,
        scopes: &ScopeMap,
    ) -> Result<()> {
        let owner = self
            .map
            .lookup(row.begin_rva)
            .and_then(|r| r.unwind.as_ref())
            .context("missing owner")?;
        let fh3 = owner.frame_register == Some(5);
        let handler = owner.handler_rva.context("missing catch personality")?;
        self.unpatched_fh3(row.begin_rva, row.end_rva)?;
        let code = self
            .pe
            .rx_bytes(row.begin_rva, row.end_rva)
            .context("mutable owner")?;
        ensure!(
            owner.stack_bytes == 56
                && owner.codes.len() <= 3
                && scopes.regions.len() <= 8
                && if fh3 {
                    code.starts_with(&[
                        0x55, 0x48, 0x83, 0xec, 48, 0x48, 0x8d, 0x6c, 0x24, 48, 0x48, 0xc7, 0x45,
                        0xf8, 0xfe, 0xff, 0xff, 0xff,
                    ])
                } else {
                    code.starts_with(&[0x48, 0x83, 0xec, 56])
                        || code.starts_with(&[0x40, 0x53, 0x48, 0x83, 0xec, 48])
                },
            "unsupported catch frame"
        );
        let mut seen = BTreeSet::new();
        for region in &scopes.regions {
            let [c] = region.handlers.as_slice() else {
                anyhow::bail!("multiple catch alternatives")
            };
            if fh3 {
                let states = scopes
                    .contributions
                    .get(&c.funclet)
                    .context("missing catch states")?;
                ensure!(
                    states.get(&c.funclet) == Some(&Some(region.last + 1))
                        && states
                            .values()
                            .all(|s| s.is_some_and(|x| x > region.last && x <= region.catch_last)),
                    "wrong inherited catch state"
                );
            }
            self.stationary_body(c, handler, fh3, false, &mut seen)?;
        }
        Ok(())
    }
    fn stationary_body(
        &self,
        c: &Catch,
        handler: u32,
        fh3: bool,
        nested: bool,
        seen: &mut BTreeSet<u32>,
    ) -> Result<()> {
        let pc = c.funclet;
        let row = self.map.lookup(pc).context("missing catch")?.range;
        ensure!(
            seen.insert(pc)
                && row.begin_rva == pc
                && row.end_rva - pc <= 96
                && c.continuations.len() <= 1,
            "invalid stationary catch"
        );
        let u = self.fixed_data(row.unwind_rva, 8)?;
        self.unpatched_fh3(pc, row.end_rva)?;
        let code = self
            .pe
            .rx_bytes(pc, row.end_rva)
            .context("missing stationary catch")?;
        let mut rest = body(code, u, fh3)?;
        if fh3 {
            ensure!(
                u[0] == 25 && c.object_offset.is_none(),
                "unsupported FH3 object"
            );
        } else if u[0] == 25 {
            ensure!(!nested, "recursive stationary catch");
            let descriptor = self.fixed_data(row.unwind_rva, 16)?;
            ensure!(
                descriptor[8..12] == handler.to_le_bytes(),
                "foreign nested handler"
            );
            let info = u32::from_le_bytes(descriptor[12..].try_into()?);
            self.nested_catch(row, info, handler, seen)?;
        }
        match (c.adjectives, c.type_rva, c.object_offset) {
            (0x40, None, None) | (0, Some(_), None) => {}
            (adj @ (0 | 8), Some(ty), Some(slot)) if !fh3 => {
                let name = ty.checked_add(16).context("catch type overflow")?;
                self.unpatched_fh3(name, name.checked_add(3).context("type extent")?)?;
                ensure!(
                    self.pe.read(ty, 19)?[16..] == *b".H\0"
                        && object_slot(slot, if adj == 8 { 8 } else { 4 }),
                    "unproven catch slot"
                );
                if adj == 8 {
                    rest = rest
                        .strip_prefix(&[0x48, 0x8b, 0x45, slot as u8, 0x8b, 0x10])
                        .context("unmatched reference")?;
                }
            }
            _ => anyhow::bail!("unsupported catch object"),
        }
        if rest.starts_with(&[0x48, 0x8d, 0x0d]) {
            self.fixed_data(rel(pc, code, &mut rest, &[0x48, 0x8d, 0x0d])?, 1)?;
            self.catch_call(rel(pc, code, &mut rest, &[0xe8])?)?;
            rest = rest.strip_prefix(&[0x90]).unwrap_or(rest);
        }
        if let [resume] = c.continuations.as_slice() {
            if fh3 {
                let to = rel(pc, code, &mut rest, &[0x48, 0x8d, 0x05])?;
                ensure!(to == *resume && rest == EXIT, "wrong catch continuation");
                return Ok(());
            }
            if index_return(rest) {
                return Ok(());
            }
        }
        // The sole other exit is an imported noncontinuable C++ throw.
        if let Some(tail) = rest
            .strip_prefix(&[0x33, 0xd2, 0x33, 0xc9])
            .or_else(|| rest.strip_prefix(&[0x31, 0xc9, 0x31, 0xd2]))
        {
            rest = tail;
        } else {
            let bias = if fh3 { 48 } else { 0 };
            let slot = match rest {
                [0xc7, 0x45, d, _, _, _, _, tail @ ..] => {
                    rest = tail.strip_prefix(&[0x90]).unwrap_or(tail);
                    *d
                }
                [0x48, 0x8d, 0x4d, d, tail @ ..] => {
                    rest = tail;
                    let ctor = rel(pc, code, &mut rest, &[0xe8])?;
                    self.catch_constructor(ctor)?;
                    *d
                }
                [
                    0x8b,
                    0x15,
                    _,
                    _,
                    _,
                    _,
                    0xff,
                    0xc2,
                    0x89,
                    0x15,
                    _,
                    _,
                    _,
                    _,
                    0x89,
                    0x55,
                    d,
                    tail @ ..,
                ] => {
                    let at = code.len() - rest.len();
                    let counter = cookie::relative(pc, code, at + 6)?;
                    ensure!(
                        fh3 && cookie::relative(pc, code, at + 14)? == counter,
                        "unexpected counter"
                    );
                    self.check_counter(counter)?;
                    rest = tail;
                    self.fixed_data(rel(pc, code, &mut rest, &[0x48, 0x8d, 0x0d])?, 1)?;
                    self.catch_call(rel(pc, code, &mut rest, &[0xe8])?)?;
                    rest = rest
                        .strip_prefix(&[0x90])
                        .context("missing throw boundary")?;
                    *d
                }
                _ => anyhow::bail!("unverified catch body"),
            };
            let offset = u32::try_from(bias + i32::from(slot as i8))?;
            ensure!(object_slot(offset, 4), "throw outside private frame");
            self.throw_object(rel(pc, code, &mut rest, &[0x48, 0x8d, 0x15])?)?;
            rest = rest
                .strip_prefix(&[0x48, 0x8d, 0x4d, slot])
                .context("wrong throw argument")?;
        }
        let thunk = rel(pc, code, &mut rest, &[0xe8])?;
        self.catch_import(thunk, "VCRUNTIME140.dll", "_CxxThrowException")?;
        let suffix = rest.strip_prefix(&[0x90]).context("missing throw suffix")?;
        ensure!(
            if c.continuations.is_empty() {
                matches!(suffix, [] | [0xcc])
            } else {
                !fh3 && index_return(suffix)
            },
            "unexpected return after throw"
        );
        Ok(())
    }

    fn catch_constructor(&self, pc: u32) -> Result<()> {
        let row = self.map.lookup(pc).context("missing constructor")?.range;
        ensure!(
            row.begin_rva == pc && row.end_rva - pc == 46,
            "invalid catch constructor"
        );
        self.unpatched_fh3(pc, row.end_rva)?;
        ensure!(
            self.fixed_data(row.unwind_rva, 8)? == [1, 6, 2, 0, 6, 0x32, 2, 0x30],
            "unverified constructor unwind"
        );
        let b = self
            .pe
            .rx_bytes(pc, row.end_rva)
            .context("missing constructor code")?;
        self.check_counter(cookie::relative(pc, b, 12)?)?;
        self.fixed_data(cookie::relative(pc, b, 26)?, 1)?;
        ensure!(
            b.starts_with(&[0x40, 0x53, 0x48, 0x83, 0xec, 32, 0x8b, 0x15])
                && b[12..22] == [0x48, 0x8b, 0xd9, 0xff, 0xc2, 0x89, 0x11, 0x48, 0x8d, 0x0d]
                && b[26..28] == [0x89, 0x15]
                && b[32] == 0xe8
                && b[37..] == [0x48, 0x8b, 0xc3, 0x48, 0x83, 0xc4, 32, 0x5b, 0xc3]
                && cookie::relative(pc, b, 12)? == cookie::relative(pc, b, 32)?,
            "unverified object initialization"
        );
        self.catch_call(cookie::relative(pc, b, 37)?)
    }

    // An outlined try may dispatch again. Its establisher home is relative
    // to the child stack, while the indexed continuation is local to it.
    fn nested_catch(
        &self,
        row: RuntimeFunction,
        info: u32,
        handler: u32,
        seen: &mut BTreeSet<u32>,
    ) -> Result<()> {
        let mut r = self.fh4_reader(info);
        ensure!(r.take(1)? == [0x39], "invalid nested catch descriptor");
        let actions = r.word()?;
        let tries = r.word()?;
        let ip = r.word()?;
        ensure!(r.packed()? == 56, "wrong parent home");
        self.unpatched_fh3(info, r.at)?;
        // Three states with no cleanup actions and a single nested try.
        ensure!(
            self.fixed_data(actions, 4)? == [6, 8, 8, 16],
            "invalid nested unwind states"
        );
        let regions = self.read_tries(tries, 3, row, 40, cookie::EhUse::Stationary, None)?;
        let [region] = regions.as_slice() else {
            anyhow::bail!("nested try count")
        };
        let [child] = region.handlers.as_slice() else {
            anyhow::bail!("nested handler count")
        };
        ensure!(
            (region.first, region.last, region.catch_last) == (1, 1, 2)
                && child.object_offset.is_none(),
            "unsupported nested try"
        );
        let mut states = self.fh4_reader(ip);
        ensure!(states.packed()? == 1, "nested IP count");
        let call = row
            .begin_rva
            .checked_add(states.packed()?)
            .context("nested IP overflow")?;
        let code = self
            .pe
            .rx_bytes(row.begin_rva, row.end_rva)
            .context("missing nested body")?;
        ensure!(
            states.packed()? == 2
                && call.checked_add(6).is_some_and(|end| end <= row.end_rva)
                && code[(call - row.begin_rva) as usize] == 0xe8,
            "unbound nested state"
        );
        self.unpatched_fh3(ip, states.at)?;
        let suffix = &code[(call - row.begin_rva) as usize + 6..];
        ensure!(
            matches!(suffix, [0xcc]) || index_return(suffix),
            "nested IP is not the throw site"
        );
        if let [target] = child.continuations.as_slice() {
            ensure!(
                call + 6 == *target && index_return(&code[(*target - row.begin_rva) as usize..]),
                "unverified nested return"
            );
        }
        self.stationary_body(child, handler, false, true, seen)
    }
}

#[cfg(test)]
#[path = "../../../../../tests/unit/core/cfg_stationary.rs"]
mod tests;
