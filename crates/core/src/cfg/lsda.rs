//! Function-relative GNU SEH language data. Only the call-site table and
//! action links are interpreted. Type objects remain at original addresses.
use super::{Analyzer, Graph};
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

mod dispatch;
pub use dispatch::DispatchGuard;

pub struct HandlerIndex<'a, 'data> {
    analyzer: &'a Analyzer<'data>,
    symbols: BTreeMap<u32, &'static str>,
    records: BTreeSet<u32>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ExceptionTable {
    #[serde(skip_serializing_if = "Option::is_none")]
    dispatch_owner: Option<(u32, u32)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    c_scope: Option<ScopeRecord>,
    pub personality: &'static str,
    pub handler_rva: u32,
    pub data_rva: u32,
    pub ranges: Vec<ProtectedRange>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProtectedRange {
    pub start_offset: u32,
    pub end_offset: u32,
    pub landing_offset: Option<u32>,
    pub action: u32,
}

impl<'a, 'data> HandlerIndex<'a, 'data> {
    pub fn new(analyzer: &'a Analyzer<'data>) -> Self {
        Self {
            analyzer,
            symbols: analyzer.pe.personality_symbols().unwrap_or_default(),
            records: analyzer
                .map()
                .functions
                .iter()
                .map(|f| f.range.unwind_rva)
                .collect(),
        }
    }

    pub fn table(&self, g: &Graph) -> Result<Option<ExceptionTable>> {
        let Some(info) = &g.exception else {
            return Ok(None);
        };
        ensure!(info.parents.is_empty(), "chained unwind");
        let h = info.handler.as_ref().context("missing handler")?;
        if let Some(scopes) = &h.scopes {
            return self.c_table(g, h, scopes, None).map(Some);
        }
        ensure!(
            h.dispatch && h.unwind && h.owner_rva == g.range.begin_rva,
            "unsupported handler flags"
        );
        let a = self.analyzer;
        let imported = h
            .import_slot
            .and_then(|s| a.imports().get(&s))
            .and_then(|name| name.split_once('!'))
            .map(|(_, name)| name);
        let symbol = self.symbols.get(&h.target_rva).copied();
        if let (Some(left), Some(right)) = (symbol, imported) {
            ensure!(left == right, "conflicting handler evidence");
        }
        let personality = match imported.or(symbol) {
            Some("rust_eh_personality") => "rust_eh_personality",
            Some("__gxx_personality_seh0") => "__gxx_personality_seh0",
            _ => bail!("unrecognized exception personality"),
        };
        let u = g.range.unwind_rva.context("missing unwind record")?;
        let slots = a.pe.read(u, 4)?[2];
        let data_rva = u
            .checked_add(crate::unwind::trailer_offset(slots) as u32 + 4)
            .context("LSDA overflow")?;
        let end = self
            .records
            .range((std::ops::Bound::Excluded(u), std::ops::Bound::Unbounded))
            .next()
            .copied()
            .unwrap_or(a.map().headers.image_size);
        let available = end
            .checked_sub(data_rva)
            .context("overlapping unwind records")? as usize;
        let len = a.pe.tail(data_rva)?.len().min(available).min(1 << 20);
        let data =
            a.pe.readonly_data(data_rva, len)
                .context("LSDA outside read-only data")?;
        let ranges = parse(
            data,
            g.range.end_rva - g.range.begin_rva,
            personality == "rust_eh_personality",
        )?;
        Ok(Some(ExceptionTable {
            dispatch_owner: None,
            c_scope: None,
            personality,
            handler_rva: h.target_rva,
            data_rva,
            ranges,
        }))
    }
}

struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}
impl Cursor<'_> {
    fn byte(&mut self) -> Result<u8> {
        let b = *self.data.get(self.pos).context("truncated LSDA")?;
        self.pos += 1;
        Ok(b)
    }
    fn leb(&mut self, signed: bool) -> Result<i64> {
        let mut value = 0i64;
        for shift in (0..35).step_by(7) {
            let b = self.byte()?;
            value |= i64::from(b & 127) << shift;
            if b & 128 == 0 {
                if signed && b & 64 != 0 {
                    value |= (-1i64) << (shift + 7)
                }
                return Ok(value);
            }
        }
        bail!("overlong LSDA integer")
    }
    fn unsigned(&mut self) -> Result<u32> {
        u32::try_from(self.leb(false)?).context("LSDA integer overflow")
    }
}

fn parse(data: &[u8], size: u32, rust: bool) -> Result<Vec<ProtectedRange>> {
    let mut c = Cursor { data, pos: 0 };
    ensure!(c.byte()? == 0xff, "explicit landing pad base");
    let stride = match c.byte()? {
        0xff => 0,
        0x00 => 8,
        0x9b => 4,
        _ => bail!("unsupported LSDA type encoding"),
    };
    let types = if stride == 0 {
        data.len()
    } else {
        let offset = c.unsigned()? as usize;
        c.pos
            .checked_add(offset)
            .filter(|v| *v <= data.len())
            .context("invalid type table base")?
    };
    ensure!(c.byte()? == 1, "unsupported call-site encoding");
    let len = c.unsigned()? as usize;
    let actions = c
        .pos
        .checked_add(len)
        .filter(|v| *v <= types)
        .context("invalid call-site table length")?;
    c.data = &data[..actions];
    let mut ranges = Vec::new();
    let mut last = 0;
    let mut starts = BTreeSet::new();
    while c.pos < actions {
        ensure!(ranges.len() < 16384, "LSDA range budget exceeded");
        let start = c.unsigned()?;
        let end = start
            .checked_add(c.unsigned()?)
            .context("call-site overflow")?;
        let landing = c.unsigned()?;
        let action = c.unsigned()?;
        ensure!(
            start >= last && end > start && end <= size && landing < size,
            "invalid protected range"
        );
        if action != 0 {
            ensure!(
                landing != 0 && stride != 0,
                "action without landing or type table"
            );
            starts.insert(actions + action as usize - 1);
        }
        ranges.push(ProtectedRange {
            start_offset: start,
            end_offset: end,
            landing_offset: (landing != 0).then_some(landing),
            action,
        });
        last = end;
    }
    // Follow signed action links, with a common budget across all sites.
    // No exception specifications, relocated type objects or inferred catches.
    let mut budget = 65536;
    let mut action_end = actions;
    let mut type_start = types;
    for mut pos in starts {
        let mut seen = BTreeSet::new();
        loop {
            ensure!(
                budget > 0 && pos >= actions && pos < type_start && seen.insert(pos),
                "invalid LSDA action chain"
            );
            budget -= 1;
            let mut row = Cursor {
                pos,
                data: &data[..type_start],
            };
            let signed = row.leb(true)?;
            // Rust treats a negative selector as a filter. No C++ exception
            // specification is dereferenced by the Rust personality.
            ensure!(signed >= 0 || rust, "unsupported exception specification");
            let filter = usize::try_from(signed.max(0))?;
            let link = row.pos;
            let next = isize::try_from(row.leb(true)?)?;
            action_end = action_end.max(row.pos);
            type_start = type_start.min(
                types
                    .checked_sub(filter.checked_mul(stride).context("type index overflow")?)
                    .context("invalid type index")?,
            );
            ensure!(action_end <= type_start, "overlapping type table");
            if next == 0 {
                break;
            }
            pos = link
                .checked_add_signed(next)
                .context("action link overflow")?;
        }
    }
    Ok(ranges)
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_lsda.rs"]
mod tests;

impl ExceptionTable {
    pub fn dispatch_only_for(&self, owner: u32, handler: u32) -> bool {
        self.dispatch_owner == Some((owner, handler)) && self.ranges.is_empty()
    }
}

impl HandlerIndex<'_, '_> {
    /// A fixed-slot SSA handler has no language table when the handler
    /// forwards only EXCEPTION_RECORD and CONTEXT. The callback itself is
    /// opaque and can resume context. Never turn this into ordinary CFG edges.
    pub fn dispatch_only(&self, g: &Graph) -> Result<ExceptionTable> {
        let info = g.exception.as_ref().context("no exception record")?;
        let h = info.handler.as_ref().context("no handler")?;
        ensure!(
            info.parents.is_empty() && h.dispatch && !h.unwind && h.owner_rva == g.range.begin_rva,
            "not a dispatch-only owner"
        );
        let a = self.analyzer;
        let record = a
            .map()
            .lookup(h.target_rva)
            .context("unrecorded dispatch handler")?;
        let u = record.unwind.as_ref().context("missing handler frame")?;
        ensure!(
            record.range.begin_rva == h.target_rva
                && u.handler_rva.is_none()
                && u.chain.is_none()
                && u.version == 1,
            "unexpected dispatch frame"
        );
        let bytes = a.code_bytes(h.target_rva, record.range.end_rva)?;
        let guard =
            a.pe.guard_dispatch_slot()
                .context("no declared dispatch slot")?;
        let (cookie, callback, external) = if u.stack_bytes == 56 && u.prologue_size == 4 {
            forwarder(bytes, h.target_rva, guard).context("unverified context forwarder")?
        } else {
            use crate::unwind::{Code, Operation};
            ensure!(
                u.stack_bytes == 72
                    && u.prologue_size == 5
                    && u.frame_register.is_none()
                    && matches!(
                        u.codes.as_slice(),
                        [
                            Code {
                                end_offset: 5,
                                op: Operation::Allocate { bytes: 64 }
                            },
                            Code {
                                end_offset: 1,
                                op: Operation::Push { register: 6 }
                            },
                        ]
                    ),
                "unexpected dispatch frame"
            );
            let (cookie, callback, checker) = saved_forwarder(bytes, h.target_rva, guard)
                .context("unverified saved-register forwarder")?;
            ensure!(
                a.checked_cookie_slot(checker)? == cookie,
                "mismatched dispatch cookie"
            );
            (cookie, callback, checker)
        };
        // Both addresses are runtime data locations. The callback can live
        // in zero-fill. Validate the complete mapped span without sampling it.
        for slot in [cookie, callback] {
            let last = slot.checked_add(7).context("dispatch slot overflow")?;
            ensure!(
                slot.is_multiple_of(8)
                    && a.map()
                        .headers
                        .section(slot)
                        .is_some_and(|s| !s.executable && s.contains(last)),
                "invalid dispatch data slot"
            );
        }
        a.code_bytes(
            external,
            external
                .checked_add(1)
                .context("invalid checker or failure address")?,
        )?;
        let unwind = g.range.unwind_rva.context("no dispatch record")?;
        let slots = a.pe.read(unwind, 4)?[2];
        let data_rva = unwind
            .checked_add(crate::unwind::trailer_offset(slots) as u32 + 4)
            .context("dispatch trailer overflow")?;
        Ok(ExceptionTable {
            dispatch_owner: Some((h.owner_rva, h.target_rva)),
            c_scope: None,
            personality: "win64-context-forwarder",
            handler_rva: h.target_rva,
            data_rva,
            ranges: vec![],
        })
    }
}

// Check every byte including the internal conditional branches. Only the
// RIP-relative displacements vary. No access to HandlerData via R9, no
// local landing pads. The indirect call stays unresolved.
fn forwarder(b: &[u8], pc: u32, guard: u32) -> Option<(u32, u32, u32)> {
    if b.len() != 98
        || b[..7] != [0x48, 0x83, 0xec, 0x38, 0x48, 0x8b, 0x05]
        || b[11..22]
            != [
                0x48, 0x31, 0xe0, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x05,
            ]
        || b[26..48]
            != [
                0x48, 0x85, 0xc0, 0x74, 0x2e, 0x48, 0x8d, 0x54, 0x24, 0x20, 0x48, 0x89, 0x0a, 0x4c,
                0x89, 0x42, 0x08, 0x48, 0x89, 0xd1, 0xff, 0x15,
            ]
        || b[52..63]
            != [
                0x48, 0x8b, 0x4c, 0x24, 0x30, 0x48, 0x31, 0xe1, 0x48, 0x8b, 0x15,
            ]
        || b[67..93]
            != [
                0x48, 0x39, 0xca, 0x75, 0x0c, 0x48, 0x83, 0xc4, 0x38, 0xc3, 0xb8, 1, 0, 0, 0, 0xeb,
                0xe0, 0x48, 0x8b, 0x4c, 0x24, 0x30, 0x48, 0x31, 0xe1, 0xe8,
            ]
        || b[97] != 0xcc
    {
        return None;
    }
    let target = |end: usize| {
        pc.checked_add(end as u32)?
            .checked_add_signed(i32::from_le_bytes(b[end - 4..end].try_into().ok()?))
    };
    let cookie = target(11)?;
    let callback = target(26)?;
    if target(52)? != guard || target(67)? != cookie || cookie == callback {
        return None;
    }
    Some((cookie, callback, target(97)?))
}

// The callback result survives the out-of-line cookie check in ESI.
// The null arm supplies ContinueSearch and joins the same check. Only
// the four PC-relative displacements vary, including the Guard CF slot.
fn saved_forwarder(b: &[u8], pc: u32, guard: u32) -> Option<(u32, u32, u32)> {
    if b.len() != 83
        || b[..8] != [0x56, 0x48, 0x83, 0xec, 0x40, 0x48, 0x8b, 0x05]
        || b[12..23]
            != [
                0x48, 0x31, 0xe0, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x8b, 0x05,
            ]
        || b[27..49]
            != [
                0x48, 0x85, 0xc0, 0x74, 0x2c, 0x48, 0x8d, 0x54, 0x24, 0x28, 0x48, 0x89, 0x0a, 0x4c,
                0x89, 0x42, 0x08, 0x48, 0x89, 0xd1, 0xff, 0x15,
            ]
        || b[53..64]
            != [
                0x89, 0xc6, 0x48, 0x8b, 0x4c, 0x24, 0x38, 0x48, 0x31, 0xe1, 0xe8,
            ]
        || b[68..]
            != [
                0x89, 0xf0, 0x48, 0x83, 0xc4, 0x40, 0x5e, 0xc3, 0xbe, 1, 0, 0, 0, 0xeb, 0xe4,
            ]
    {
        return None;
    }
    let target = |end: usize| {
        pc.checked_add(end as u32)?
            .checked_add_signed(i32::from_le_bytes(b[end - 4..end].try_into().ok()?))
    };
    let cookie = target(12)?;
    let callback = target(27)?;
    if target(53)? != guard || cookie == callback || [cookie, callback].contains(&guard) {
        return None;
    }
    Some((cookie, callback, target(68)?))
}

#[cfg(test)]
include!("../../../../tests/unit/core/cfg_lsda_direct.rs");

// C scope entries contain absolute image RVAs, unlike function-relative LSDA.
// Keep the original record immutable. Only the copy gets adjusted.
#[derive(Debug, Clone, Serialize)]
struct ScopeRecord {
    owner: u32,
    dispatch: bool,
    unwind: bool,
    #[serde(skip)]
    bytes: Vec<u8>,
    #[serde(skip)]
    cookie: Option<super::CookieHandler>,
    fields: Vec<usize>,
}

impl HandlerIndex<'_, '_> {
    /// Keep scope and cookie evidence together until the complete readonly
    /// record, including any GS descriptor, has passed the overlap check.
    pub fn static_c_table(
        &self,
        g: &Graph,
        stable: impl Fn(u32, u32) -> bool,
    ) -> Result<(Vec<super::Scope>, ExceptionTable)> {
        let (scopes, cookie) = self.analyzer.static_c_proof(g, stable)?;
        let h = g
            .exception
            .as_ref()
            .and_then(|e| e.handler.as_ref())
            .context("missing C handler")?;
        let table = self.c_table(g, h, &scopes, cookie)?;
        Ok((scopes, table))
    }

    fn c_table(
        &self,
        g: &Graph,
        h: &super::Handler,
        scopes: &[super::Scope],
        cookie: Option<super::CookieHandler>,
    ) -> Result<ExceptionTable> {
        let owner = g.range.begin_rva;
        let end = g.range.end_rva;
        ensure!(
            owner == h.owner_rva && (h.dispatch || h.unwind),
            "invalid C handler owner"
        );
        let unwind = g.range.unwind_rva.context("missing C unwind")?;
        let pe = &self.analyzer.pe;
        let trailer = crate::unwind::trailer_offset(pe.read(unwind, 4)?[2]);
        let data = trailer + 4;
        let size = data + 4 + 16 * scopes.len() + 4 * usize::from(cookie.is_some());
        let limit = unwind
            .checked_add(u32::try_from(size)?)
            .context("C record overflow")?;
        ensure!(
            self.records
                .range((
                    std::ops::Bound::Excluded(unwind),
                    std::ops::Bound::Excluded(limit)
                ))
                .next()
                .is_none(),
            "overlapping C records"
        );
        let bytes = pe
            .readonly_data(unwind, size)
            .context("C table outside readonly data")?
            .to_vec();
        ensure!(
            crate::pe::dword(&bytes[trailer..]) == h.target_rva
                && crate::pe::dword(&bytes[data..]) as usize == scopes.len(),
            "inconsistent C table"
        );
        let mut fields = vec![];
        let mut ranges = vec![];
        for (i, s) in scopes.iter().enumerate() {
            let pos = data + 4 + 16 * i;
            ensure!(
                owner <= s.begin_rva && s.begin_rva < s.end_rva && s.end_rva <= end,
                "nonlocal C scope"
            );
            fields.extend([pos, pos + 4]);
            let (landing_offset, action) = match s.action {
                super::ScopeAction::Except {
                    filter_rva,
                    landing_rva,
                } => {
                    ensure!(
                        h.dispatch && (owner..end).contains(&landing_rva),
                        "invalid C landing"
                    );
                    fields.push(pos + 12);
                    (Some(landing_rva - owner), filter_rva.unwrap_or(1))
                }
                super::ScopeAction::Finally { routine_rva } => {
                    ensure!(h.unwind, "finally without unwind");
                    (None, routine_rva)
                }
            };
            ensure!(!(owner..end).contains(&action), "embedded C funclet");
            ranges.push(ProtectedRange {
                start_offset: s.begin_rva - owner,
                end_offset: s.end_rva - owner,
                landing_offset,
                action,
            });
        }
        Ok(ExceptionTable {
            dispatch_owner: None,
            c_scope: Some(ScopeRecord {
                owner,
                dispatch: h.dispatch,
                unwind: h.unwind,
                cookie,
                bytes,
                fields,
            }),
            personality: if cookie.is_some() {
                "__GSHandlerCheck_SEH"
            } else {
                "__C_specific_handler"
            },
            handler_rva: h.target_rva,
            data_rva: unwind + data as u32,
            ranges,
        })
    }
}

impl ExceptionTable {
    /// The direct native C personality uses a four-RVA scope per entry
    /// and no GS trailer. Keep its original import thunk. The exception
    /// emitter rebases only the scope and landing RVAs in the copied record.
    pub fn native_v2_dispatch(&self, a: &Analyzer<'_>, graph: &Graph) -> Result<u32> {
        let record = self.c_scope.as_ref().context("missing C scope proof")?;
        let info = graph.exception.as_ref().context("missing C exception")?;
        let h = info.handler.as_ref().context("missing C handler")?;
        let slot = h.import_slot.context("missing C handler import")?;
        let owner = a.map().lookup(record.owner).context("missing C owner")?;
        let u = owner.unwind.as_ref().context("missing C unwind")?;
        let pc = h.target_rva;
        let end = pc.checked_add(6).context("C import overflow")?;
        let thunk = a.pe.rx_bytes(pc, end).context("mutable C import thunk")?;
        ensure!(
            a.map().headers.subsystem == 1
                && info.parents.is_empty()
                && graph.range.begin_rva == record.owner
                && graph.range.end_rva == owner.range.end_rva
                && graph.range.unwind_rva == Some(owner.range.unwind_rva)
                && u.version == 2
                && u.chain.is_none()
                && u.handler_rva == Some(pc)
                && u.exception_handler
                && !u.termination_handler
                && !u.epilogues.is_empty()
                && self.matches_c_handler(h)
                && record.dispatch
                && !record.unwind
                && record.cookie.is_none()
                && !self.ranges.is_empty()
                && self
                    .ranges
                    .iter()
                    .all(|s| s.landing_offset.is_some() && s.action == 1)
                && (pc..end).all(|rva| a.map().lookup(rva).is_none())
                && thunk.starts_with(&[0xff, 0x25])
                && super::cookie::relative(pc, thunk, 6)? == slot
                && slot.is_multiple_of(8)
                && a.pe.readonly_data(slot, 8).is_some()
                && a.imports().get(&slot).is_some_and(|name| name
                    .split_once('!')
                    .is_some_and(|(dll, symbol)| dll.eq_ignore_ascii_case("ntoskrnl.exe")
                        && symbol == "__C_specific_handler")),
            "invalid native v2 C dispatch"
        );
        let fields = a
            .cached_loader_fields()
            .context("missing C relocation evidence")?;
        let at = owner.range.unwind_rva;
        let limit = at
            .checked_add(u32::try_from(record.bytes.len())?)
            .context("C record overflow")?;
        ensure!(
            a.pe.readonly_data(at, record.bytes.len()) == Some(record.bytes.as_slice())
                && [(pc, end), (at, limit)].iter().all(|&(lo, hi)| !fields
                    .range(lo.saturating_sub(7)..hi)
                    .any(|(&p, &width)| p + width > lo)),
            "unstable native C evidence"
        );
        Ok(pc)
    }

    pub fn c_cookie(&self) -> Option<super::CookieHandler> {
        self.c_scope.as_ref()?.cookie
    }

    pub fn matches_c_handler(&self, h: &super::Handler) -> bool {
        self.c_scope.as_ref().is_some_and(|r| {
            r.owner == h.owner_rva
                && r.dispatch == h.dispatch
                && r.unwind == h.unwind
                && h.scopes.is_some()
                && h.target_rva == self.handler_rva
        })
    }
    pub fn relocated_unwind(&self, begin: u32) -> Result<Option<Vec<u8>>> {
        let Some(r) = &self.c_scope else {
            return Ok(None);
        };
        let mut bytes = r.bytes.clone();
        for &at in &r.fields {
            let offset = crate::pe::dword(&bytes[at..])
                .checked_sub(r.owner)
                .context("scope before owner")?;
            let addr = begin
                .checked_add(offset)
                .context("relocated scope overflow")?;
            bytes[at..at + 4].copy_from_slice(&addr.to_le_bytes());
        }
        Ok(Some(bytes))
    }
}
