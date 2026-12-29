//! Static unwind links and named Windows C scope tables.
use anyhow::{Context, Result, ensure};
use serde::Serialize;

use super::{Analyzer, Discovery, Issue, Resolution, RuntimeFunction};
use crate::{Function, pe::dword};

#[derive(Debug, Serialize)]
pub struct ExceptionInfo {
    /// From immediate enclosing fragment through the primary record.
    pub parents: Vec<RuntimeFunction>,
    pub handler: Option<Handler>,
}

#[derive(Debug, Serialize)]
pub struct Handler {
    pub owner_rva: u32,
    pub target_rva: u32,
    pub resolution: Resolution,
    pub dispatch: bool,
    pub unwind: bool,
    pub import_slot: Option<u32>,
    /// None means the language data is opaque. An empty C table is distinct.
    pub scopes: Option<Vec<Scope>>,
}

#[derive(Debug, Serialize)]
pub struct Scope {
    pub begin_rva: u32,
    pub end_rva: u32,
    pub action: ScopeAction,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ScopeAction {
    /// None represents the constant EXCEPTION_EXECUTE_HANDLER filter.
    Except {
        filter_rva: Option<u32>,
        landing_rva: u32,
    },
    Finally {
        routine_rva: u32,
    },
}

fn relative_fields<const N: usize>(
    pc: u32,
    bytes: &[u8],
    offsets: [usize; N],
    fingerprint: &str,
) -> Result<[u32; N]> {
    let mut normalized = bytes.to_vec();
    let mut targets = [0; N];
    for (target, start) in targets.iter_mut().zip(offsets) {
        let end = start + 4;
        let field = normalized
            .get_mut(start..end)
            .context("missing relative field")?;
        *target = pc
            .checked_add(u32::try_from(end)?)
            .and_then(|p| p.checked_add_signed(dword(field) as i32))
            .context("relative field overflow")?;
        field.fill(0);
    }
    ensure!(
        crate::sha256(&normalized) == fingerprint,
        "unrecognized static C implementation"
    );
    Ok(targets)
}

// GSHandlerCheck_SEH reads the cookie descriptor immediately after the last
// C scope. The only variable fields are calls to the checker and C personality.
fn gs_c_calls(pc: u32, body: &[u8]) -> Result<[u32; 2]> {
    relative_fields(
        pc,
        body,
        [62, 102],
        "5b21fdc0d64890502140eb0a5a61ab76f5bff0ab7003a8e74577f830886c5b6f",
    )
}

// The native variant saves R12, doubles the scope count then indexes
// by eight, and selects the dispatch or unwind bit from the trailing
// descriptor. Only the two direct call displacements may differ.
pub(super) fn native_gs_calls(pc: u32, body: &[u8]) -> Result<[u32; 2]> {
    relative_fields(
        pc,
        body,
        [62, 113],
        "24da77c4ec2797b523970adcbcb6f71c15c4b017f2ffc6ce19468d9950bf6d15",
    )
}

fn noexcept_c_calls(pc: u32, code: &[u8]) -> Result<[u32; 3]> {
    let [inner, first, second, terminate] = relative_fields(
        pc,
        code,
        [17, 52, 61, 70],
        "19be3d4cb96b07dce0676566261c14fea6751e4e7091a6512c6e68a7eea3b2a7",
    )?;
    ensure!(
        first == second && inner != first && first != terminate && inner != terminate,
        "inconsistent noexcept C calls"
    );
    Ok([inner, first, terminate])
}

fn gs_c_import(label: &str) -> bool {
    let Some((dll, "__C_specific_handler")) = label.split_once('!') else {
        return false;
    };
    dll.eq_ignore_ascii_case("vcruntime140.dll") || dll.eq_ignore_ascii_case("ntoskrnl.exe")
}

fn gs_c_slot(scopes: &[Scope], descriptor: u32, stack: u64) -> Result<u32> {
    let slot = descriptor & !7;
    let modes = scopes.iter().fold(0, |flags, s| {
        flags
            | match s.action {
                ScopeAction::Except { .. } => 1,
                ScopeAction::Finally { .. } => 2,
            }
    });
    ensure!(
        modes != 0 && descriptor & 7 == modes && u64::from(slot) + 8 <= stack,
        "invalid GS C descriptor"
    );
    Ok(slot)
}

// Older native C handlers call an import thunk rather than using an
// indirect call in the dispatch loop. Only a named kernel unwind import
// in the exact RIP-relative slot is evidence for that transfer.
fn native_unwind_slot(pc: u32, thunk: &[u8]) -> Result<u32> {
    ensure!(
        matches!(thunk, [0xff, 0x25, _, _, _, _]),
        "unexpected native C unwind thunk"
    );
    let slot = super::cookie::relative(pc, thunk, 6)?;
    ensure!(slot.is_multiple_of(8), "unaligned native C unwind slot");
    Ok(slot)
}

fn native_unwind_import(label: &str) -> bool {
    matches!(label.split_once('!'), Some((dll, "RtlUnwindEx")) if dll.eq_ignore_ascii_case("ntoskrnl.exe"))
}

const NOTIFY_STUB: [u8; 24] = [
    0x48, 0x89, 0x4c, 0x24, 8, 0x48, 0x89, 0x54, 0x24, 24, 0x44, 0x89, 0x44, 0x24, 16, 0x49, 0xc7,
    0xc1, 0x20, 5, 0x93, 0x19, 0xeb, 8,
];

// The static C personality calls RtlUnwindEx through an ordinary IAT
// slot. Match the exact import contract without following the slot.
fn c_unwind_import(label: &str) -> bool {
    let Some((dll, "RtlUnwindEx")) = label.split_once('!') else {
        return false;
    };
    dll.eq_ignore_ascii_case("kernel32.dll")
        || dll.eq_ignore_ascii_case("ntdll.dll")
        || dll.eq_ignore_ascii_case("api-ms-win-core-rtlsupport-l1-1-0.dll")
}

// The guarded CRT checks CONTEXT.Rsp against the thread stack bounds
// when the Guard CF check slot differs from its default return stub.
// Only the RIP-relative slot and default stub references vary.
fn guarded_context(pc: u32, code: &[u8]) -> Result<[u32; 2]> {
    relative_fields(
        pc,
        code,
        [3, 10],
        "6b235973d586f4efb8193017307a6f3b4db629295eb3791871c1bedaf20eb0f9",
    )
}

impl Analyzer<'_> {
    pub(super) fn exception_info(
        &self,
        f: &Function,
        index: &Discovery,
        issues: &mut Vec<Issue>,
    ) -> Result<ExceptionInfo> {
        let local = f.unwind.as_ref().context("missing unwind info")?;
        let chain = match local.chain {
            Some(parent) => crate::analysis::unwind_parents(&self.pe, f.range, parent)?,
            None => Vec::new(),
        };
        let (primary, info) = chain.last().map_or((f.range, local), |(r, u)| (*r, u));
        let parents = chain.iter().map(|(r, _)| *r).collect();
        let Some(target_rva) = info.handler_rva else {
            return Ok(ExceptionInfo {
                parents,
                handler: None,
            });
        };
        let (resolution, _) = index.classify(&self.map, target_rva);
        ensure!(
            resolution != Resolution::InsideInstruction,
            "handler {target_rva:#x} lies inside an instruction"
        );
        // FF 25 disp32 is a six-byte RIP-relative indirect jump (optionally
        // reached through a verified direct-jump forwarding chain). A wrapper,
        // symbol near the target, or matching flag alone cannot select a language.
        let import_slot = self.forwarding_end(target_rva).ok().and_then(|pc| {
            let valid = if pc == target_rva {
                matches!(
                    resolution,
                    Resolution::OtherRange
                        | Resolution::OtherInstruction
                        | Resolution::InferredEntry
                )
            } else {
                index.classify(&self.map, pc).0 != Resolution::InsideInstruction
            };
            let code = self.pe.code(pc, pc.checked_add(6)?).ok()?;
            if !valid || !code.starts_with(&[0xff, 0x25]) {
                return None;
            }
            let slot = pc
                .checked_add(6)?
                .checked_add_signed(dword(&code[2..]) as i32)?;
            self.imports.contains_key(&slot).then_some(slot)
        });
        let is_c_symbol = |symbol: &str| {
            matches!(
                symbol,
                "__C_specific_handler" | "__C_specific_handler_noexcept"
            )
        };
        let is_c = import_slot
            .and_then(|slot| self.imports.get(&slot))
            .is_some_and(|name| {
                name.split_once('!')
                    .is_some_and(|(_, symbol)| is_c_symbol(symbol))
            });
        let exported_c = import_slot.is_none()
            && self
                .map
                .exports
                .get(&target_rva)
                .is_some_and(|names| names.len() == 1 && is_c_symbol(&names[0]))
            && self
                .map
                .lookup(target_rva)
                .is_some_and(|f| f.range.begin_rva == target_rva);
        let scopes = if is_c || exported_c {
            let count = self.pe.read(primary.unwind_rva, 4)?[2];
            let data_rva = primary
                .unwind_rva
                .checked_add(crate::unwind::trailer_offset(count) as u32 + 4)
                .context("handler data RVA overflow")?;
            match self.c_scopes(data_rva, index) {
                Ok(scopes) => Some(scopes),
                Err(e) => {
                    issues.push(Issue {
                        at_rva: data_rva,
                        reason: format!("invalid C scope table: {e:#}"),
                    });
                    None
                }
            }
        } else {
            None
        };
        Ok(ExceptionInfo {
            parents,
            handler: Some(Handler {
                owner_rva: primary.begin_rva,
                target_rva,
                resolution,
                dispatch: info.exception_handler,
                unwind: info.termination_handler,
                import_slot,
                scopes,
            }),
        })
    }

    /// Recognize the statically linked x64 C personality only on a private
    /// relocation walk. Ordinary discovery keeps unknown language data opaque.
    pub fn static_c_scopes(&self, g: &super::Graph) -> Result<Vec<Scope>> {
        let fields = self.loader_fields()?;
        self.static_c_scopes_checked(g, |pc, end| {
            !fields
                .range(pc.saturating_sub(7)..end)
                .any(|(&r, &w)| r + w > pc)
        })
    }

    /// Reuse the structural walk's relocation index for every matched code span.
    pub fn static_c_scopes_checked(
        &self,
        g: &super::Graph,
        stable: impl Fn(u32, u32) -> bool,
    ) -> Result<Vec<Scope>> {
        let (scopes, cookie) = self.static_c_proof(g, stable)?;
        ensure!(
            cookie.is_none(),
            "GS C scopes require the complete unwind record"
        );
        Ok(scopes)
    }

    pub(super) fn static_c_proof(
        &self,
        g: &super::Graph,
        stable: impl Fn(u32, u32) -> bool,
    ) -> Result<(Vec<Scope>, Option<super::CookieHandler>)> {
        let info = g.exception.as_ref().context("missing exception record")?;
        let h = info.handler.as_ref().context("missing C personality")?;
        let owner = self.map.lookup(h.owner_rva).context("missing C owner")?;
        let u = owner.unwind.as_ref().context("missing C unwind")?;
        let pc = h.target_rva;
        ensure!(
            info.parents.is_empty()
                && h.scopes.is_none()
                && h.import_slot.is_none()
                && owner.range.begin_rva == h.owner_rva
                && g.range.begin_rva == h.owner_rva
                && owner.range.end_rva == g.range.end_rva
                && Some(owner.range.unwind_rva) == g.range.unwind_rva
                && u.chain.is_none()
                && matches!(u.version, 1 | 2)
                && u.handler_rva == Some(pc)
                && u.exception_handler == h.dispatch
                && u.termination_handler == h.unwind
                && (h.dispatch || h.unwind),
            "not a static C owner"
        );
        let rx = |start: u32, size: u32| self.pe.rx_bytes(start, start.checked_add(size)?);
        let wrapper = self.map.lookup(pc).context("missing personality record")?;
        let native_wrapper = pc.checked_add(148) == Some(wrapper.range.end_rva);
        // WDF executables may carry the GUI subsystem tag. Require both
        // framework imports and bind the handler to the kernel separately.
        let wdf = u.version == 2
            && self.map.headers.subsystem == 2
            && !self.map.headers.dll
            && ["WdfVersionBind", "WdfVersionUnbind"]
                .iter()
                .all(|&symbol| {
                    self.imports.iter().any(|(&slot, label)| {
                        label.split_once('!').is_some_and(|(dll, name)| {
                            dll.eq_ignore_ascii_case("WDFLDR.SYS") && name == symbol
                        }) && slot.is_multiple_of(8)
                            && self.pe.readonly_data(slot, 8).is_some()
                            && slot.checked_add(8).is_some_and(|end| stable(slot, end))
                    })
                });
        let (pc, cookie_rva) = if u.version == 2 {
            ensure!(
                (self.map.headers.subsystem == 1 || wdf)
                    && h.dispatch
                    && h.unwind
                    && u.frame_register.is_none()
                    && !u.epilogues.is_empty()
                    && wrapper.range.begin_rva == pc
                    && pc.checked_add(133) == Some(wrapper.range.end_rva)
                    && stable(pc, wrapper.range.end_rva),
                "unverified v2 GS C wrapper"
            );
            let [helper, dispatch] = gs_c_calls(pc, rx(pc, 133).context("missing GS C code")?)?;
            ensure!(
                rx(dispatch, 2) == Some(&[0xff, 0x25]),
                "expected v2 GS C import"
            );
            let at = owner.range.unwind_rva;
            let data = crate::unwind::trailer_offset(self.pe.read(at, 4)?[2]) + 4;
            let n = dword(
                self.pe
                    .read(at.checked_add(data as u32).context("C table overflow")?, 4)?,
            ) as usize;
            ensure!((1..=4096).contains(&n), "invalid v2 GS C count");
            let slot = self.v2_cookie_slot(
                at,
                data + 4 + 16 * n + 4,
                super::cookie::V2Wrapper::CScope(pc),
                helper,
            )?;
            (dispatch, Some(slot))
        } else if native_wrapper {
            ensure!(
                self.map.headers.subsystem == 1
                    && h.dispatch
                    && h.unwind
                    && u.frame_register.is_none()
                    && wrapper.range.begin_rva == pc
                    && wrapper.unwind.is_some()
                    && stable(pc, wrapper.range.end_rva)
                    && self.pe.readonly_data(wrapper.range.unwind_rva, 24)
                        == Some(&[
                            1, 25, 10, 0, 25, 0x74, 9, 0, 25, 0x64, 8, 0, 25, 0x54, 7, 0, 25, 0x34,
                            6, 0, 25, 0x32, 21, 0xc0,
                        ])
                    && stable(
                        wrapper.range.unwind_rva,
                        wrapper
                            .range
                            .unwind_rva
                            .checked_add(24)
                            .context("native GS frame overflow")?
                    ),
                "unverified native GS C wrapper"
            );
            let [helper, dispatch] =
                native_gs_calls(pc, rx(pc, 148).context("missing native GS C code")?)?;
            self.native_c_personality(dispatch, &stable)?;
            (dispatch, Some(self.native_gs_tail(helper)?))
        } else if pc.checked_add(133) == Some(wrapper.range.end_rva) {
            ensure!(
                h.dispatch
                    && h.unwind
                    && u.frame_register.is_none()
                    && wrapper.range.begin_rva == pc
                    && stable(pc, wrapper.range.end_rva)
                    && self.pe.readonly_data(wrapper.range.unwind_rva, 24)
                        == Some(&[
                            1, 25, 10, 0, 25, 0x74, 9, 0, 25, 0x64, 8, 0, 25, 0x54, 7, 0, 25, 0x34,
                            6, 0, 25, 0x32, 21, 0xe0
                        ]),
                "unverified GS C wrapper"
            );
            let [helper, dispatch] = gs_c_calls(pc, rx(pc, 133).context("missing GS C code")?)?;
            // The direct tail checker and the comparison must both stay at their
            // verified addresses. cookie_common checks the complete instruction
            // sequences including the failure branch and cookie global.
            let exact = |start: u32, size: u32| -> Result<&[u8]> {
                let code = rx(start, size).context("missing GS C helper")?;
                ensure!(
                    stable(start, start + size)
                        && self.map.lookup(start).is_some_and(
                            |r| r.range.begin_rva == start && r.range.end_rva == start + size
                        ),
                    "unstable GS C helper"
                );
                Ok(code)
            };
            let tail = exact(helper, 91)?;
            ensure!(tail[86] == 0xe9, "invalid GS C transfer");
            let compare = super::cookie::relative(helper, tail, 91)?;
            let size = if rx(compare, 8).context("missing GS comparison")?[7] == 0xf2 {
                33
            } else {
                30
            };
            let cmp = exact(compare, size)?;
            ensure!(
                cmp.starts_with(&[0x48, 0x3b, 0x0d]),
                "indirect GS C comparison"
            );
            (dispatch, Some(self.cookie_common(helper)?))
        } else {
            (pc, None)
        };
        if cookie_rva.is_none()
            && h.dispatch
            && !h.unwind
            && matches!(wrapper.range.end_rva.checked_sub(pc), Some(343 | 366))
        {
            self.native_c_personality(pc, &stable)?;
        } else if cookie_rva.is_some() && rx(pc, 2) == Some(&[0xff, 0x25]) {
            let thunk = rx(pc, 6).context("missing C import stub")?;
            let slot = super::cookie::relative(pc, thunk, 6)?;
            ensure!(
                stable(pc, pc + 6)
                    && self.map.lookup(pc).is_none()
                    && (!wdf
                        || ((pc..pc + 6).all(|r| self.map.lookup(r).is_none())
                            && stable(slot, slot.checked_add(8).context("GS import overflow")?)))
                    && self.discovery()?.classify(&self.map, pc).0 != Resolution::InsideInstruction
                    && slot.is_multiple_of(8)
                    && self.pe.readonly_data(slot, 8).is_some()
                    && self.imports.get(&slot).is_some_and(|s| gs_c_import(s)
                        && (!wdf
                            || s.split_once('!')
                                .is_some_and(|(dll, _)| dll.eq_ignore_ascii_case("ntoskrnl.exe")))),
                "unverified GS C import"
            );
        } else if pc.checked_add(75) == Some(wrapper.range.end_rva) && h.dispatch && h.unwind {
            let inner = self.noexcept_c_dispatch(pc, &stable)?;
            self.static_c_personality(inner, &stable)?;
        } else if !native_wrapper {
            self.static_c_personality(pc, &stable)?;
        }
        let at = owner.range.unwind_rva;
        let count = self.pe.read(at, 4)?[2];
        let data = at
            .checked_add(crate::unwind::trailer_offset(count) as u32 + 4)
            .context("scope overflow")?;
        let scopes = self.c_scopes(data, self.discovery()?)?;
        ensure!(!scopes.is_empty(), "empty static C scope table");
        if wdf {
            ensure!(
                scopes.iter().all(|s| matches!(
                    s.action,
                    ScopeAction::Except {
                        filter_rva: None,
                        ..
                    }
                )),
                "expected constant kernel C filters"
            );
        }
        let cookie = if let Some(cookie_rva) = cookie_rva {
            let trailer = data
                .checked_add(4 + 16 * u32::try_from(scopes.len())?)
                .context("GS C descriptor overflow")?;
            let descriptor = dword(
                self.pe
                    .readonly_data(trailer, 4)
                    .context("missing GS C descriptor")?,
            );
            Some(super::CookieHandler {
                handler_rva: h.target_rva,
                cookie_rva,
                slot: gs_c_slot(&scopes, descriptor, u.stack_bytes)?,
            })
        } else {
            None
        };
        Ok((scopes, cookie))
    }

    // The two native runtime variants use the ordinary four-RVA C
    // scope format. Recognize the complete handler and its unwind frame
    // together. Only dispatch-only owners use this path.
    fn native_c_personality(&self, pc: u32, stable: &impl Fn(u32, u32) -> bool) -> Result<()> {
        let record = self.map.lookup(pc).context("missing native C handler")?;
        let end = record.range.end_rva;
        ensure!(
            self.map.headers.subsystem == 1
                && record.range.begin_rva == pc
                && stable(pc, end)
                && record.unwind.as_ref().is_some_and(|u| u.version == 1
                    && u.handler_rva.is_none()
                    && u.chain.is_none()),
            "unverified native C handler"
        );
        let rx = |start: u32, size: u32| self.pe.rx_bytes(start, start.checked_add(size)?);
        let code = self.pe.rx_bytes(pc, end).context("missing native C code")?;
        let (thunk, frame): (u32, &[u8]) = match code.len() {
            343 => {
                let [unwind] = relative_fields(
                    pc,
                    code,
                    [207],
                    "54699bb24e69bdad34b04763fac10f37fb932d8a2af44170d6e446984927bac5",
                )?;
                (
                    unwind,
                    &[
                        1, 36, 9, 0, 36, 0x82, 32, 0xf0, 30, 0xe0, 28, 0xd0, 26, 0xc0, 24, 0x70,
                        23, 0x60, 22, 0x50, 21, 0x30, 0, 0,
                    ],
                )
            }
            366 => {
                let [notify, unwind, resume] = relative_fields(
                    pc,
                    code,
                    [162, 200, 205],
                    "612fbe2690c0013f9b9d891e5a2a36c8b1f13200af2b562a3bb1510ce5fb51b7",
                )?;
                ensure!(
                    rx(notify, 24) == Some(&NOTIFY_STUB)
                        && notify.checked_add(32).and_then(|p| rx(p, 1)) == Some(&[0xc3])
                        && stable(notify, notify + 33)
                        && rx(resume, 1) == Some(&[0xc3])
                        && stable(resume, resume + 1),
                    "unverified native C helpers"
                );
                (
                    unwind,
                    &[
                        1, 32, 12, 0, 32, 0x64, 17, 0, 32, 0x54, 16, 0, 32, 0x34, 14, 0, 32, 0x72,
                        28, 0xf0, 26, 0xe0, 24, 0xd0, 22, 0xc0, 20, 0x70,
                    ],
                )
            }
            _ => anyhow::bail!("unexpected native C extent"),
        };
        let slot = native_unwind_slot(
            thunk,
            rx(thunk, 6).context("missing native C unwind thunk")?,
        )?;
        ensure!(
            self.pe.readonly_data(record.range.unwind_rva, frame.len()) == Some(frame)
                && stable(thunk, thunk + 6)
                && self.map.lookup(thunk).is_none()
                && self.discovery()?.classify(&self.map, thunk).0 != Resolution::InsideInstruction
                && self.pe.readonly_data(slot, 8).is_some()
                && self
                    .imports
                    .get(&slot)
                    .is_some_and(|label| native_unwind_import(label)),
            "unverified native C frame or unwind import"
        );
        Ok(())
    }

    // A statically linked noexcept adapter forwards the original dispatcher
    // context to the C personality before handling an escaping C++ exception.
    // Keep the wrapper as the handler in the unwind record. Only the verified
    // inner routine establishes the format of the scope table.
    fn noexcept_c_dispatch(&self, pc: u32, stable: &impl Fn(u32, u32) -> bool) -> Result<u32> {
        let body = |at: u32, size: u32, unwind: &[u8]| {
            let record = self.map.lookup(at).context("missing C adapter record")?;
            let end = at.checked_add(size).context("C adapter overflow")?;
            let data = record.range.unwind_rva;
            ensure!(
                record.range.begin_rva == at
                    && record.range.end_rva == end
                    && record.unwind.is_some()
                    && stable(at, end)
                    && data
                        .checked_add(u32::try_from(unwind.len())?)
                        .is_some_and(|limit| stable(data, limit))
                    && self.pe.readonly_data(data, unwind.len()) == Some(unwind),
                "unverified C adapter frame"
            );
            self.pe.rx_bytes(at, end).context("missing C adapter code")
        };
        let code = body(pc, 75, &[1, 10, 4, 0, 10, 0x34, 6, 0, 10, 0x32, 6, 0x70])?;
        let [inner, state, terminate] = noexcept_c_calls(pc, code)?;
        let lookup = body(state, 25, &[1, 4, 1, 0, 4, 0x42, 0, 0])?;
        let [data, fail] = relative_fields(
            state,
            lookup,
            [5, 20],
            "5f121f53039da03c781d92022314e91c257e5d0649b6709478e73fccc07e757c",
        )?;
        let stop = body(terminate, 42, &[0x19, 4, 1, 0, 4, 0x42, 0, 0])?;
        let [runtime, dispatch, abort] = relative_fields(
            terminate,
            stop,
            [5, 30, 37],
            "8f809a66d47f568badbe50bdf3cd2d6078e7fc939cd45ad9db2efadbc0b67b9b",
        )?;
        let entry = |at| {
            self.map.lookup(at).is_some_and(|r| {
                r.range.begin_rva == at
                    && r.unwind.is_some()
                    && stable(at, r.range.end_rva)
                    && self.pe.rx_bytes(at, r.range.end_rva).is_some()
            })
        };
        // The load configuration names the same read-only slot as the
        // indirect call. Its contents are a loader-relocated VA. No runtime
        // target or byte stability of the stored pointer is assumed.
        ensure!(
            fail == abort
                && entry(fail)
                && entry(runtime)
                && entry(data)
                && self.pe.xfg_dispatch_slot() == Some(dispatch)
                && self
                    .map
                    .lookup(terminate)
                    .and_then(|r| r.unwind.as_ref())
                    .and_then(|u| u.handler_rva)
                    == Some(pc),
            "unverified C adapter helpers"
        );
        Ok(inner)
    }

    fn static_c_personality(&self, pc: u32, stable: &impl Fn(u32, u32) -> bool) -> Result<()> {
        let rx = |start: u32, size: u32| self.pe.rx_bytes(start, start.checked_add(size)?);
        let record = self.map.lookup(pc).context("missing personality record")?;
        let end = record.range.end_rva;
        let size = end.checked_sub(pc).context("invalid static C range")?;
        let (context_field, fingerprint) = match size {
            507 => (
                58,
                "9f36b39dd794633c5efdd8aa8ad326e96ed5bde220489be876d1e1dfa95c7a2f",
            ),
            503 => (
                44,
                "93e6237cf263dc386c97e17edc5aea9e4914b3a59dfca7fd6f18cb674293ad1f",
            ),
            523 => (
                44,
                "2c217e02c220ca0967579d9d93e1a087ba0316e87584b27fce0ac7a3d19fee32",
            ),
            _ => anyhow::bail!("unverified static C size"),
        };
        let bytes = rx(pc, size).context("missing static C code")?;
        ensure!(
            record.range.begin_rva == pc
                && stable(pc, end)
                && record.unwind.as_ref().is_some_and(|v| v.version == 1
                    && v.chain.is_none()
                    && v.handler_rva.is_none())
                && self.pe.readonly_data(record.range.unwind_rva, 28)
                    == Some(&[
                        1, 28, 12, 0, 28, 0x64, 16, 0, 28, 0x54, 15, 0, 28, 0x34, 14, 0, 28, 0x72,
                        24, 0xf0, 22, 0xe0, 20, 0xd0, 18, 0xc0, 16, 0x70
                    ]),
            "unverified static C frame"
        );
        // Match the complete scope traversal, including the two distinct
        // dispatch and unwind loops. Only the eight rel32 fields may vary.
        let [
            context,
            test,
            address,
            check,
            callback,
            notify,
            unwind,
            resume,
        ] = relative_fields(
            pc,
            bytes,
            [context_field, 178, 188, 193, 211, 232, 273, 278],
            fingerprint,
        )?;
        let context_stub = if size == 507 {
            context
        } else {
            let code = rx(context, 55).context("missing C context check")?;
            let [slot, stub] = guarded_context(context, code)?;
            ensure!(
                stable(context, context + 55)
                    && self.pe.guard_check_slot() == Some(slot)
                    && self.map.headers.preferred_base.checked_add(u64::from(stub))
                        == Some(u64::from_le_bytes(self.pe.read(slot, 8)?.try_into()?))
                    && rx(stub, 3).is_some()
                    && stable(stub, stub + 3),
                "unverified C context check"
            );
            stub
        };
        ensure!(
            self.imports
                .get(&unwind)
                .is_some_and(|s| c_unwind_import(s)),
            "unverified C unwind import"
        );
        // The compare has a trailing imm8 after its displacement.
        ensure!(
            test.checked_add(1) == Some(address)
                && address == callback
                && address.is_multiple_of(8)
                && self
                    .map
                    .headers
                    .section(address)
                    .is_some_and(|s| !s.executable
                        && (address - s.rva)
                            .checked_add(8)
                            .is_some_and(|n| n <= s.size()))
                && rx(context_stub, 3) == Some(&[0xc2, 0, 0])
                && rx(resume, 1) == Some(&[0xc3])
                && rx(notify, 24) == Some(&NOTIFY_STUB)
                && notify.checked_add(32).and_then(|p| rx(p, 1)) == Some(&[0xc3]),
            "unknown static C helpers"
        );
        let helper = rx(check, 77).context("missing C section check")?;
        let [base, headers, section] = relative_fields(
            check,
            helper,
            [16, 24, 42],
            "7c3dfe3b289351b89f379e4963f585af46b338f98805968700ff8d8c37c2595b",
        )?;
        ensure!(
            base == 0
                && rx(headers, 1).is_some()
                && rx(section, 1).is_some()
                && self
                    .map
                    .lookup(check)
                    .is_some_and(|r| r.range.begin_rva == check && r.range.end_rva == check + 77),
            "unverified C section check"
        );
        Ok(())
    }

    fn c_scopes(&self, at: u32, index: &Discovery) -> Result<Vec<Scope>> {
        let count = dword(self.pe.read(at, 4)?) as usize;
        ensure!(count <= 4096, "scope count {count} exceeds limit");
        let bytes = self.pe.read(at, 4 + count * 16)?;
        let executable = |target: u32| -> Result<()> {
            self.pe
                .code(target, target.checked_add(1).context("scope target wraps")?)?;
            ensure!(
                index.classify(&self.map, target).0 != Resolution::InsideInstruction,
                "scope target {target:#x} lies inside an instruction"
            );
            Ok(())
        };
        let mut scopes = Vec::with_capacity(count);
        for row in bytes[4..].as_chunks::<16>().0 {
            let begin_rva = dword(row);
            let end_rva = dword(&row[4..]);
            self.pe
                .code(begin_rva, end_rva)
                .context("invalid protected span")?;
            let routine = dword(&row[8..]);
            let landing_rva = dword(&row[12..]);
            let action = if landing_rva == 0 {
                executable(routine)?;
                ScopeAction::Finally {
                    routine_rva: routine,
                }
            } else {
                executable(landing_rva)?;
                let filter_rva = if routine == 1 {
                    None
                } else {
                    executable(routine)?;
                    Some(routine)
                };
                ScopeAction::Except {
                    filter_rva,
                    landing_rva,
                }
            };
            scopes.push(Scope {
                begin_rva,
                end_rva,
                action,
            });
        }
        Ok(scopes)
    }
}

// Only the zero-mode tail of _exit qualifies. Calling the shared routine
// directly, or with the other mode, can return normally.
fn exit_thunk(pc: u32, code: &[u8]) -> Option<u32> {
    let [0x45, 0x33, 0xc0, 0x41, 0x8d, 0x50, 2, 0xe9, offset @ ..] = code else {
        return None;
    };
    pc.checked_add(12)?
        .checked_add_signed(i32::from_le_bytes(offset.try_into().ok()?))
}

fn exit_actions(pc: u32, scopes: &[Scope]) -> Option<(u32, u32)> {
    let [catch, cleanup] = scopes else {
        return None;
    };
    let ScopeAction::Except {
        filter_rva: Some(filter),
        landing_rva,
    } = catch.action
    else {
        return None;
    };
    let ScopeAction::Finally { routine_rva } = cleanup.action else {
        return None;
    };
    ((catch.begin_rva, catch.end_rva, landing_rva)
        == (
            pc.checked_add(0x97)?,
            pc.checked_add(0xf5)?,
            pc.checked_add(0x134)?,
        )
        && (cleanup.begin_rva, cleanup.end_rva) == (pc.checked_add(0x7b)?, pc.checked_add(0x13a)?))
        .then_some((filter, routine_rva))
}

impl Analyzer<'_> {
    /// Resolve a static CRT `_exit` thunk to the final IAT slot.
    /// The caller must verify the final import. The shared body itself is
    /// never an unconditional no-return callee.
    pub fn static_exit_slot(&self, entry: u32) -> Option<u32> {
        let limit = entry.checked_add(12)?;
        let pc = exit_thunk(entry, self.rx_code_bytes(entry, limit)?)?;
        let fields = self.cached_loader_fields()?;
        let stable = |start: u32, end: u32| {
            !fields
                .range(start.saturating_sub(7)..end)
                .any(|(&r, &w)| r + w > start)
        };
        if !stable(entry, limit) || (entry..limit).any(|p| self.map.lookup(p).is_some()) {
            return None;
        }
        let exact = |at: u32, size: u32, header: &[u8]| {
            let end = at.checked_add(size)?;
            let row = self.map.lookup(at)?;
            let unwind = row.range.unwind_rva;
            (row.range.begin_rva == at
                && row.range.end_rva == end
                && row.unwind.is_some()
                && stable(at, end)
                && stable(
                    unwind,
                    unwind.checked_add(u32::try_from(header.len()).ok()?)?,
                )
                && self.pe.readonly_data(unwind, header.len()) == Some(header))
            .then(|| self.rx_code_bytes(at, end))?
        };
        // mov esi,r8d saves the mode in a Win64 nonvolatile register.
        // Every ordinary path to the sole RET passes test esi,esi / jne
        // at +0x144. With ESI zero the only successor calls the exit
        // helper. Normalize only RIP-relative operands and call rel32s.
        let code = exact(
            pc,
            364,
            &[
                0x19, 25, 10, 0, 25, 0xe4, 9, 0, 25, 0x74, 8, 0, 25, 0x64, 7, 0, 25, 0x34, 6, 0,
                25, 0x32, 21, 0xf0,
            ],
        )?;
        let refs = relative_fields(
            pc,
            code,
            [
                42, 108, 118, 125, 147, 158, 183, 205, 221, 235, 240, 252, 259, 264, 271, 278, 283,
                290, 302, 309, 320, 332,
            ],
            "72e4f213507756039ca63ee7ec11c16d482e0a03943870c2c77b43333e3f8fdd",
        )
        .ok()?;
        let helper = refs[21];
        // The sole exception landing also precedes the ESI test. Verify
        // the entire static C personality and read-only scope record.
        let g = self.survey_graph(pc).ok()?;
        let at = g.range.unwind_rva?;
        let (scopes, _) = super::HandlerIndex::new(self)
            .static_c_table(&g, stable)
            .ok()?;
        let (filter, cleanup) = exit_actions(pc, &scopes)?;
        if !stable(at, at.checked_add(64)?) {
            return None;
        }
        // The filter only compares the exception code. The finally
        // action releases the same lock as the ordinary exit path.
        let frame = &[1, 6, 2, 0, 6, 0x32, 2, 0x50];
        let [test] = relative_fields(
            filter,
            exact(filter, 27, frame)?,
            [15],
            "628bf1c1ca71b4f794b0ce60f71612da19a950cdee207f6a643bb11af07fcbbf",
        )
        .ok()?;
        let [release] = relative_fields(
            cleanup,
            exact(cleanup, 25, frame)?,
            [20],
            "7d7ea687caece95d927e4354e04eaefa9ae2fe194f46f0ee644e9ed6e33bcf5c",
        )
        .ok()?;
        let end = test.checked_add(12)?;
        if release != refs[20]
            || !stable(test, end)
            || self.rx_code_bytes(test, end)?
                != [
                    0x33, 0xc0, 0x81, 0xf9, 0x63, 0x73, 0x6d, 0xe0, 0x0f, 0x94, 0xc0, 0xc3,
                ]
        {
            return None;
        }
        // The helper has no RET. Even if its earlier calls all return,
        // every path reaches the final RIP-relative call at +0x42.
        let body = exact(helper, 73, &[1, 6, 2, 0, 6, 0x32, 2, 0x30])?;
        let [_, _, _, _, slot] = relative_fields(
            helper,
            body,
            [9, 42, 53, 60, 68],
            "0ac04df84f30e1492250867c3df2e2c13cf22edcb7615abe0255d3203f05170b",
        )
        .ok()?;
        if !slot.is_multiple_of(8)
            || !stable(slot, slot.checked_add(8)?)
            || self.pe.readonly_data(slot, 8).is_none()
        {
            return None;
        }
        Some(slot)
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_static_c.rs"]
mod tests;
