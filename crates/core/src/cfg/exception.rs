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
                && u.version == 1
                && u.handler_rva == Some(pc)
                && u.exception_handler == h.dispatch
                && u.termination_handler == h.unwind
                && (h.dispatch || h.unwind),
            "not a static C owner"
        );
        let record = self.map.lookup(pc).context("missing personality record")?;
        let rx = |start: u32, size: u32| self.pe.rx_bytes(start, start.checked_add(size)?);
        let bytes = rx(pc, 507).context("missing static C code")?;
        ensure!(
            record.range.begin_rva == pc
                && record.range.end_rva == pc + 507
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
            [58, 178, 188, 193, 211, 232, 273, 278],
            "9f36b39dd794633c5efdd8aa8ad326e96ed5bde220489be876d1e1dfa95c7a2f",
        )?;
        ensure!(
            self.imports
                .get(&unwind)
                .and_then(|s| s.split_once('!'))
                .is_some_and(
                    |(dll, name)| dll.eq_ignore_ascii_case("kernel32.dll") && name == "RtlUnwindEx"
                ),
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
                && rx(context, 3) == Some(&[0xc2, 0, 0])
                && rx(resume, 1) == Some(&[0xc3])
                && rx(notify, 24)
                    == Some(&[
                        0x48, 0x89, 0x4c, 0x24, 8, 0x48, 0x89, 0x54, 0x24, 24, 0x44, 0x89, 0x44,
                        0x24, 16, 0x49, 0xc7, 0xc1, 0x20, 5, 0x93, 0x19, 0xeb, 8
                    ])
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
        let at = owner.range.unwind_rva;
        let count = self.pe.read(at, 4)?[2];
        let data = at
            .checked_add(crate::unwind::trailer_offset(count) as u32 + 4)
            .context("scope overflow")?;
        let scopes = self.c_scopes(data, self.discovery()?)?;
        ensure!(!scopes.is_empty(), "empty static C scope table");
        Ok(scopes)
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
