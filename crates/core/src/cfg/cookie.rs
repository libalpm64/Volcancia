//! Fixed-layout evidence for Win64 security cookies and source-pinned FH4 cleanup maps.
//! The handler and its callees stay in the original mapped image.
use super::*;
use anyhow::ensure;

#[derive(Clone, Copy, Debug)]
pub struct CookieHandler {
    pub handler_rva: u32,
    pub cookie_rva: u32,
    pub slot: u32,
}

pub(super) fn relative(pc: u32, code: &[u8], end: usize) -> Result<u32> {
    let delta = i32::from_le_bytes(code[end - 4..end].try_into()?);
    pc.checked_add(u32::try_from(end)?)
        .and_then(|v| v.checked_add_signed(delta))
        .context("cookie reference overflow")
}

// Call-and-return variant of the common GS checker. It keeps the
// establisher in R9, loads the cookie into R8, and reads the frame
// register byte through ImageBase + UnwindData before XORing R9 and R8.
// Only the direct call displacement is variable.
const CALL_CHECKER: [u8; 95] = [
    0x48, 0x83, 0xec, 0x28, 0x41, 0x8b, 0x00, 0x4c, 0x8b, 0xc9, 0x44, 0x8b, 0xd8, 0x4c, 0x8b, 0xd1,
    0x41, 0x83, 0xe3, 0xf8, 0xa8, 0x04, 0x74, 0x13, 0x41, 0x8b, 0x40, 0x08, 0x4d, 0x63, 0x50, 0x04,
    0xf7, 0xd8, 0x4c, 0x03, 0xd1, 0x48, 0x63, 0xc8, 0x4c, 0x23, 0xd1, 0x49, 0x63, 0xc3, 0x4e, 0x8b,
    0x04, 0x10, 0x48, 0x8b, 0x42, 0x10, 0x8b, 0x48, 0x08, 0x48, 0x8b, 0x42, 0x08, 0x8a, 0x54, 0x01,
    0x03, 0xf6, 0xc2, 0x0f, 0x74, 0x09, 0x0f, 0xb6, 0xc2, 0x83, 0xe0, 0xf0, 0x4c, 0x03, 0xc8, 0x4d,
    0x33, 0xc8, 0x49, 0x8b, 0xc9, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x28, 0xc3,
];

// The homed variant reloads the handler arguments and the encoded cookie
// from fixed slots. Only the checked call or tail displacement can vary.
const HOMED_WRAPPER: [u8; 58] = [
    0x4c, 0x89, 0x4c, 0x24, 0x20, 0x4c, 0x89, 0x44, 0x24, 0x18, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48,
    0x89, 0x4c, 0x24, 0x08, 0x48, 0x83, 0xec, 0x28, 0x48, 0x8b, 0x44, 0x24, 0x48, 0x4c, 0x8b, 0x40,
    0x38, 0x48, 0x8b, 0x54, 0x24, 0x48, 0x48, 0x8b, 0x4c, 0x24, 0x38, 0xe8, 0x00, 0x00, 0x00, 0x00,
    0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x28, 0xc3,
];
const HOMED_CHECKER: [u8; 248] = [
    0x4c, 0x89, 0x44, 0x24, 0x18, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48, 0x89, 0x4c, 0x24, 0x08, 0x48,
    0x83, 0xec, 0x58, 0x48, 0x8b, 0x44, 0x24, 0x70, 0x8b, 0x00, 0x83, 0xe0, 0xf8, 0x89, 0x44, 0x24,
    0x20, 0x48, 0x8b, 0x44, 0x24, 0x60, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x8b, 0x44, 0x24, 0x70,
    0x8b, 0x00, 0xc1, 0xe8, 0x02, 0x83, 0xe0, 0x01, 0x85, 0xc0, 0x74, 0x29, 0x48, 0x8b, 0x44, 0x24,
    0x70, 0x48, 0x63, 0x40, 0x04, 0x48, 0x8b, 0x4c, 0x24, 0x60, 0x48, 0x03, 0xc8, 0x48, 0x8b, 0xc1,
    0x48, 0x8b, 0x4c, 0x24, 0x70, 0x8b, 0x49, 0x08, 0xf7, 0xd9, 0x48, 0x63, 0xc9, 0x48, 0x23, 0xc1,
    0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x63, 0x44, 0x24, 0x20, 0x48, 0x8b, 0x4c, 0x24, 0x38, 0x48,
    0x8b, 0x04, 0x01, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x44, 0x24, 0x68, 0x48, 0x8b, 0x40,
    0x10, 0x8b, 0x40, 0x08, 0x48, 0x8b, 0x4c, 0x24, 0x68, 0x48, 0x03, 0x41, 0x08, 0x48, 0x89, 0x44,
    0x24, 0x40, 0x48, 0x8b, 0x44, 0x24, 0x60, 0x48, 0x89, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x44, 0x24,
    0x40, 0x0f, 0xb6, 0x40, 0x03, 0x24, 0x0f, 0x0f, 0xb6, 0xc0, 0x85, 0xc0, 0x74, 0x26, 0x48, 0x8b,
    0x44, 0x24, 0x40, 0x0f, 0xb6, 0x40, 0x03, 0xc0, 0xe8, 0x04, 0x24, 0x0f, 0x0f, 0xb6, 0xc0, 0x6b,
    0xc0, 0x10, 0x48, 0x98, 0x48, 0x8b, 0x4c, 0x24, 0x28, 0x48, 0x03, 0xc8, 0x48, 0x8b, 0xc1, 0x48,
    0x89, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x4c, 0x24, 0x30, 0x48, 0x33,
    0xc8, 0x48, 0x8b, 0xc1, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x4c, 0x24, 0x30, 0xe8, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x58, 0xc3,
];
const REGISTER_WRAPPER: [u8; 29] = [
    0x48, 0x83, 0xec, 0x28, 0x4d, 0x8b, 0x41, 0x38, 0x48, 0x8b, 0xca, 0x49, 0x8b, 0xd1, 0xe8, 0x00,
    0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x28, 0xc3,
];
const TAIL_CHECKER: [u8; 99] = [
    0x40, 0x53, 0x48, 0x83, 0xec, 0x20, 0x45, 0x8b, 0x18, 0x48, 0x8b, 0xda, 0x4c, 0x8b, 0xc9, 0x41,
    0x83, 0xe3, 0xf8, 0x41, 0xf6, 0x00, 0x04, 0x4c, 0x8b, 0xd1, 0x74, 0x13, 0x41, 0x8b, 0x40, 0x08,
    0x4d, 0x63, 0x50, 0x04, 0xf7, 0xd8, 0x4c, 0x03, 0xd1, 0x48, 0x63, 0xc8, 0x4c, 0x23, 0xd1, 0x49,
    0x63, 0xc3, 0x4a, 0x8b, 0x14, 0x10, 0x48, 0x8b, 0x43, 0x10, 0x8b, 0x48, 0x08, 0x48, 0x03, 0x4b,
    0x08, 0xf6, 0x41, 0x03, 0x0f, 0x74, 0x0c, 0x0f, 0xb6, 0x41, 0x03, 0x83, 0xe0, 0xf0, 0x48, 0x98,
    0x4c, 0x03, 0xc8, 0x4c, 0x33, 0xca, 0x49, 0x8b, 0xc9, 0x48, 0x83, 0xc4, 0x20, 0x5b, 0xe9, 0x00,
    0x00, 0x00, 0x00,
];

// This wrapper reads a FuncInfo RVA followed by a separate GS descriptor.
// Both calls must resolve independently before the record can be moved.
const GS_FH3: [u8; 143] = [
    0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x08, 0x48, 0x89, 0x68, 0x10, 0x48, 0x89, 0x70, 0x18, 0x48,
    0x89, 0x78, 0x20, 0x41, 0x56, 0x48, 0x83, 0xec, 0x20, 0x49, 0x8b, 0x59, 0x38, 0x48, 0x8b, 0xf2,
    0x4d, 0x8b, 0xf0, 0x48, 0x8b, 0xe9, 0x4c, 0x8d, 0x43, 0x04, 0x49, 0x8b, 0xd1, 0x48, 0x8b, 0xce,
    0x49, 0x8b, 0xf9, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8b, 0x5b, 0x04, 0x44, 0x8b, 0x55, 0x04,
    0x41, 0x8b, 0xc3, 0x41, 0x83, 0xe3, 0x02, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x41, 0x23, 0xc0,
    0x41, 0x80, 0xe2, 0x66, 0x44, 0x0f, 0x44, 0xd8, 0x45, 0x85, 0xdb, 0x74, 0x14, 0x4c, 0x8b, 0xcf,
    0x4d, 0x8b, 0xc6, 0x48, 0x8b, 0xd6, 0x48, 0x8b, 0xcd, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8b,
    0xc0, 0x48, 0x8b, 0x5c, 0x24, 0x30, 0x48, 0x8b, 0x6c, 0x24, 0x38, 0x48, 0x8b, 0x74, 0x24, 0x40,
    0x48, 0x8b, 0x7c, 0x24, 0x48, 0x41, 0x8b, 0xc0, 0x48, 0x83, 0xc4, 0x20, 0x41, 0x5e, 0xc3,
];

fn gs_fh3_calls(pc: u32, bytes: &[u8]) -> Result<(u32, u32)> {
    let mut code: [u8; 143] = bytes.try_into()?;
    code[52..56].fill(0);
    code[106..110].fill(0);
    ensure!(code == GS_FH3, "unknown GS FH3 wrapper");
    Ok((relative(pc, bytes, 56)?, relative(pc, bytes, 110)?))
}

fn handler_target(pc: u32, code: &[u8], template: &[u8], end: usize) -> Result<u32> {
    ensure!(
        (4..=template.len()).contains(&end)
            && code.len() == template.len()
            && code[..end - 4] == template[..end - 4]
            && code[end..] == template[end..],
        "unknown cookie wrapper"
    );
    relative(pc, code, end)
}

fn checker_call(pc: u32, code: &[u8]) -> Result<u32> {
    let mut normalized: [u8; CALL_CHECKER.len()] = code.try_into()?;
    normalized[86..90].fill(0);
    ensure!(normalized == CALL_CHECKER, "unknown cookie checker");
    relative(pc, code, 90)
}

impl Analyzer<'_> {
    pub fn cookie_handler(&self, row: RuntimeFunction) -> Result<CookieHandler> {
        self.cookie_record(row, false)
    }
    pub fn region_cookie_handler(&self, row: RuntimeFunction) -> Result<CookieHandler> {
        self.cookie_record(row, true)
    }
    fn cookie_record(&self, row: RuntimeFunction, regions: bool) -> Result<CookieHandler> {
        let f = self.map.lookup(row.begin_rva).context("missing primary")?;
        let u = f.unwind.as_ref().context("missing unwind")?;
        let handler_rva = u.handler_rva.context("no handler")?;
        ensure!(
            f.range == row
                && (u.version == 1 || (regions && u.version == 2 && !u.epilogues.is_empty()))
                && u.chain.is_none()
                && u.exception_handler
                && u.termination_handler
                && u.frame_register.is_none(),
            "unsupported handler flags"
        );
        let at = crate::unwind::trailer_offset(self.pe.read(row.unwind_rva, 4)?[2]);
        let record = self
            .pe
            .readonly_data(row.unwind_rva, at + 8)
            .context("mutable cookie record")?;
        let slot = u32::from_le_bytes(record[at + 4..].try_into()?);
        ensure!(
            record[at..at + 4] == handler_rva.to_le_bytes()
                && slot.is_multiple_of(8)
                && u64::from(slot) + 8 <= u.stack_bytes,
            "unsupported cookie descriptor"
        );
        let code = |pc: u32, n: u32| {
            self.pe
                .code(pc, pc.checked_add(n).context("handler size overflow")?)
        };
        // Pass EstablisherFrame, DispatcherContext and HandlerData to
        // the common checker, then return ExceptionContinueSearch.
        let wrapper_pc = self.forwarding_end(handler_rva)?;
        let homed = regions && code(wrapper_pc, 4)? == &HOMED_WRAPPER[..4];
        let (wrapper, end): (&[u8], _) = if homed {
            (&HOMED_WRAPPER, 48)
        } else {
            (&REGISTER_WRAPPER, 19)
        };
        let call = handler_target(
            wrapper_pc,
            code(wrapper_pc, wrapper.len() as u32)?,
            wrapper,
            end,
        )?;
        let helper = self.forwarding_end(call)?;
        let cookie_rva = if homed {
            let target = handler_target(helper, code(helper, 248)?, &HOMED_CHECKER, 243)?;
            self.checked_cookie_slot(target)?
        } else if regions && code(helper, 6)? == &TAIL_CHECKER[..6] {
            let target = handler_target(helper, code(helper, 99)?, &TAIL_CHECKER, 99)?;
            self.comparison_slot(target, true)?
        } else {
            self.cookie_common(helper)?
        };
        Ok(CookieHandler {
            handler_rva,
            cookie_rva,
            slot,
        })
    }
    fn cookie_common(&self, helper: u32) -> Result<u32> {
        let code = |pc: u32, n: u32| {
            self.pe
                .code(pc, pc.checked_add(n).context("checker overflow")?)
        };
        // Each helper retrieves the frame cookie and transfers to the
        // comparison routine. Verify the call or tail jump before sharing
        // the same comparison and failure-path checks.
        let target = if code(helper, 4)? == &CALL_CHECKER[..4] {
            checker_call(helper, code(helper, CALL_CHECKER.len() as u32)?)?
        } else {
            let size = if code(helper, 59)?[58] == 0x03 {
                89
            } else {
                91
            };
            let common = code(helper, size)?;
            ensure!(
                common[..57]
                    == [
                        0x40, 0x53, 0x45, 0x8b, 0x18, 0x48, 0x8b, 0xda, 0x41, 0x83, 0xe3, 0xf8,
                        0x4c, 0x8b, 0xc9, 0x41, 0xf6, 0x00, 0x04, 0x4c, 0x8b, 0xd1, 0x74, 0x13,
                        0x41, 0x8b, 0x40, 0x08, 0x4d, 0x63, 0x50, 0x04, 0xf7, 0xd8, 0x4c, 0x03,
                        0xd1, 0x48, 0x63, 0xc8, 0x4c, 0x23, 0xd1, 0x49, 0x63, 0xc3, 0x4a, 0x8b,
                        0x14, 0x10, 0x48, 0x8b, 0x43, 0x10, 0x8b, 0x48, 0x08,
                    ]
                    && matches!(
                        &common[57..common.len() - 4],
                        [
                            0x48, 0x03, 0x4b, 0x08, 0xf6, 0x41, 0x03, 0x0f, 0x74, 0x0a, 0x0f, 0xb6,
                            0x41, 0x03, 0x83, 0xe0, 0xf0, 0x4c, 0x03, 0xc8, 0x4c, 0x33, 0xca, 0x49,
                            0x8b, 0xc9, 0x5b, 0xe9
                        ] | [
                            0x48, 0x8b, 0x43, 0x08, 0xf6, 0x44, 0x01, 0x03, 0x0f, 0x74, 0x0b, 0x0f,
                            0xb6, 0x44, 0x01, 0x03, 0x83, 0xe0, 0xf0, 0x4c, 0x03, 0xc8, 0x4c, 0x33,
                            0xca, 0x49, 0x8b, 0xc9, 0x5b, 0xe9
                        ]
                    ),
                "unknown cookie checker"
            );
            relative(helper, common, common.len())?
        };
        self.checked_cookie_slot(target)
    }

    pub(super) fn checked_cookie_slot(&self, target: u32) -> Result<u32> {
        self.comparison_slot(target, false)
    }

    fn comparison_slot(&self, target: u32, rep_ret: bool) -> Result<u32> {
        let code = |pc: u32, n: u32| {
            self.pe
                .code(pc, pc.checked_add(n).context("checker overflow")?)
        };
        let check = self.forwarding_end(target)?;
        // The BND form has three additional prefixes. Both branches
        // must still land on the failure sequence in the original code.
        let size = if code(check, 8)?[7] == 0xf2 {
            33
        } else if rep_ret && code(check, 9)?[7..] == [0x75, 0x11] {
            31
        } else {
            30
        };
        let cmp = code(check, size)?;
        ensure!(
            cmp[..3] == [0x48, 0x3b, 0x0d]
                && matches!(
                    &cmp[7..cmp.len() - 4],
                    [
                        0x75, 0x10, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1, 0xff, 0xff, 0x75,
                        0x01, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9
                    ] | [
                        0x75, 0x11, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1, 0xff, 0xff, 0x75,
                        0x02, 0xf3, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9
                    ] | [
                        0xf2, 0x75, 0x12, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1, 0xff, 0xff,
                        0xf2, 0x75, 0x02, 0xf2, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9
                    ]
                ),
            "unsupported cookie comparison"
        );
        code(relative(check, cmp, cmp.len())?, 1)?;
        let cookie_rva = relative(check, cmp, 7)?;
        self.pe.read(cookie_rva, 8)?;
        Ok(cookie_rva)
    }
}

/// Parsed handler evidence. Only relative_eh_graph authorizes append placement.
pub struct SourceHandler {
    pub scopes: ScopeMap,
    pub handler_rva: u32,
    pub cookie: Option<CookieHandler>,
    pub fh3: Option<super::fh3::CleanupMap>,
}

const ADAPTER: [u8; 191] = [
    0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x10, 0x48, 0x89, 0x68, 0x18, 0x48, 0x89, 0x70, 0x20, 0x57,
    0x48, 0x83, 0xec, 0x60, 0x83, 0x60, 0xdc, 0x00, 0x49, 0x8b, 0xf9, 0x83, 0x60, 0xe0, 0x00, 0x49,
    0x8b, 0xf0, 0x83, 0x60, 0xe4, 0x00, 0x48, 0x8b, 0xe9, 0x83, 0x60, 0xe8, 0x00, 0x83, 0x60, 0xec,
    0x00, 0x49, 0x8b, 0x59, 0x08, 0xc6, 0x40, 0xd8, 0x00, 0x48, 0x89, 0x50, 0x08, 0xe8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0x58, 0x60, 0x48, 0x8b, 0x5d, 0x38, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x89, 0x58, 0x68, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4f, 0x38, 0x48, 0x8d, 0x54, 0x24,
    0x40, 0x4c, 0x8b, 0x4f, 0x10, 0x4c, 0x8b, 0x47, 0x08, 0xc6, 0x44, 0x24, 0x20, 0x00, 0x8b, 0x09,
    0x48, 0x03, 0x48, 0x60, 0x45, 0x8b, 0x09, 0xe8, 0x00, 0x00, 0x00, 0x00, 0xc6, 0x44, 0x24, 0x38,
    0x00, 0x48, 0x8d, 0x44, 0x24, 0x40, 0x48, 0x83, 0x64, 0x24, 0x30, 0x00, 0x48, 0x8d, 0x54, 0x24,
    0x70, 0x83, 0x64, 0x24, 0x28, 0x00, 0x4c, 0x8b, 0xcf, 0x4c, 0x8b, 0xc6, 0x48, 0x89, 0x44, 0x24,
    0x20, 0x48, 0x8b, 0xcd, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x8d, 0x5c, 0x24, 0x60, 0x49, 0x8b,
    0x5b, 0x18, 0x49, 0x8b, 0x6b, 0x20, 0x49, 0x8b, 0x73, 0x28, 0x49, 0x8b, 0xe3, 0x5f, 0xc3,
];
// A second scheduling of the same FH4 reader arguments. The function
// entry load moves after the HandlerData lookup and uses RAX as scratch.
// Both pass ImageBase in R8 and FunctionEntry->BeginAddress in R9D.
const LATE_ENTRY: [u8; 22] = [
    0x4c, 0x8b, 0x47, 0x08, 0xc6, 0x44, 0x24, 0x20, 0x00, 0x8b, 0x09, 0x48, 0x03, 0x48, 0x60, 0x48,
    0x8b, 0x47, 0x10, 0x44, 0x8b, 0x08,
];

#[derive(Clone, Copy, PartialEq)]
enum EhUse {
    Source,
    Footprint,
    Placement,
}

fn adapter_calls(pc: u32, body: &[u8]) -> Result<[u32; 5]> {
    let mut normalized: [u8; 191] = body.try_into()?;
    let mut calls = [0; 5];
    for (slot, end) in calls.iter_mut().zip([66, 79, 88, 124, 169]) {
        *slot = relative(pc, body, end)?;
        normalized[end - 4..end].fill(0);
    }
    if normalized[97..119] == LATE_ENTRY {
        normalized[97..119].copy_from_slice(&ADAPTER[97..119]);
    }
    ensure!(normalized == ADAPTER, "unknown local FH4 adapter");
    Ok(calls)
}

pub(super) fn unpack(bytes: &[u8]) -> Result<(u32, usize)> {
    let first = *bytes.first().context("missing FH4 field")?;
    let n = first.trailing_ones().min(4) as usize;
    let field = bytes.get(..=n).context("short FH4 field")?;
    if n == 4 {
        ensure!(first == 15, "invalid FH4 prefix");
        return Ok((u32::from_le_bytes(field[1..].try_into()?), 5));
    }
    let mut raw = [0; 4];
    raw[..=n].copy_from_slice(field);
    Ok((u32::from_le_bytes(raw) >> (n + 1), n + 1))
}

impl Analyzer<'_> {
    // The statically linked FH4 adapter copies ImageBase and ThrowImageBase
    // into thread state, expands HandlerData and calls the frame dispatcher.
    // Match the full adapter except its five direct call displacements.
    // This evidence is only for exact source placement, never relocation.
    fn local_fh4(&self, pc: u32) -> Result<()> {
        let extent = |at: u32| -> Result<u32> {
            let f = self.map.lookup(at).context("missing local EH function")?;
            ensure!(
                f.range.begin_rva == at
                    && f.unwind
                        .as_ref()
                        .is_some_and(|u| u.chain.is_none() && u.version == 1),
                "invalid local EH entry"
            );
            Ok(f.range.end_rva)
        };
        let end = extent(pc)?;
        ensure!(end - pc == 191, "unknown local EH adapter");
        let body = self.pe.rx_bytes(pc, end).context("mutable EH adapter")?;
        let calls = adapter_calls(pc, body)?;
        let [tls, again, last, reader, dispatch] = calls;
        ensure!(
            tls == again && tls == last && BTreeSet::from([pc, tls, reader, dispatch]).len() == 4,
            "invalid adapter helpers"
        );
        extent(tls)?;
        extent(dispatch)?;
        let limit = extent(reader)?;
        ensure!(limit - reader >= 124, "short FH4 reader");
        let code = self
            .pe
            .rx_bytes(reader, reader + 124)
            .context("mutable FH4 reader")?;
        // BL and R11B variants of the same packed-field reader.
        let (base, lengths, shifts, maps) = match &code[21..] {
            [
                0x8a,
                0x19,
                0x4c,
                0x8d,
                0x51,
                1,
                0x88,
                0x1a,
                0x41,
                0x8b,
                0xf1,
                0x4c,
                0x8d,
                0x35,
                ..,
            ] => (39, 65, 73, 89),
            [
                0x44,
                0x8a,
                0x19,
                0x4c,
                0x8d,
                0x51,
                1,
                0x44,
                0x88,
                0x1a,
                0x41,
                0x8b,
                0xf9,
                0x4c,
                0x8d,
                0x35,
                ..,
            ] => (41, 68, 76, 92),
            _ => anyhow::bail!("unknown FH4 header reader"),
        };
        ensure!(
            relative(reader, code, base)? == 0,
            "invalid reader image base"
        );
        for (pos, expected) in [
            (
                lengths,
                [
                    255, 254, 255, 253, 255, 254, 255, 252, 255, 254, 255, 253, 255, 254, 255, 251,
                ],
            ),
            (
                shifts,
                [25, 18, 25, 11, 25, 18, 25, 4, 25, 18, 25, 11, 25, 18, 25, 0],
            ),
        ] {
            let table = u32::from_le_bytes(code[pos..pos + 4].try_into()?);
            ensure!(
                self.pe.readonly_data(table, 16) == Some(expected.as_slice()),
                "invalid FH4 packing table"
            );
        }
        let mut fields = &code[maps..];
        for (bit, offset) in [(8, 8), (16, 12)] {
            if maps == 92 {
                fields = fields
                    .strip_prefix(&[0x41])
                    .context("missing reader prefix")?;
            }
            fields = fields
                .strip_prefix(&[
                    0xf6, 0xc3, bit, 0x74, 10, 0x41, 0x8b, 2, 0x49, 0x83, 0xc2, 4, 0x89, 0x42,
                    offset,
                ])
                .context("invalid FH4 field reader")?;
        }
        Ok(())
    }

    fn personality(&self, pc: u32) -> Result<()> {
        self.fh4_import(pc).or_else(|original| {
            self.local_fh4(self.forwarding_end(pc)?)
                .map_err(|_| original)
        })
    }

    fn fh4_import(&self, pc: u32) -> Result<()> {
        let pc = self.forwarding_end(pc)?;
        let code = self
            .pe
            .code(pc, pc.checked_add(6).context("thunk overflow")?)?;
        ensure!(code[..2] == [0xff, 0x25], "unknown personality thunk");
        let slot = relative(pc, code, 6)?;
        ensure!(
            self.imports()
                .get(&slot)
                .and_then(|s| s.split_once('!'))
                .is_some_and(|(dll, name)| name == "__CxxFrameHandler4"
                    && dll.eq_ignore_ascii_case("VCRUNTIME140_1.dll")),
            "unsupported personality import"
        );
        Ok(())
    }

    pub fn source_eh_graph(
        &self,
        row: RuntimeFunction,
    ) -> Result<(Graph, BTreeSet<u32>, SourceHandler)> {
        self.eh_graph(row, EhUse::Source, &mut |_, _, _, _| Ok(()))
    }

    /// Append-only placement keeps external cleanup funclets and metadata mapped.
    pub fn relative_eh_graph(
        &self,
        row: RuntimeFunction,
    ) -> Result<(Graph, BTreeSet<u32>, SourceHandler)> {
        self.eh_graph(row, EhUse::Footprint, &mut |_, _, _, _| Ok(()))
    }

    /// The switch verifier runs before state validation. Case leaders must
    /// be independently derived from code, never from EH thresholds.
    pub fn relative_eh_with_switches(
        &self,
        row: RuntimeFunction,
        expand: &mut EhExpansion<'_>,
    ) -> Result<(Graph, BTreeSet<u32>, SourceHandler)> {
        self.eh_graph(row, EhUse::Placement, expand)
    }
    fn eh_graph(
        &self,
        row: RuntimeFunction,
        usage: EhUse,
        expand: &mut EhExpansion<'_>,
    ) -> Result<(Graph, BTreeSet<u32>, SourceHandler)> {
        let f = self.map.lookup(row.begin_rva).context("missing EH owner")?;
        let u = f.unwind.as_ref().context("missing EH unwind")?;
        let h = u.handler_rva.context("no EH handler")?;
        ensure!(
            row == f.range && u.chain.is_none() && u.version == 1 && u.termination_handler,
            "unsupported EH owner"
        );
        let at = crate::unwind::trailer_offset(self.pe.read(row.unwind_rva, 4)?[2]);
        let read = |pc, n| self.pe.readonly_data(pc, n).context("invalid FH4 metadata");
        let record = read(row.unwind_rva, at + 8)?;
        ensure!(record[at..at + 4] == h.to_le_bytes(), "handler mismatch");
        let info = u32::from_le_bytes(record[at + 4..].try_into()?);
        let relocating = usage != EhUse::Source;
        // The short adapter certifies placement of this cleanup map only.
        // Using it to discharge a caller's paired reads changes its contract.
        let short_adapter = usage == EhUse::Placement;
        if relocating && matches!(u.frame_register, None | Some(5)) {
            if u.frame_register == Some(5) {
                self.fh3_personality(h, short_adapter)?;
                return self.fh3_cleanup(row, u, record, info, expand);
            }
            if self.fh3_personality(h, short_adapter).is_ok() {
                return self.fh3_cleanup(row, u, record, info, expand);
            }
        }
        if usage == EhUse::Placement && u.frame_register.is_none() && u.exception_handler {
            let wrapper = self.forwarding_end(h)?;
            if let Some(row_end) = wrapper.checked_add(GS_FH3.len() as u32)
                && let Ok(code) = self.pe.code(wrapper, row_end)
                && let Ok((checker, dispatch)) = gs_fh3_calls(wrapper, code)
            {
                let helper = self.forwarding_end(checker)?;
                let tail = self.pe.code(
                    helper,
                    helper
                        .checked_add(TAIL_CHECKER.len() as u32)
                        .context("checker overflow")?,
                )?;
                let comparison = handler_target(helper, tail, &TAIL_CHECKER, TAIL_CHECKER.len())?;
                let cookie_rva = self.comparison_slot(comparison, true)?;
                self.fh3_personality(dispatch, true)?;
                let full = read(row.unwind_rva, at + 12)?;
                let descriptor = u32::from_le_bytes(full[at + 8..].try_into()?);
                let slot = descriptor & !7;
                ensure!(
                    matches!(descriptor & 7, 2 | 3) && u64::from(slot) + 8 <= u.stack_bytes,
                    "invalid GS FH3 descriptor"
                );
                let (g, resumes, mut proof) = self.fh3_cleanup(row, u, full, info, expand)?;
                proof.cookie = Some(CookieHandler {
                    handler_rva: h,
                    cookie_rva,
                    slot,
                });
                return Ok((g, resumes, proof));
            }
        }
        ensure!(u.frame_register.is_none(), "unsupported EH owner");
        let cookie = if self.personality(h).is_ok() {
            None
        } else {
            let h = self.forwarding_end(h)?;
            // GSHandlerCheck_EH4. Only the two relative calls vary.
            let code = self
                .pe
                .code(h, h.checked_add(127).context("wrapper overflow")?)?;
            ensure!(
                code[..52]
                    == [
                        0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x8, 0x48, 0x89, 0x68, 0x10, 0x48,
                        0x89, 0x70, 0x18, 0x48, 0x89, 0x78, 0x20, 0x41, 0x56, 0x48, 0x83, 0xec,
                        0x20, 0x49, 0x8b, 0x59, 0x38, 0x48, 0x8b, 0xf2, 0x4d, 0x8b, 0xf0, 0x48,
                        0x8b, 0xe9, 0x49, 0x8b, 0xd1, 0x48, 0x8b, 0xce, 0x49, 0x8b, 0xf9, 0x4c,
                        0x8d, 0x43, 0x4, 0xe8
                    ]
                    && code[56..96]
                        == [
                            0x8b, 0x45, 0x4, 0x24, 0x66, 0xf6, 0xd8, 0xb8, 0x1, 0x0, 0x0, 0x0,
                            0x45, 0x1b, 0xc0, 0x41, 0xf7, 0xd8, 0x44, 0x3, 0xc0, 0x44, 0x85, 0x43,
                            0x4, 0x74, 0x11, 0x4c, 0x8b, 0xcf, 0x4d, 0x8b, 0xc6, 0x48, 0x8b, 0xd6,
                            0x48, 0x8b, 0xcd, 0xe8
                        ]
                    && code[100..]
                        == [
                            0x48, 0x8b, 0x5c, 0x24, 0x30, 0x48, 0x8b, 0x6c, 0x24, 0x38, 0x48, 0x8b,
                            0x74, 0x24, 0x40, 0x48, 0x8b, 0x7c, 0x24, 0x48, 0x48, 0x83, 0xc4, 0x20,
                            0x41, 0x5e, 0xc3
                        ],
                "unknown EH wrapper"
            );
            let cookie_rva = self.cookie_common(self.forwarding_end(relative(h, code, 56)?)?)?;
            self.personality(relative(h, code, 100)?)?;
            let descriptor =
                u32::from_le_bytes(read(row.unwind_rva, at + 12)?[at + 8..].try_into()?);
            let slot = descriptor & !7;
            ensure!(
                u.exception_handler
                    && matches!(descriptor & 7, 2 | 3)
                    && u64::from(slot) + 8 <= u.stack_bytes,
                "invalid GS EH descriptor"
            );
            Some(CookieHandler {
                handler_rva: h,
                cookie_rva,
                slot,
            })
        };
        let (g, resumes, scopes) = self.fh4_scopes(row, info, relocating, expand)?;
        Ok((
            g,
            resumes,
            SourceHandler {
                scopes,
                handler_rva: h,
                cookie,
                fh3: None,
            },
        ))
    }
}

pub(super) fn verify_ips(
    mut pc: u32,
    boundaries: &BTreeSet<u32>,
    states: u32,
    mut next: impl FnMut() -> Result<u32>,
) -> Result<BTreeMap<u32, Option<u32>>> {
    let mut ips = BTreeMap::new();
    let count = next()?;
    ensure!(
        count > 0 && count as usize <= boundaries.len(),
        "invalid FH4 IP count"
    );
    for i in 0..count {
        let delta = next()?;
        pc = pc.checked_add(delta).context("FH4 PC overflow")?;
        let state = next()?;
        ensure!(
            (i == 0 || delta > 0) && boundaries.contains(&pc) && state <= states,
            "invalid FH4 IP state"
        );
        ips.insert(pc, state.checked_sub(1));
    }
    Ok(ips)
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_cookie.rs"]
mod tests;
