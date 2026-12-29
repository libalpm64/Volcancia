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

pub(super) enum V2Wrapper {
    Register(u32),
    CScope(u32),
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

// The v2 tail helper loads the descriptor into EAX before masking a
// copy in R11D. The final JMP is the only variable operand.
const V2_TAIL_CHECKER: [u8; 100] = [
    0x40, 0x53, 0x48, 0x83, 0xec, 0x20, 0x41, 0x8b, 0x00, 0x48, 0x8b, 0xda, 0x44, 0x8b, 0xd8, 0x4c,
    0x8b, 0xc9, 0x41, 0x83, 0xe3, 0xf8, 0x4c, 0x8b, 0xd1, 0xa8, 0x04, 0x74, 0x13, 0x41, 0x8b, 0x40,
    0x08, 0x4d, 0x63, 0x50, 0x04, 0xf7, 0xd8, 0x4c, 0x03, 0xd1, 0x48, 0x63, 0xc8, 0x4c, 0x23, 0xd1,
    0x49, 0x63, 0xc3, 0x4a, 0x8b, 0x14, 0x10, 0x48, 0x8b, 0x43, 0x10, 0x8b, 0x48, 0x08, 0x48, 0x03,
    0x4b, 0x08, 0x8a, 0x41, 0x03, 0xa8, 0x0f, 0x74, 0x0b, 0x0f, 0xb6, 0xc0, 0x83, 0xe0, 0xf0, 0x48,
    0x98, 0x4c, 0x03, 0xc8, 0x4c, 0x33, 0xca, 0x49, 0x8b, 0xc9, 0x48, 0x83, 0xc4, 0x20, 0x5b, 0xe9,
    0, 0, 0, 0,
];

// The push-only tail uses the same descriptor and frame-byte logic as
// V2_TAIL_CHECKER. It has no shadow allocation to undo before the JMP.
// After AND EAX,0xf0, sign-extension is a no-op. Require the matching
// shorter JZ displacement when the compiler omits it.
const V2_PUSH_HEADER: [u8; 5] = [0x40, 0x53, 0x41, 0x8b, 0x00];
const V2_PUSH_FRAME: [u8; 10] = [2, 2, 3, 0, 6, 0x16, 0, 6, 2, 0x30];

fn v2_push_template(extend: bool) -> Vec<u8> {
    let full = &V2_TAIL_CHECKER;
    let mut result = Vec::with_capacity(full.len());
    result.extend_from_slice(&full[..2]); // PUSH RBX
    result.extend_from_slice(&full[6..72]); // omit SUB RSP,32
    result.push(if extend { 11 } else { 9 });
    result.extend_from_slice(&full[73..79]);
    if extend {
        result.extend_from_slice(&full[79..81]); // CDQE
    }
    result.extend_from_slice(&full[81..90]);
    result.extend_from_slice(&full[94..]); // omit ADD RSP,32
    result
}

// This call/return variant zero-extends the frame-register byte before
// testing it. Both helper and wrapper leave a breakpoint after the RET.
// The unwind epilogue is the RET itself, two bytes from EndAddress.
const V2_CALL_FRAME: [u8; 10] = [2, 4, 3, 0, 1, 6, 2, 6, 4, 0x42];
const FRAME_BYTE_LOAD: [u8; 12] = [
    0x0f, 0xb6, 0x54, 0x01, 0x03, 0xf6, 0xc2, 0x0f, 0x74, 0x08, 0x8b, 0xc2,
];

// The native comparison returns with RET 0. Both conditional branches
// target the failure sequence, including restoration of RCX on overflow.
fn native_compare(pc: u32, code: &[u8]) -> Result<(u32, u32)> {
    let mut body: [u8; 32] = code.try_into()?;
    body[3..7].fill(0);
    body[28..].fill(0);
    ensure!(
        body == [
            0x48, 0x3b, 0x0d, 0, 0, 0, 0, 0x75, 0x12, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1,
            0xff, 0xff, 0x75, 3, 0xc2, 0, 0, 0x48, 0xc1, 0xc9, 0x10, 0xe9, 0, 0, 0, 0,
        ],
        "unknown native GS comparison"
    );
    Ok((relative(pc, code, 7)?, relative(pc, code, 32)?))
}

fn native_v2_report(pc: u32, code: &[u8], global: u32) -> Result<u32> {
    let mut body: [u8; 39] = code.try_into()?;
    for end in [20, 32, 38] {
        body[end - 4..end].fill(0);
    }
    ensure!(
        body == [
            0x48, 0x83, 0xec, 0x38, 0x48, 0x83, 0x64, 0x24, 0x20, 0, 0x48, 0x8b, 0xd1, 0x4c, 0x8b,
            0x0d, 0, 0, 0, 0, 0xb9, 0xf7, 0, 0, 0, 0x4c, 0x8b, 0x05, 0, 0, 0, 0, 0xff, 0x15, 0, 0,
            0, 0, 0xcc,
        ] && global.checked_add(8) == Some(relative(pc, code, 20)?)
            && global == relative(pc, code, 32)?,
        "unknown native v2 GS failure path"
    );
    relative(pc, code, 38)
}

fn native_report(pc: u32, code: &[u8], global: u32) -> Result<u32> {
    let mut body: [u8; 39] = code.try_into()?;
    for end in [11, 18, 38] {
        body[end - 4..end].fill(0);
    }
    ensure!(
        body == [
            0x48, 0x83, 0xec, 0x38, 0x4c, 0x8b, 0x0d, 0, 0, 0, 0, 0x4c, 0x8b, 0x05, 0, 0, 0, 0,
            0x48, 0x83, 0x64, 0x24, 0x20, 0, 0x48, 0x8b, 0xd1, 0xb9, 0xf7, 0, 0, 0, 0xff, 0x15, 0,
            0, 0, 0, 0xcc,
        ] && global.checked_add(8) == Some(relative(pc, code, 11)?)
            && global == relative(pc, code, 18)?,
        "unknown native GS failure path"
    );
    relative(pc, code, 38)
}

fn v2_checker_call(pc: u32, code: &[u8]) -> Result<u32> {
    let Some(body) = code.strip_suffix(&[0xcc]) else {
        anyhow::bail!("missing v2 GS checker terminator");
    };
    let mut expected = CALL_CHECKER;
    expected[61..73].copy_from_slice(&FRAME_BYTE_LOAD);
    handler_target(pc, body, &expected, 90)
}

// Equality returns to the checker. The unequal arm allocates shadow
// space, calls a reporting helper and ends at a breakpoint. The call
// remains external, without inferring that it never returns.
fn v2_comparison(pc: u32, code: &[u8]) -> Result<(u32, u32)> {
    let mut body: [u8; 20] = code.try_into()?;
    body[3..7].fill(0);
    body[15..19].fill(0);
    ensure!(
        body == [
            0x48, 0x3b, 0x0d, 0, 0, 0, 0, 0x75, 1, 0xc3, 0x48, 0x83, 0xec, 0x28, 0xe8, 0, 0, 0, 0,
            0xcc
        ],
        "unexpected v2 GS failure branch"
    );
    Ok((relative(pc, code, 7)?, relative(pc, code, 19)?))
}

fn v2_report(pc: u32, code: &[u8], global: u32) -> Result<u32> {
    let mut body: [u8; 48] = code.try_into()?;
    body[15..19].fill(0);
    body[27..31].fill(0);
    body[43..47].fill(0);
    ensure!(
        body == [
            0x48, 0x83, 0xec, 0x38, 0x48, 0x8b, 0x44, 0x24, 0x38, 0x48, 0x8b, 0xd1, 0x4c, 0x8b,
            0x0d, 0, 0, 0, 0, 0xb9, 1, 0, 0, 0, 0x4c, 0x8b, 5, 0, 0, 0, 0, 0x48, 0x89, 0x44, 0x24,
            0x28, 0x48, 0x83, 0x64, 0x24, 0x20, 0, 0xe8, 0, 0, 0, 0, 0xcc
        ] && relative(pc, code, 19)?.checked_add(8) == Some(global)
            && relative(pc, code, 31)? == global,
        "inconsistent v2 GS reporting helper"
    );
    relative(pc, code, 47)
}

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

// This shape occurs with both FH3 and FH4. The dispatch target, not
// the wrapper length, identifies the format of the language-specific data.
const GS_WRAPPER: [u8; 127] = [
    0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x8, 0x48, 0x89, 0x68, 0x10, 0x48, 0x89, 0x70, 0x18, 0x48,
    0x89, 0x78, 0x20, 0x41, 0x56, 0x48, 0x83, 0xec, 0x20, 0x49, 0x8b, 0x59, 0x38, 0x48, 0x8b, 0xf2,
    0x4d, 0x8b, 0xf0, 0x48, 0x8b, 0xe9, 0x49, 0x8b, 0xd1, 0x48, 0x8b, 0xce, 0x49, 0x8b, 0xf9, 0x4c,
    0x8d, 0x43, 0x4, 0xe8, 0, 0, 0, 0, 0x8b, 0x45, 0x4, 0x24, 0x66, 0xf6, 0xd8, 0xb8, 0x1, 0x0,
    0x0, 0x0, 0x45, 0x1b, 0xc0, 0x41, 0xf7, 0xd8, 0x44, 0x3, 0xc0, 0x44, 0x85, 0x43, 0x4, 0x74,
    0x11, 0x4c, 0x8b, 0xcf, 0x4d, 0x8b, 0xc6, 0x48, 0x8b, 0xd6, 0x48, 0x8b, 0xcd, 0xe8, 0, 0, 0, 0,
    0x48, 0x8b, 0x5c, 0x24, 0x30, 0x48, 0x8b, 0x6c, 0x24, 0x38, 0x48, 0x8b, 0x74, 0x24, 0x40, 0x48,
    0x8b, 0x7c, 0x24, 0x48, 0x48, 0x83, 0xc4, 0x20, 0x41, 0x5e, 0xc3,
];
fn gs_calls(pc: u32, code: &[u8]) -> Result<(u32, u32)> {
    let mut normalized: [u8; 127] = code.try_into().context("unknown EH wrapper")?;
    normalized[52..56].fill(0);
    normalized[96..100].fill(0);
    ensure!(normalized == GS_WRAPPER, "unknown EH wrapper");
    Ok((relative(pc, code, 56)?, relative(pc, code, 100)?))
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/gs_wrapper.rs"]
mod wrapper_tests;

#[cfg(test)]
#[path = "../../../../tests/unit/core/v2_cookie.rs"]
mod v2_cookie_tests;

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

#[derive(Clone, Copy, PartialEq)]
enum CookieOwner {
    Plain,
    Region,
    Split,
}

impl Analyzer<'_> {
    /// Metadata evidence for an RBP caller with repeated SET_FPREG bias.
    /// Placement requires a separate body proof and the original unwind data.
    pub fn rbp_cookie_caller(
        &self,
        row: RuntimeFunction,
    ) -> Result<(crate::unwind::UnwindInfo, CookieHandler)> {
        let f = self.map.lookup(row.begin_rva).context("missing caller")?;
        ensure!(f.range == row && f.unwind.is_none(), "not a legacy caller");
        let u = crate::unwind::decode_rbp_caller(&self.pe, row)?;
        let length = crate::unwind::trailer_offset(self.pe.read(row.unwind_rva, 4)?[2]) + 8;
        self.stable_gs_end(row.unwind_rva, length)?;
        let raw = self
            .pe
            .readonly_data(row.unwind_rva, length)
            .context("mutable caller record")?;
        let slot = u32::from_le_bytes(raw[length - 4..].try_into()?);
        ensure!(
            slot.is_multiple_of(8) && u64::from(slot) + 8 <= u.stack_bytes,
            "invalid caller cookie"
        );
        let handler_rva = u.handler_rva.context("missing caller handler")?;
        let stable = |pc, n| {
            let end = self.stable_gs_end(pc, n as usize)?;
            self.pe.rx_bytes(pc, end).context("mutable caller code")
        };
        stable(row.begin_rva, row.end_rva - row.begin_rva)?;
        let helper = handler_target(
            handler_rva,
            stable(handler_rva, REGISTER_WRAPPER.len() as u32)?,
            &REGISTER_WRAPPER,
            19,
        )?;
        let cookie_rva = if stable(helper, 6)? == &TAIL_CHECKER[..6] {
            self.stable_gs_body(
                handler_rva,
                REGISTER_WRAPPER.len(),
                &[1, 4, 1, 0, 4, 0x42, 0, 0],
            )?;
            let tail =
                self.stable_gs_body(helper, TAIL_CHECKER.len(), &[1, 6, 2, 0, 6, 0x32, 2, 0x30])?;
            // This version masks R11D before copying RCX to R9. Neither
            // operation depends on the other and TEST sets the flags anew.
            let mut mask_first = TAIL_CHECKER;
            mask_first[12..19].rotate_left(3);
            let target = handler_target(helper, tail, &mask_first, tail.len())?;
            self.comparison_slot_code(target, false, stable)?
        } else {
            self.cookie_common_code(helper, stable)?
        };
        Ok((
            u,
            CookieHandler {
                handler_rva,
                cookie_rva,
                slot,
            },
        ))
    }
    pub fn cookie_handler(&self, row: RuntimeFunction) -> Result<CookieHandler> {
        self.cookie_record(row, CookieOwner::Plain)
    }
    pub fn region_cookie_handler(&self, row: RuntimeFunction) -> Result<CookieHandler> {
        self.cookie_record(row, CookieOwner::Region)
    }
    /// Read the standalone GS descriptor of a split primary. Its exits
    /// may all belong to descendants. This proof covers the descriptor only.
    /// Placement must separately check epilogues across the complete group.
    pub fn split_cookie_descriptor(&self, row: RuntimeFunction) -> Result<CookieHandler> {
        self.cookie_record(row, CookieOwner::Split)
    }

    // Require a direct register wrapper, PUSH RBX tail checker and frame-neutral
    // comparison. cookie_record checks the full instruction templates and slot.
    // Bind each transfer to the exact immutable body, excluding forwarding.
    fn split_v1_gs(&self, row: RuntimeFunction, c: &CookieHandler) -> Result<()> {
        let count = self.pe.read(row.unwind_rva, 4)?[2];
        self.stable_gs_end(row.unwind_rva, crate::unwind::trailer_offset(count) + 8)?;
        let pc = c.handler_rva;
        let wrapper =
            self.stable_gs_body(pc, REGISTER_WRAPPER.len(), &[1, 4, 1, 0, 4, 0x42, 0, 0])?;
        let helper = handler_target(pc, wrapper, &REGISTER_WRAPPER, 19)?;
        let tail = self.stable_gs_body(helper, 91, &[1, 2, 1, 0, 2, 0x30, 0, 0])?;
        ensure!(
            tail.starts_with(&[0x40, 0x53, 0x45, 0x8b]) && tail[58] == 0x8b,
            "wrong split GS tail"
        );
        let target = relative(helper, tail, tail.len())?;
        self.split_v1_comparison(target, c.cookie_rva)
    }

    fn split_v1_comparison(&self, target: u32, cookie_rva: u32) -> Result<()> {
        // comparison_slot_code has verified both failure edges. The BND
        // variant also prefixes its RET, so its full extent is three bytes
        // longer and its failure transfer must be based on that later end.
        let size = match self.pe.read(target, 8)?[7] {
            0x75 => 30,
            0xf2 => 33,
            _ => anyhow::bail!("wrong split GS comparison"),
        };
        let cmp = self.stable_gs_body(target, size, &[1, 0, 0, 0])?;
        ensure!(
            cmp.starts_with(&[0x48, 0x3b, 0x0d])
                && relative(target, cmp, 7)? == cookie_rva
                && cookie_rva.is_multiple_of(8)
                && self
                    .map
                    .headers
                    .section(cookie_rva)
                    .is_some_and(|s| !s.executable),
            "wrong split GS comparison"
        );
        // The failure routine remains in place. Require an exact entry,
        // without assuming anything about its effects or whether it returns.
        let failure = relative(target, cmp, cmp.len())?;
        let report = self
            .map
            .lookup(failure)
            .context("missing split GS report")?;
        ensure!(
            report.range.begin_rva == failure
                && report.unwind.is_some()
                && self
                    .pe
                    .rx_bytes(failure, self.stable_gs_end(failure, 1)?)
                    .is_some(),
            "invalid split GS report"
        );
        Ok(())
    }

    fn stable_gs_end(&self, pc: u32, size: usize) -> Result<u32> {
        let fields = self
            .cached_loader_fields()
            .context("missing GS relocation evidence")?;
        let end = pc
            .checked_add(u32::try_from(size)?)
            .context("GS overflow")?;
        ensure!(
            !fields
                .range(pc.saturating_sub(7)..end)
                .any(|(&p, &w)| p + w > pc),
            "loader field in native GS evidence"
        );
        Ok(end)
    }

    fn stable_gs_body(&self, pc: u32, size: usize, frame: &[u8]) -> Result<&[u8]> {
        let end = self.stable_gs_end(pc, size)?;
        let f = self.map.lookup(pc).context("unrecorded native GS helper")?;
        self.stable_gs_end(f.range.unwind_rva, frame.len())?;
        ensure!(
            f.range.begin_rva == pc
                && f.range.end_rva == end
                && f.unwind.is_some()
                && self.pe.readonly_data(f.range.unwind_rva, frame.len()) == Some(frame),
            "unexpected native GS helper frame"
        );
        self.pe
            .rx_bytes(pc, end)
            .context("mutable native GS helper")
    }
    fn cookie_record(&self, row: RuntimeFunction, owner: CookieOwner) -> Result<CookieHandler> {
        let regions = owner != CookieOwner::Plain;
        let f = self.map.lookup(row.begin_rva).context("missing primary")?;
        let u = f.unwind.as_ref().context("missing unwind")?;
        let handler_rva = u.handler_rva.context("no handler")?;
        ensure!(
            f.range == row
                && match owner {
                    CookieOwner::Plain => u.version == 1,
                    CookieOwner::Region =>
                        u.version == 1 || (u.version == 2 && !u.epilogues.is_empty()),
                    CookieOwner::Split => matches!(u.version, 1 | 2),
                }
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
        // A standalone helper has its own runtime record, independent of
        // the version shared by all members of the split owner. Only the
        // exact v2 register wrapper + tail checker may cross that boundary.
        let split_v1 = owner == CookieOwner::Split && u.version == 1;
        let v2_wrapper = split_v1
            && self.map.lookup(handler_rva).is_some_and(|f| {
                f.range.begin_rva == handler_rva
                    && f.unwind.as_ref().is_some_and(|w| w.version == 2)
            });
        let cookie_rva = if v2_wrapper {
            ensure!(
                !homed
                    && wrapper_pc == handler_rva
                    && call == helper
                    && code(helper, 9)? == &V2_TAIL_CHECKER[..9],
                "wrong split GS v2 helper"
            );
            let global = self.v2_cookie_slot(
                row.unwind_rva,
                record.len(),
                V2Wrapper::Register(wrapper_pc),
                helper,
            )?;
            let tail = code(helper, V2_TAIL_CHECKER.len() as u32)?;
            let target = handler_target(helper, tail, &V2_TAIL_CHECKER, tail.len())?;
            self.split_v1_comparison(target, global)?;
            global
        } else if homed {
            let target = handler_target(helper, code(helper, 248)?, &HOMED_CHECKER, 243)?;
            self.checked_cookie_slot(target)?
        } else if regions
            && u.version == 2
            && (code(helper, 9)? == &V2_TAIL_CHECKER[..9]
                || code(helper, 5)? == V2_PUSH_HEADER
                || (code(helper, 4)? == &CALL_CHECKER[..4]
                    && code(helper, 73)?[61..] == FRAME_BYTE_LOAD))
        {
            ensure!(
                wrapper_pc == handler_rva && call == helper,
                "indirect v2 GS helper"
            );
            self.v2_cookie_slot(
                row.unwind_rva,
                record.len(),
                V2Wrapper::Register(wrapper_pc),
                helper,
            )?
        } else if regions && code(helper, 6)? == &TAIL_CHECKER[..6] {
            let target = handler_target(helper, code(helper, 99)?, &TAIL_CHECKER, 99)?;
            if u.version == 1 && code(target, 9)?[7..] == [0x75, 0x12] {
                ensure!(
                    wrapper_pc == handler_rva && call == helper,
                    "indirect native GS helper"
                );
                let wrapper = self
                    .map
                    .lookup(wrapper_pc)
                    .context("missing native GS wrapper")?;
                let end = wrapper_pc
                    .checked_add(REGISTER_WRAPPER.len() as u32)
                    .context("native GS wrapper overflow")?;
                let at = wrapper.range.unwind_rva;
                let fields = self
                    .cached_loader_fields()
                    .context("missing GS relocation evidence")?;
                ensure!(
                    wrapper.range.begin_rva == wrapper_pc
                        && wrapper.range.end_rva == end
                        && wrapper.unwind.is_some()
                        && self.pe.rx_bytes(wrapper_pc, end).is_some()
                        && self.pe.readonly_data(at, 8) == Some(&[1, 4, 1, 0, 4, 0x42, 0, 0])
                        && [
                            (wrapper_pc, end),
                            (at, at.checked_add(8).context("native GS overflow")?),
                            (
                                row.unwind_rva,
                                row.unwind_rva
                                    .checked_add(record.len() as u32)
                                    .context("native GS overflow")?
                            )
                        ]
                        .iter()
                        .all(|&(lo, hi)| {
                            !fields
                                .range(lo.saturating_sub(7)..hi)
                                .any(|(&r, &w)| r + w > lo)
                        }),
                    "unverified native GS wrapper"
                );
                self.native_gs_tail(helper)?
            } else {
                self.comparison_slot(target, true)?
            }
        } else {
            self.cookie_common(helper)?
        };
        let cookie = CookieHandler {
            handler_rva,
            cookie_rva,
            slot,
        };
        if split_v1 && !v2_wrapper {
            self.split_v1_gs(row, &cookie)?;
        }
        Ok(cookie)
    }

    /// Verify an unrecorded comparison entry by replaying the native
    /// handler's exact call and tail jump. The callee stays in place.
    pub fn native_cookie_entry(
        &self,
        owner: u32,
        target: u32,
        scoped: Option<CookieHandler>,
    ) -> Result<()> {
        let member = self.map.lookup(owner).context("missing GS owner")?;
        let cookie = match scoped {
            Some(c) => c,
            None => self.region_cookie_handler(member.range)?,
        };
        let pc = cookie.handler_rva;
        ensure!(
            member.range.begin_rva == owner
                && member
                    .unwind
                    .as_ref()
                    .is_some_and(|u| u.version == 1 && u.handler_rva == Some(pc)),
            "wrong GS owner"
        );
        let helper = if scoped.is_some() {
            let body = self.pe.read(pc, 148)?;
            super::exception::native_gs_calls(pc, body)?[0]
        } else {
            handler_target(
                pc,
                self.pe.read(pc, REGISTER_WRAPPER.len())?,
                &REGISTER_WRAPPER,
                19,
            )?
        };
        let tail = self.pe.read(helper, TAIL_CHECKER.len())?;
        ensure!(
            handler_target(helper, tail, &TAIL_CHECKER, tail.len())? == target
                && self.native_gs_tail(helper)? == cookie.cookie_rva,
            "wrong native GS call target"
        );
        Ok(())
    }

    // The checker is shared by plain GS records and the native GS + C
    // wrapper. It is valid only with an immutable direct comparison and
    // the failure routine that reports the same cookie and its companion.
    pub(super) fn native_gs_tail(&self, helper: u32) -> Result<u32> {
        let stable = |pc, size| self.stable_gs_end(pc, size);
        let body = |pc, size, frame: &[u8]| self.stable_gs_body(pc, size, frame);
        let tail = body(helper, TAIL_CHECKER.len(), &[1, 6, 2, 0, 6, 0x32, 2, 0x30])?;
        let cmp = handler_target(helper, tail, &TAIL_CHECKER, TAIL_CHECKER.len())?;
        let end = stable(cmp, 32)?;
        ensure!(
            self.map.headers.subsystem == 1
                && (cmp..end).all(|pc| self.map.lookup(pc).is_none())
                && self.discovery()?.classify(&self.map, cmp).0 != Resolution::InsideInstruction,
            "invalid native GS comparison entry"
        );
        let (global, report) = native_compare(
            cmp,
            self.pe
                .rx_bytes(cmp, end)
                .context("mutable native GS comparison")?,
        )?;
        let slot = native_report(
            report,
            body(report, 39, &[1, 4, 1, 0, 4, 0x62, 0, 0])?,
            global,
        )?;
        self.native_report_import(global, slot)?;
        Ok(global)
    }

    fn native_report_import(&self, global: u32, slot: u32) -> Result<()> {
        ensure!(
            global.is_multiple_of(8)
                && self.pe.read(global, 16).is_ok()
                && self
                    .map
                    .headers
                    .section(global)
                    .is_some_and(|s| !s.executable)
                && slot.is_multiple_of(8)
                && self.pe.readonly_data(slot, 8).is_some()
                && self.imports.get(&slot).is_some_and(|s| s
                    .split_once('!')
                    .is_some_and(|(dll, name)| dll.eq_ignore_ascii_case("ntoskrnl.exe")
                        && name == "KeBugCheckEx")),
            "unverified native GS globals or failure import"
        );
        Ok(())
    }

    // The v2 region path requires exact, immutable code and matching
    // unwind records for the wrapper, checker and comparison.
    pub(super) fn v2_cookie_slot(
        &self,
        owner_info: u32,
        info_len: usize,
        wrapper: V2Wrapper,
        helper: u32,
    ) -> Result<u32> {
        let fields = self
            .cached_loader_fields()
            .context("missing GS relocation evidence")?;
        let stable = |start: u32, size: usize| -> Result<u32> {
            let end = start
                .checked_add(u32::try_from(size)?)
                .context("v2 GS extent overflow")?;
            ensure!(
                !fields
                    .range(start.saturating_sub(7)..end)
                    .any(|(&r, &w)| r + w > start),
                "loader field in v2 GS evidence"
            );
            Ok(end)
        };
        stable(owner_info, info_len)?;
        let body = |pc: u32, size: usize, unwind: &[u8]| -> Result<&[u8]> {
            let end = stable(pc, size)?;
            let f = self.map.lookup(pc).context("unrecorded v2 GS helper")?;
            let at = f.range.unwind_rva;
            stable(at, unwind.len())?;
            ensure!(
                f.range.begin_rva == pc
                    && f.range.end_rva == end
                    && f.unwind.is_some()
                    && self.pe.readonly_data(at, unwind.len()) == Some(unwind),
                "unexpected v2 GS helper frame"
            );
            self.pe
                .rx_bytes(pc, end)
                .context("missing immutable v2 GS code")
        };
        // A C wrapper's two transfers have already been checked against
        // the exact scope walker. Bind it to its own RET/POP descriptor.
        let (wrapper, scoped) = match wrapper {
            V2Wrapper::Register(pc) => (pc, false),
            V2Wrapper::CScope(pc) => {
                body(
                    pc,
                    133,
                    &[
                        2, 25, 12, 0, 3, 0x16, 0, 6, 25, 0x74, 9, 0, 25, 0x64, 8, 0, 25, 0x54, 7,
                        0, 25, 0x34, 6, 0, 25, 0x32, 21, 0xe0,
                    ],
                )?;
                (pc, true)
            }
        };
        let call = self.pe.read(helper, 4)? == &CALL_CHECKER[..4];
        let global = if !scoped && call {
            let wrapper_code = body(wrapper, REGISTER_WRAPPER.len() + 1, &V2_CALL_FRAME)?;
            ensure!(
                wrapper_code.last() == Some(&0xcc),
                "missing v2 GS wrapper terminator"
            );
            let code = body(helper, CALL_CHECKER.len() + 1, &V2_CALL_FRAME)?;
            let comparator = v2_checker_call(helper, code)?;
            let comparison = body(comparator, 20, &[1, 14, 1, 0, 14, 0x42])?;
            let (global, report) = v2_comparison(comparator, comparison)?;
            let reporting = body(report, 48, &[2, 4, 1, 0, 4, 0x62])?;
            let target = v2_report(report, reporting, global)?;
            let callee = self
                .map
                .lookup(target)
                .context("unrecorded v2 GS failure target")?;
            ensure!(
                callee.range.begin_rva == target
                    && callee.unwind.is_some()
                    && ![wrapper, helper, comparator, report].contains(&target)
                    && self.pe.rx_bytes(target, stable(target, 1)?).is_some(),
                "invalid v2 GS failure target"
            );
            let pair = global.checked_sub(8).context("v2 GS pair underflow")?;
            self.pe.read(pair, 16)?;
            global
        } else {
            let frame = &[2, 4, 3, 0, 1, 0x16, 0, 6, 4, 0x42];
            if !scoped {
                body(wrapper, REGISTER_WRAPPER.len(), frame)?;
            }
            let target = if call {
                checker_call(helper, body(helper, CALL_CHECKER.len(), frame)?)?
            } else if self.pe.read(helper, 5)? == V2_PUSH_HEADER {
                let template = v2_push_template(self.pe.read(helper, 69)?[68] == 11);
                let code = body(helper, template.len(), &V2_PUSH_FRAME)?;
                handler_target(helper, code, &template, template.len())?
            } else {
                let size = V2_TAIL_CHECKER.len();
                let code = body(helper, size, &[2, 6, 4, 0, 6, 0x16, 0, 6, 6, 0x32, 2, 0x30])?;
                handler_target(helper, code, &V2_TAIL_CHECKER, size)?
            };
            if self.pe.read(target, 9)?[7..] == [0x75, 0x11] {
                // The NOP before RET shifts both incoming failure branches.
                // The v2 record anchors the RET and the final rel32 JMP.
                let cmp = body(target, 31, &[2, 0, 4, 0, 1, 6, 10, 6, 5, 6, 0, 6])?;
                ensure!(
                    cmp[..3] == [0x48, 0x3b, 0x0d]
                        && cmp[7..27]
                            == [
                                0x75, 0x11, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1, 0xff, 0xff,
                                0x75, 0x02, 0x90, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9,
                            ],
                    "unexpected v2 GS comparison"
                );
                let failure = relative(target, cmp, cmp.len())?;
                let cookie = relative(target, cmp, 7)?;
                if self.map.lookup(failure).is_some() {
                    let report = body(failure, 39, &[2, 4, 1, 0, 4, 0x62, 0, 0])?;
                    let slot = native_v2_report(failure, report, cookie)?;
                    self.native_report_import(cookie, slot)?;
                } else {
                    ensure!(
                        self.pe.rx_bytes(failure, stable(failure, 8)?)
                            == Some(&[0xb9, 2, 0, 0, 0, 0xcd, 0x29, 0xcc]),
                        "invalid v2 GS fast fail"
                    );
                }
                self.pe.read(cookie, 8)?;
                cookie
            } else {
                let comparison = body(target, 30, &[1, 0, 0, 0])?;
                ensure!(
                    comparison.starts_with(&[0x48, 0x3b, 0x0d]) && comparison[7..9] == [0x75, 0x10],
                    "unexpected v2 GS comparison"
                );
                if scoped {
                    let failure = relative(target, comparison, comparison.len())?;
                    ensure!(
                        self.pe.rx_bytes(failure, stable(failure, 8)?)
                            == Some(&[0xb9, 2, 0, 0, 0, 0xcd, 0x29, 0xcc]),
                        "invalid scoped GS failure routine"
                    );
                }
                self.checked_cookie_slot(target)?
            }
        };
        ensure!(
            global.is_multiple_of(8)
                && self
                    .map
                    .headers
                    .section(global)
                    .is_some_and(|s| !s.executable),
            "invalid v2 GS global"
        );
        Ok(global)
    }

    pub(super) fn gs_wrapper(&self, pc: u32) -> Result<(u32, u32)> {
        let end = pc.checked_add(127).context("wrapper overflow")?;
        gs_calls(pc, self.pe.code(pc, end)?)
    }

    pub(super) fn cookie_common(&self, helper: u32) -> Result<u32> {
        self.cookie_common_code(helper, |pc, n| {
            self.pe
                .code(pc, pc.checked_add(n).context("checker overflow")?)
        })
    }

    // A source identity proof additionally excludes loader-modified or
    // writable bytes throughout both the GS checker and comparison stub.
    pub(super) fn cookie_common_code<'b>(
        &self,
        helper: u32,
        code: impl Fn(u32, u32) -> Result<&'b [u8]>,
    ) -> Result<u32> {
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
        self.comparison_slot_code(target, false, code)
    }

    /// The frame-neutral comparison transfers the incoming return
    /// address unchanged through a terminal rel32 jump.
    pub fn cookie_failure_jump(&self, owner: u32) -> Option<u32> {
        if self.forwarding_end(owner).ok()? != owner {
            return None;
        }
        self.checked_cookie_slot(owner).ok()?;
        // checked_cookie_slot matched the complete comparison, both branch
        // destinations, the return and the final direct transfer. The BND
        // encoding has three additional prefixes, none on the final jump.
        let size = match self.code_bytes(owner, owner.checked_add(8)?).ok()?[7] {
            0x75 => 30,
            0xf2 => 33,
            _ => return None,
        };
        owner.checked_add(size - 5)
    }

    /// Resolve a recognized comparison helper to its cookie global.
    pub fn checked_cookie_slot(&self, target: u32) -> Result<u32> {
        self.comparison_slot(target, false)
    }

    fn comparison_slot(&self, target: u32, rep_ret: bool) -> Result<u32> {
        self.comparison_slot_code(target, rep_ret, |pc, n| {
            self.pe
                .code(pc, pc.checked_add(n).context("checker overflow")?)
        })
    }

    fn comparison_slot_code<'b>(
        &self,
        target: u32,
        rep_ret: bool,
        code: impl Fn(u32, u32) -> Result<&'b [u8]>,
    ) -> Result<u32> {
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
    /// Bias and alignment for the GS helper's aligned local base. Only
    /// offered for placement, never as evidence of a caller's footprint.
    pub cookie_alignment: Option<(u32, u32)>,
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
pub(super) enum EhUse {
    Source,
    Footprint,
    // Only the graph and inherited roots escape, never placement evidence.
    Stationary,
    Placement,
    // Only produced by eh_graph after dispatch verification.
    DirectCleanup,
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

    pub(super) fn personality(&self, pc: u32) -> Result<()> {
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

    /// Extra obligations for an unchanged tail destination. Call only on
    /// placement evidence. The ordinary caller profile still cannot resume.
    pub fn verify_tail_catches(&self, proof: &SourceHandler) -> Result<()> {
        ensure!(
            !proof.scopes.regions.is_empty()
                && proof.cookie.is_none()
                && proof.cookie_alignment.is_none(),
            "unsupported tail handler"
        );
        if let Some(map) = &proof.fh3 {
            // Only complete groups prove the bodies and the object slots.
            self.fh3_personality(proof.handler_rva, false)?;
            ensure!(
                map.group_sources().is_some()
                    && !map.requires_aligned_owner()
                    && !map.requires_scoped_calls(),
                "incomplete FH3 tail group"
            );
        } else {
            self.personality(proof.handler_rva)?;
            let mut budget = 4096usize;
            for catch in proof.scopes.regions.iter().flat_map(|r| &r.handlers) {
                // Placement has already verified terminal rethrows.
                if !catch.continuations.is_empty() {
                    ensure!(
                        catch.continuations.len() == 1
                            && !catch.from_funclet_return
                            && catch.object_offset.is_none(),
                        "unverified FH4 tail catch"
                    );
                    budget = budget
                        .checked_sub(self.fh4_index_return(catch.funclet)?)
                        .context("FH4 tail catch budget")?;
                }
            }
        }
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

    /// Replay caller dispatches under the strict footprint handler profile.
    pub fn caller_eh_with_switches(
        &self,
        row: RuntimeFunction,
        expand: &mut EhExpansion<'_>,
    ) -> Result<(Graph, BTreeSet<u32>, SourceHandler)> {
        self.eh_graph(row, EhUse::Footprint, expand)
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
    /// A direct tail may keep the original owner, handlers and continuations
    /// mapped together. This is not a proof for moving the destination.
    pub fn stationary_catch_graph(
        &self,
        row: RuntimeFunction,
    ) -> Result<(Graph, BTreeSet<u32>, BTreeSet<u32>)> {
        let (g, resumes, proof) = self.eh_graph(row, EhUse::Stationary, &mut |_, _, _, _| {
            anyhow::bail!("indirect catch dispatch")
        })?;
        ensure!(
            proof.cookie.is_none()
                && proof.cookie_alignment.is_none()
                && proof.fh3.is_none()
                && g.issues.is_empty()
                && !proof.scopes.regions.is_empty()
                && !proof.scopes.continuations.is_empty(),
            "unsupported stationary catches"
        );
        ensure!(
            resumes
                .iter()
                .all(|&r| r.checked_add(1) == Some(row.end_rva)
                    && self.pe.rx_bytes(r, row.end_rva) == Some(&[0xcc][..])),
            "unexpected catch resume"
        );
        self.stationary_handlers(row, &proof.scopes)?;
        Ok((g, resumes, proof.scopes.continuations))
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
        if !relocating
            && matches!(u.frame_register, None | Some(5))
            && self.fh3_personality(h, true).is_ok()
        {
            return self.fh3_cleanup(row, u, record, info, usage, expand);
        }
        if relocating && matches!(u.frame_register, None | Some(5)) {
            if usage == EhUse::Placement
                && self.pe.readonly_data(info, 4) == Some(&0x19930522u32.to_le_bytes()[..])
                && self.direct_cleanup_handler(h)
            {
                return self.fh3_cleanup(row, u, record, info, EhUse::DirectCleanup, expand);
            }
            if u.frame_register == Some(5) {
                if let Err(original) = self.fh3_personality(h, short_adapter) {
                    if usage != EhUse::Placement || !u.exception_handler {
                        return Err(original);
                    }
                    let wrapper = self.forwarding_end(h)?;
                    let Ok((checker, dispatch)) = self.gs_wrapper(wrapper) else {
                        return Err(original);
                    };
                    self.fh3_personality(dispatch, true)?;
                    let cookie_rva = self.cookie_common(self.forwarding_end(checker)?)?;
                    let full = read(row.unwind_rva, at + 12)?;
                    let descriptor = u32::from_le_bytes(full[at + 8..].try_into()?);
                    let slot = descriptor & !7;
                    ensure!(
                        descriptor & 7 == 3 && u64::from(slot) + 8 <= u.stack_bytes,
                        "invalid RBP GS descriptor"
                    );
                    let (g, resumes, mut proof) =
                        self.fh3_cleanup(row, u, full, info, usage, expand)?;
                    proof.cookie = Some(CookieHandler {
                        handler_rva: h,
                        cookie_rva,
                        slot,
                    });
                    return Ok((g, resumes, proof));
                }
                return self.fh3_cleanup(row, u, record, info, usage, expand);
            }
            if self.fh3_personality(h, short_adapter).is_ok() {
                return self.fh3_cleanup(row, u, record, info, usage, expand);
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
                let (g, resumes, mut proof) =
                    self.fh3_cleanup(row, u, full, info, usage, expand)?;
                proof.cookie = Some(CookieHandler {
                    handler_rva: h,
                    cookie_rva,
                    slot,
                });
                return Ok((g, resumes, proof));
            }
        }
        ensure!(u.frame_register.is_none(), "unsupported EH owner");
        let mut cookie_alignment = None;
        let cookie = if self.personality(h).is_ok() {
            None
        } else {
            let h = self.forwarding_end(h)?;
            let (checker, dispatch) = self.gs_wrapper(h)?;
            let cookie_rva = self.cookie_common(self.forwarding_end(checker)?)?;
            // Prefer the existing FH4 personality when the import does not
            // identify FH3. A statically linked FH3 adapter must separately
            // prove all three accessor calls and its distinct dispatch.
            let fh3 = if usage == EhUse::Placement && self.fh3_import(dispatch, true).is_ok() {
                true
            } else {
                match self.personality(dispatch) {
                    Ok(_) => false,
                    Err(_)
                        if usage == EhUse::Placement
                            && self.fh3_personality(dispatch, true).is_ok() =>
                    {
                        true
                    }
                    Err(e) => return Err(e),
                }
            };
            let full = read(row.unwind_rva, at + 12)?;
            let descriptor = u32::from_le_bytes(full[at + 8..].try_into()?);
            let slot = descriptor & !7;
            if descriptor & 4 != 0 {
                ensure!(
                    usage == EhUse::Placement && !fh3 && u.exception_handler && descriptor & 3 == 2,
                    "invalid aligned GS EH descriptor"
                );
                let extended = read(row.unwind_rva, at + 20)?;
                self.unpatched_fh3(
                    row.unwind_rva,
                    row.unwind_rva
                        .checked_add(u32::try_from(extended.len())?)
                        .context("GS record overflow")?,
                )?;
                let bias = u32::from_le_bytes(extended[at + 12..at + 16].try_into()?);
                let align = u32::from_le_bytes(extended[at + 16..].try_into()?);
                ensure!(
                    matches!(align, 32 | 64)
                        && bias.is_multiple_of(16)
                        && bias >= align - 16 + 32
                        && slot >= 8
                        && u64::from(bias) + u64::from(slot) + 8 <= u.stack_bytes,
                    "invalid aligned GS extent"
                );
                cookie_alignment = Some((bias, align));
            } else {
                ensure!(
                    u.exception_handler
                        && matches!(descriptor & 7, 2 | 3)
                        && u64::from(slot) + 8 <= u.stack_bytes,
                    "invalid GS EH descriptor"
                );
            }
            if fh3 {
                let (g, resumes, mut proof) =
                    self.fh3_cleanup(row, u, full, info, usage, expand)?;
                ensure!(
                    slot >= 32 && proof.fh3.as_ref().is_some_and(|m| m.unwind_slot() != slot),
                    "invalid FH3 cookie slot"
                );
                proof.cookie = Some(CookieHandler {
                    handler_rva: proof.handler_rva,
                    cookie_rva,
                    slot,
                });
                return Ok((g, resumes, proof));
            }
            Some(CookieHandler {
                handler_rva: h,
                cookie_rva,
                slot,
            })
        };
        let (g, resumes, scopes) = self.fh4_scopes(
            row,
            info,
            at + if cookie_alignment.is_some() {
                20
            } else if cookie.is_some() {
                12
            } else {
                8
            },
            usage,
            expand,
        )?;
        ensure!(
            cookie_alignment.is_none() || scopes.regions.is_empty(),
            "unexpected aligned GS catches"
        );
        Ok((
            g,
            resumes,
            SourceHandler {
                scopes,
                handler_rva: h,
                cookie,
                cookie_alignment,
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
    terminal: impl Fn(u32) -> bool,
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
            (i == 0 || delta > 0)
                && state <= states
                && (boundaries.contains(&pc) || (i + 1 == count && state == 1 && terminal(pc))),
            "invalid FH4 IP state"
        );
        ips.insert(pc, state.checked_sub(1));
    }
    Ok(ips)
}

#[cfg(test)]
#[path = "../../../../tests/unit/core/cfg_cookie.rs"]
mod tests;
