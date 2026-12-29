//! Windows AMD64 RUNTIME_FUNCTION and version 1/2 UNWIND_INFO.
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};

use crate::pe::{Pe, dword, word};

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct RuntimeFunction {
    pub begin_rva: u32,
    pub end_rva: u32,
    pub unwind_rva: u32,
}

impl RuntimeFunction {
    pub(crate) fn read(bytes: &[u8]) -> Self {
        Self {
            begin_rva: dword(bytes),
            end_rva: dword(&bytes[4..]),
            unwind_rva: dword(&bytes[8..]),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct UnwindInfo {
    pub version: u8,
    pub epilogues: Vec<Epilogue>,
    pub prologue_size: u8,
    pub frame_register: Option<u8>,
    pub frame_offset: u32,
    pub codes: Vec<Code>,
    /// Static RSP decrement for this record alone, excluding the return address.
    pub stack_bytes: u64,
    pub exception_handler: bool,
    pub termination_handler: bool,
    pub handler_rva: Option<u32>,
    pub chain: Option<RuntimeFunction>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Epilogue {
    pub begin_rva: u32,
    /// Encoded span, through the first byte of the terminator.
    pub size: u8,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Code {
    pub end_offset: u8,
    pub op: Operation,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Operation {
    Push { register: u8 },
    Allocate { bytes: u32 },
    SetFrame,
    Save { register: u8, offset: u32 },
    SaveXmm { register: u8, offset: u32 },
    MachineFrame { error_code: bool },
}

struct Slots<'a>(&'a [u8]);

impl Slots<'_> {
    fn next(&mut self) -> Result<u16> {
        let (data, remaining) = self
            .0
            .split_at_checked(2)
            .context("missing unwind operand slot")?;
        self.0 = remaining;
        Ok(word(data))
    }

    fn long(&mut self) -> Result<u32> {
        Ok(u32::from(self.next()?) | (u32::from(self.next()?) << 16))
    }
}

fn decode_codes(bytes: &[u8], prologue_size: u8, frame: u8) -> Result<(Vec<Code>, u64)> {
    decode_slots(bytes, prologue_size, frame, None)
}

// Some v1 callers repeat the scaled RBP displacement in SET_FPREG.
// Keep it out of the general decoder. The GS caller and dynamic frame
// proofs separately verify the physical LEA, saves and cookie setup.
fn decode_slots(
    bytes: &[u8],
    prologue_size: u8,
    frame: u8,
    mut repeated: Option<u8>,
) -> Result<(Vec<Code>, u64)> {
    use Operation::*;
    let mut slots = Slots(bytes);
    let mut previous = prologue_size;
    let mut codes = Vec::new();
    let mut stack_bytes = 0u64;
    while !slots.0.is_empty() {
        let slot = slots.next()?;
        let end_offset = slot as u8;
        ensure!(
            end_offset <= previous,
            "unwind offset {end_offset} out of order or beyond prologue"
        );
        previous = end_offset;
        let info = (slot >> 12) as u8;
        let opcode = (slot >> 8) & 15;
        let op = match (opcode, info) {
            (0, register) => Push { register },
            (1, 0) => Allocate {
                bytes: u32::from(slots.next()?) * 8,
            },
            (1, 1) => Allocate {
                bytes: slots.long()?,
            },
            (2, n) => Allocate {
                bytes: 8 * (u32::from(n) + 1),
            },
            (3, 0) if frame != 0 && repeated.is_none() => SetFrame,
            (3, n) if frame == 5 && n != 0 && repeated == Some(n) => {
                repeated = None;
                SetFrame
            }
            (4, register) => Save {
                register,
                offset: u32::from(slots.next()?) * 8,
            },
            (5, register) => Save {
                register,
                offset: slots.long()?,
            },
            (8, register) => SaveXmm {
                register,
                offset: u32::from(slots.next()?) * 16,
            },
            (9, register) => SaveXmm {
                register,
                offset: slots.long()?,
            },
            (10, 0..=1) => MachineFrame {
                error_code: info == 1,
            },
            _ => bail!("unsupported unwind opcode {opcode} with info {info}"),
        };
        stack_bytes += match op {
            Push { .. } => 8,
            Allocate { bytes } => {
                ensure!(
                    bytes != 0 && bytes.is_multiple_of(8),
                    "invalid stack allocation {bytes}"
                );
                u64::from(bytes)
            }
            MachineFrame { error_code } => {
                if error_code {
                    48
                } else {
                    40
                }
            }
            _ => 0,
        };
        codes.push(Code { end_offset, op });
    }
    ensure!(repeated.is_none(), "missing repeated frame displacement");
    Ok((codes, stack_bytes))
}

// Version 2 starts with optional UWOP_EPILOG slots, outside the prologue code order.
fn epilogues(mut bytes: &[u8], function: RuntimeFunction) -> Result<(Vec<Epilogue>, &[u8])> {
    let mut entries = Vec::new();
    if bytes.len() < 2 || bytes[1] & 15 != 6 {
        return Ok((entries, bytes));
    }
    let initial_len = bytes.len();
    let size = bytes[0];
    let flags = bytes[1] >> 4;
    ensure!(size > 0 && flags <= 1, "invalid v2 epilogue header");
    bytes = &bytes[2..];
    let mut distance = if flags == 1 { u32::from(size) } else { 0 };
    loop {
        if distance != 0 {
            ensure!(
                (u32::from(size)..=function.end_rva - function.begin_rva).contains(&distance),
                "epilogue outside runtime function"
            );
            entries.push(Epilogue {
                begin_rva: function.end_rva - distance,
                size,
            });
        }
        if bytes.len() < 2 || bytes[1] & 15 != 6 {
            break;
        }
        distance = (u32::from(bytes[1] >> 4) << 8) | u32::from(bytes[0]);
        bytes = &bytes[2..];
        if distance == 0 {
            break;
        } // padding
    }
    ensure!(!entries.is_empty(), "missing v2 epilogue offset");
    // Windows consumes the UWOP_EPILOG prefix in pairs of slots. Without
    // the zero-distance slot it can skip the first prologue operation.
    ensure!(
        (initial_len - bytes.len()).is_multiple_of(4),
        "unaligned v2 epilogue slots"
    );
    Ok((entries, bytes))
}

/// Byte offset of a handler or chained record, including the alignment slot.
pub(crate) fn trailer_offset(slots: u8) -> usize {
    4 + usize::from(slots).next_multiple_of(2) * 2
}

pub(crate) fn decode(pe: &Pe<'_>, function: RuntimeFunction) -> Result<UnwindInfo> {
    decode_record(pe, function, false)
}

pub(crate) fn decode_rbp_caller(pe: &Pe<'_>, function: RuntimeFunction) -> Result<UnwindInfo> {
    decode_record(pe, function, true)
}

fn decode_record(pe: &Pe<'_>, function: RuntimeFunction, rbp_caller: bool) -> Result<UnwindInfo> {
    let rva = function.unwind_rva;
    ensure!(
        rva != 0 && rva.is_multiple_of(4),
        "null, indirect or unaligned unwind RVA {rva:#x}"
    );
    let header = pe.read(rva, 4)?;
    let version = header[0] & 7;
    let flags = header[0] >> 3;
    ensure!(
        matches!(version, 1 | 2),
        "unsupported unwind version {version}"
    );
    ensure!(
        flags <= 4,
        "incompatible or unknown unwind flags {flags:#x}"
    );
    let prologue_size = header[1];
    ensure!(
        u32::from(prologue_size) <= function.end_rva - function.begin_rva,
        "prologue exceeds runtime function"
    );
    let count = usize::from(header[2]);
    let frame = header[3] & 15;
    let frame_offset = u32::from(header[3] >> 4) * 16;
    ensure!(
        frame != 0 || frame_offset == 0,
        "frame offset without frame register"
    );
    let trailer = trailer_offset(header[2]);
    let len = match flags {
        0 => 4 + count * 2,
        4 => trailer + 12,
        _ => trailer + 4,
    };
    let data = pe.read(rva, len)?;
    let slots = &data[4..4 + count * 2];
    let (epilogues, slots) = if version == 2 {
        epilogues(slots, function)?
    } else {
        (vec![], slots)
    };
    let (codes, stack_bytes) = if rbp_caller {
        ensure!(
            version == 1 && flags == 3 && frame == 5 && frame_offset != 0,
            "not a biased GS caller"
        );
        let result = decode_slots(slots, prologue_size, frame, Some(header[3] >> 4))?;
        ensure!(
            result
                .0
                .iter()
                .filter(|c| matches!(c.op, Operation::SetFrame))
                .count()
                == 1,
            "duplicate frame setup"
        );
        result
    } else {
        decode_codes(slots, prologue_size, frame)?
    };
    let handler_rva = if flags & 3 != 0 {
        let target = dword(&data[trailer..]);
        pe.code(target, target.checked_add(1).context("handler RVA wraps")?)
            .context("invalid exception handler")?;
        Some(target)
    } else {
        None
    };
    let chain = (flags == 4).then(|| RuntimeFunction::read(&data[trailer..]));
    Ok(UnwindInfo {
        version,
        epilogues,
        prologue_size,
        frame_register: (frame != 0).then_some(frame),
        frame_offset,
        codes,
        stack_bytes,
        exception_handler: flags & 1 != 0,
        termination_handler: flags & 2 != 0,
        handler_rva,
        chain,
    })
}

#[cfg(test)]
#[path = "../../../tests/unit/core/unwind.rs"]
mod tests;
