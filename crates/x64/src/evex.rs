//! EVEX vector forms. The modifier preserves the encoding family even for
//! low XMM registers. A nonzero writemask is an explicit final operand.
use super::*;
use Operand::{Memory, Register};

pub(super) const MASK: [&str; 8] = ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"];
const VECTORS: [[&str; 32]; 3] = [
    [
        "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10",
        "xmm11", "xmm12", "xmm13", "xmm14", "xmm15", "xmm16", "xmm17", "xmm18", "xmm19", "xmm20",
        "xmm21", "xmm22", "xmm23", "xmm24", "xmm25", "xmm26", "xmm27", "xmm28", "xmm29", "xmm30",
        "xmm31",
    ],
    [
        "ymm0", "ymm1", "ymm2", "ymm3", "ymm4", "ymm5", "ymm6", "ymm7", "ymm8", "ymm9", "ymm10",
        "ymm11", "ymm12", "ymm13", "ymm14", "ymm15", "ymm16", "ymm17", "ymm18", "ymm19", "ymm20",
        "ymm21", "ymm22", "ymm23", "ymm24", "ymm25", "ymm26", "ymm27", "ymm28", "ymm29", "ymm30",
        "ymm31",
    ],
    [
        "zmm0", "zmm1", "zmm2", "zmm3", "zmm4", "zmm5", "zmm6", "zmm7", "zmm8", "zmm9", "zmm10",
        "zmm11", "zmm12", "zmm13", "zmm14", "zmm15", "zmm16", "zmm17", "zmm18", "zmm19", "zmm20",
        "zmm21", "zmm22", "zmm23", "zmm24", "zmm25", "zmm26", "zmm27", "zmm28", "zmm29", "zmm30",
        "zmm31",
    ],
];
fn vector(id: u8, bits: u16) -> Operand {
    Register {
        name: VECTORS[(bits / 128).trailing_zeros() as usize][id as usize],
        bits,
    }
}
#[derive(Clone, Copy, PartialEq)]
enum Form {
    Move,
    FloatMove,
    HalfMove,
    Stream,
    Binary,
    FusedSingle,
    Control,
    Shift(u8),
    Extract(u16),
    Insert,
    Broadcast,
    BroadcastScalar,
    BroadcastQword,
    Widen,
    BroadcastGpr(u16),
}
use Form::*;
// Name, map, mandatory prefix plus W, opcode, operand format, minimum VL.
const FORMS: &[(&str, u8, u8, u8, Form, u16)] = &[
    ("vmovups", 1, 0, 0x10, FloatMove, 128),
    ("vmovsh", 5, 2, 0x10, HalfMove, 128),
    ("vmovaps", 1, 0, 0x28, FloatMove, 128),
    ("vmovntps", 1, 0, 0x2b, Stream, 128),
    ("vmovntdq", 1, 1, 0xe7, Stream, 128),
    ("vmaxps", 1, 0, 0x5f, Binary, 128),
    ("vmaxph", 5, 0, 0x5f, Binary, 128),
    ("vxorps", 1, 0, 0x57, Binary, 128),
    ("vfmadd132ps", 2, 1, 0x98, FusedSingle, 128),
    ("vfmadd213ps", 2, 1, 0xa8, FusedSingle, 128),
    ("vfmadd231ps", 2, 1, 0xb8, FusedSingle, 128),
    ("vbroadcastss", 2, 1, 0x18, BroadcastScalar, 128),
    ("vmovdqa64", 1, 129, 0x6f, Move, 128),
    ("vmovdqu64", 1, 130, 0x6f, Move, 128),
    ("vmovdqu8", 1, 3, 0x6f, Move, 128),
    ("vpxorq", 1, 129, 0xef, Binary, 128),
    ("vpxord", 1, 1, 0xef, Binary, 128),
    ("vpord", 1, 1, 0xeb, Binary, 128),
    ("vpaddq", 1, 129, 0xd4, Binary, 128),
    ("vpmullq", 2, 129, 0x40, Binary, 128),
    ("vpmovsxdq", 2, 1, 0x25, Widen, 128),
    ("vpmovzxdq", 2, 1, 0x35, Widen, 128),
    ("vpbroadcastq", 2, 129, 0x59, BroadcastQword, 128),
    ("vpbroadcastd", 2, 1, 0x58, BroadcastScalar, 128),
    ("vpslld", 1, 1, 0x72, Shift(6), 128),
    ("vpsrld", 1, 1, 0x72, Shift(2), 128),
    ("vpsrlq", 1, 129, 0x73, Shift(2), 128),
    ("vpsllq", 1, 129, 0x73, Shift(6), 128),
    ("vpsllw", 1, 1, 0x71, Shift(6), 128),
    ("vpaddd", 1, 1, 0xfe, Binary, 128),
    ("vpshufb", 2, 1, 0, Binary, 128),
    ("vaesenc", 2, 1, 0xdc, Binary, 128),
    ("vaesenclast", 2, 1, 0xdd, Binary, 128),
    ("vpbroadcastd", 2, 1, 0x7c, BroadcastGpr(32), 128),
    ("vpbroadcastq", 2, 129, 0x7c, BroadcastGpr(64), 128),
    ("vbroadcastf64x2", 2, 129, 0x1a, Broadcast, 256),
    ("vpsrldq", 1, 1, 0x73, Shift(3), 128),
    ("vpslldq", 1, 1, 0x73, Shift(7), 128),
    ("vpclmulqdq", 3, 1, 0x44, Control, 128),
    ("vpternlogq", 3, 129, 0x25, Control, 128),
    ("vshufi64x2", 3, 129, 0x43, Control, 256),
    ("vinserti64x2", 3, 129, 0x38, Insert, 256),
    ("vextracti32x4", 3, 1, 0x39, Extract(128), 256),
    ("vextracti64x4", 3, 129, 0x3b, Extract(256), 512),
];
impl Form {
    fn tuple(self, vl: u16) -> u16 {
        match self {
            Extract(n) | BroadcastGpr(n) => n,
            Insert | Broadcast => 128,
            HalfMove => 16,
            BroadcastScalar => 32,
            BroadcastQword => 64,
            Widen => vl / 2,
            _ => vl,
        }
    }
    fn register_bits(self, tuple: u16) -> u16 {
        match self {
            BroadcastScalar | BroadcastQword | Widen => tuple.max(128),
            _ => tuple,
        }
    }
    fn immediate(self) -> bool {
        matches!(self, Control | Shift(_) | Extract(_) | Insert)
    }
}
impl Reader<'_> {
    pub(super) fn evex(
        &mut self,
        modifier: &mut Option<&'static str>,
    ) -> Result<(&'static str, Vec<Operand>, Flow)> {
        ensure!(
            modifier.is_none()
                && self.rex == 0
                && self.prefix == 0
                && !self.addr32
                && self.segment.is_none(),
            "unsupported EVEX prefix"
        );
        let [p, q, r, opcode, m] = self
            .take()
            .context("unsupported opcode 62: truncated EVEX instruction")?;
        ensure!(
            p & 8 == 0 && q & 4 != 0 && r & 96 != 96,
            "reserved or unsupported EVEX controls"
        );
        let bits = 128u16 << ((r >> 5) & 3);
        let field = (m >> 3) & 7;
        let reg = field | ((!p >> 4) & 8) | (!p & 16);
        let src = (!q >> 3 & 15) | ((!r & 8) << 1);
        let &(name, _, _, _, form, min) = FORMS
            .iter()
            .find(|&&(_, map, pp, op, f, _)| {
                map == p & 7
                    && pp == q & 131
                    && (opcode == op
                        || (f == Move && opcode == 0x7f)
                        || (matches!(f, FloatMove | HalfMove) && opcode == op + 1))
                    && !matches!(f,Shift(n) if n!=reg)
            })
            .context("unsupported EVEX form")?;
        ensure!(
            form != Stream || (self.slot_effects && m < 192),
            "expected streaming memory slot"
        );
        ensure!(
            form != HalfMove || (bits == 128 && m < 192 && src == 0),
            "unsupported scalar half transfer"
        );
        let store = form == Stream || matches!(opcode, 0x7f | 0x11 | 0x29);
        let mask = r & 7;
        let zero = r & 128 != 0;
        ensure!(
            bits >= min
                && (mask == 0 || form == Move)
                && (!zero || (mask != 0 && !(store && m < 192))),
            "invalid EVEX mask or length"
        );
        ensure!(
            src == 0
                || !matches!(
                    form,
                    Move | FloatMove
                        | Stream
                        | Extract(_)
                        | Broadcast
                        | BroadcastGpr(_)
                        | BroadcastScalar
                        | BroadcastQword
                        | Widen
                ),
            "reserved EVEX vvvv"
        );
        let tuple = if r & 16 != 0 {
            ensure!(
                (form == FusedSingle || name == "vpaddd") && m < 192,
                "unsupported EVEX broadcast or rounding"
            );
            32
        } else {
            form.tuple(bits)
        };
        let rm = if let BroadcastGpr(width) = form {
            // EVEX.B extends the integer register. There is no high bank
            // selected by EVEX.X, and opcode 7C has no memory form.
            ensure!(m >= 192 && p & 0x40 != 0, "invalid broadcast GPR");
            self.reg(usize::from((m & 7) | ((!p >> 2) & 8)), width)
        } else if m >= 192 {
            ensure!(form != Broadcast, "broadcast requires memory");
            vector((m & 7) | ((!p >> 2) & 24), form.register_bits(tuple))
        } else {
            self.rex = (!p >> 5) & 3;
            let mut mem = self.rm(m, tuple)?;
            if m >> 6 == 1
                && let Memory {
                    ref mut displacement,
                    ..
                } = mem
            {
                *displacement *= i32::from(tuple / 8);
            }
            mem
        };
        let a = vector(reg, bits);
        let b = vector(src, bits);
        let mut ops = match form {
            Move | FloatMove | HalfMove if store => vec![rm, a],
            Move | FloatMove | HalfMove | Broadcast | BroadcastGpr(_) | BroadcastScalar
            | BroadcastQword | Widen => vec![a, rm],
            Stream | Extract(_) => vec![rm, a],
            Shift(_) => vec![b, rm],
            _ => vec![a, b, rm],
        };
        if form.immediate() {
            ops.push(self.immediate(8, false)?);
        }
        if mask != 0 {
            ops.push(Register {
                name: MASK[mask as usize],
                bits: 64,
            });
        }
        *modifier = Some(match (store, zero) {
            (true, true) => "evex.store.z",
            (true, false) => "evex.store",
            (false, true) => "evex.z",
            _ => "evex",
        });
        Ok((name, ops, Flow::Next))
    }
}
fn id(o: Operand, bits: u16) -> Result<u8> {
    let Register { name, bits: actual } = o else {
        bail!("expected vector register")
    };
    ensure!(actual == bits, "wrong vector length");
    Ok(VECTORS[(bits / 128).trailing_zeros() as usize]
        .iter()
        .position(|&n| n == name)
        .context("invalid vector register")? as u8)
}
pub(super) fn encode(i: &Decoded, wide: bool) -> Result<encode::Encoded> {
    let &(name, map, pp, mut opcode, form, min) = FORMS
        .iter()
        .find(|x| {
            if x.0 != i.mnemonic {
                return false;
            }
            // VPBROADCASTD/Q have distinct GPR and XMM/memory encodings.
            let gpr = matches!(i.operands.get(1), Some(Register { bits: 32 | 64, .. }));
            match x.4 {
                BroadcastGpr(_) => gpr,
                BroadcastScalar | BroadcastQword => !gpr,
                _ => true,
            }
        })
        .context("unsupported EVEX opcode")?;
    let store = matches!(i.modifier, Some("evex.store" | "evex.store.z"));
    let zero = matches!(i.modifier, Some("evex.z" | "evex.store.z"));
    if store {
        opcode = match form {
            Move => 0x7f,
            FloatMove | HalfMove => opcode + 1,
            Stream => opcode,
            _ => bail!("invalid store direction"),
        };
    }
    let mut args = i.operands.as_slice();
    let mut mask = 0;
    if let [rest @ .., Register { name, bits: 64 }] = args
        && let Some(n) = MASK.iter().position(|k| k == name)
    {
        ensure!(n > 0 && form == Move, "invalid mask");
        mask = n as u8;
        args = rest;
    }
    let imm = if form.immediate() {
        let [
            rest @ ..,
            Operand::Immediate {
                raw,
                encoded_bits: 8,
                sign_extended: false,
            },
        ] = args
        else {
            bail!("invalid EVEX control")
        };
        args = rest;
        Some(u8::try_from(*raw)?)
    } else {
        None
    };
    let (dst, other, rm) = match (args, form) {
        ([x, y], Extract(_)) => (*y, None, *x),
        ([x, y], Move | FloatMove | HalfMove | Stream) if store => (*y, None, *x),
        (
            [x, y],
            Move | FloatMove | HalfMove | Broadcast | BroadcastGpr(_) | BroadcastScalar
            | BroadcastQword | Widen | Shift(_),
        ) => (*x, None, *y),
        ([x, y, z], Binary | Control | Insert | FusedSingle) => (*x, Some(*y), *z),
        _ => bail!("invalid EVEX operands"),
    };
    let Register { bits, .. } = dst else {
        bail!("expected vector")
    };
    ensure!(
        matches!(bits, 128 | 256 | 512) && bits >= min,
        "invalid vector width"
    );
    let (reg, src) = if let Shift(n) = form {
        (n, id(dst, bits)?)
    } else {
        (
            id(dst, bits)?,
            other.map(|o| id(o, bits)).transpose()?.unwrap_or(0),
        )
    };
    let broadcast =
        (form == FusedSingle || name == "vpaddd") && matches!(rm, Memory { bits: 32, .. });
    let tuple = if broadcast { 32 } else { form.tuple(bits) };
    let (ext, body, field) = if let Register { name, bits } = rm {
        ensure!(
            !matches!(form, Broadcast | HalfMove),
            "expected memory operand"
        );
        let n = if let BroadcastGpr(width) = form {
            ensure!(bits == width, "invalid broadcast GPR width");
            integer_view(name, bits).context("invalid broadcast GPR")?.0 as u8
        } else {
            id(rm, form.register_bits(tuple))?
        };
        (n >> 3, vec![192 | ((reg & 7) << 3) | (n & 7)], None)
    } else {
        ensure!(!matches!(form, BroadcastGpr(_)), "expected broadcast GPR");
        super::encode::vector_memory(reg & 7, rm, tuple, wide, true)?
    };
    let p = map | ((!reg & 8) << 4) | (!reg & 16) | ((!ext & 3) << 5);
    let q = pp | 4 | ((!src & 15) << 3);
    let r = mask
        | (u8::from(broadcast) << 4)
        | ((!src & 16) >> 1)
        | (((bits / 128).trailing_zeros() as u8) << 5)
        | if zero { 128 } else { 0 };
    let mut bytes = vec![98, p, q, r, opcode];
    bytes.extend(body);
    bytes.extend(imm);
    let decoded = if form == Stream {
        decode_slot(&bytes, 0)?
    } else {
        decode_typed(&bytes, 0)?
    };
    ensure!(
        decoded.mnemonic == name
            && decoded.operands == i.operands
            && decoded.modifier == i.modifier
            && decoded.flow == i.flow,
        "EVEX round-trip mismatch"
    );
    Ok(encode::Encoded {
        bytes,
        field: field.map(|n| n + 5),
    })
}
