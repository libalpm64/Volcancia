//! EVEX vector forms. The modifier preserves the encoding family even for
//! low XMM registers. A nonzero writemask is an explicit final operand.
use super::*;
use Operand::{Memory, Register};

pub(super) const MASK: [&str; 8] = ["k0", "k1", "k2", "k3", "k4", "k5", "k6", "k7"];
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
    BinaryBroadcast32,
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
type Encoding = (&'static str, u8, u8, u8, Form, u16);
const FORMS: &[Encoding] = &[
    ("vmovups", 1, 0, 0x10, FloatMove, 128),
    ("vmovsh", 5, 2, 0x10, HalfMove, 128),
    ("vmovaps", 1, 0, 0x28, FloatMove, 128),
    ("vmovntps", 1, 0, 0x2b, Stream, 128),
    ("vmovntdq", 1, 1, 0xe7, Stream, 128),
    ("vmaxps", 1, 0, 0x5f, Binary, 128),
    ("vmaxph", 5, 0, 0x5f, Binary, 128),
    ("vxorps", 1, 0, 0x57, Binary, 128),
    ("vfmadd132ps", 2, 1, 0x98, BinaryBroadcast32, 128),
    ("vfmadd213ps", 2, 1, 0xa8, BinaryBroadcast32, 128),
    ("vfmadd231ps", 2, 1, 0xb8, BinaryBroadcast32, 128),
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
    ("vpaddd", 1, 1, 0xfe, BinaryBroadcast32, 128),
    ("vpshufb", 2, 1, 0, Binary, 128),
    ("vaesenc", 2, 1, 0xdc, Binary, 128),
    ("vaesenclast", 2, 1, 0xdd, Binary, 128),
    ("vpbroadcastd", 2, 1, 0x7c, BroadcastGpr(32), 128),
    ("vpbroadcastq", 2, 129, 0x7c, BroadcastGpr(64), 128),
    ("vbroadcastf64x2", 2, 129, 0x1a, Broadcast, 256),
    ("vpclmulqdq", 3, 1, 0x44, Control, 128),
    ("vpternlogq", 3, 129, 0x25, Control, 128),
    ("vshufi64x2", 3, 129, 0x43, Control, 256),
    ("vinserti64x2", 3, 129, 0x38, Insert, 256),
    ("vextracti32x4", 3, 1, 0x39, Extract(128), 256),
    ("vextracti64x4", 3, 129, 0x3b, Extract(256), 512),
];
fn forms() -> impl Iterator<Item = Encoding> {
    FORMS.iter().copied().chain(
        sse::EVEX_SHIFTS
            .iter()
            .map(|&(name, pp, op, digit)| (name, 1, pp, op, Shift(digit), 128)),
    )
}

impl Form {
    fn store_opcode(self, opcode: u8) -> Option<u8> {
        match self {
            Move => Some(0x7f),
            FloatMove | HalfMove => Some(opcode + 1),
            Stream => Some(opcode),
            _ => None,
        }
    }

    // Three-operand forms read vvvv. Shifts instead use it as the destination.
    fn three_operands(self) -> bool {
        matches!(self, Binary | BinaryBroadcast32 | Control | Insert)
    }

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
        let (name, _, _, load_opcode, form, min) = forms()
            .find(|&(_, map, pp, op, f, _)| {
                map == p & 7
                    && pp == q & 131
                    && (opcode == op || f.store_opcode(op) == Some(opcode))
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
        let store = form.store_opcode(load_opcode) == Some(opcode);
        let mask = r & 7;
        let zero = r & 128 != 0;
        ensure!(
            bits >= min
                && (mask == 0 || form == Move)
                && (!zero || (mask != 0 && !(store && m < 192))),
            "invalid EVEX mask or length"
        );
        ensure!(
            src == 0 || form.three_operands() || matches!(form, Shift(_)),
            "reserved EVEX vvvv"
        );
        let tuple = if r & 16 != 0 {
            ensure!(
                form == BinaryBroadcast32 && m < 192,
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
        let mut ops = if form.three_operands() {
            vec![a, b, rm]
        } else if store || matches!(form, Extract(_)) {
            vec![rm, a]
        } else if matches!(form, Shift(_)) {
            vec![b, rm]
        } else {
            vec![a, rm]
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
    let (name, map, pp, mut opcode, form, min) = forms()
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
        opcode = form
            .store_opcode(opcode)
            .context("invalid store direction")?;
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
    let (dst, other, rm) = match args {
        [x, y, z] if form.three_operands() => (*x, Some(*y), *z),
        [x, y] if store || matches!(form, Extract(_)) => (*y, None, *x),
        [x, y] if !form.three_operands() && form != Stream => (*x, None, *y),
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
    let broadcast = form == BinaryBroadcast32 && matches!(rm, Memory { bits: 32, .. });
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
