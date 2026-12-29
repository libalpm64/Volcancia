//! Bit-pattern scalar operations for independent fragment replay. The oracle
//! uses default round-to-nearest, masked exceptions, and gradual underflow.
//! MXCSR status is not part of the integer machine's observable state.
use super::Type::{self, I8, I32, I64};
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ScalarFloat {
    FromSigned,
    ToSignedTruncate,
    ToSignedNearest,
    Convert,
    Compare,
    QuietCompare,
    /// Legacy CMP predicate producing a full lane mask.
    Mask(u8),
    /// Round to an integral float using an explicit SSE rounding mode.
    Round(u8),
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    ReciprocalEstimate,
    ReciprocalSqrtEstimate,
    Min,
    Max,
}

impl ScalarFloat {
    pub(super) fn valid(self, a: Type, b: Type, out: Type) -> bool {
        matches!(b, I32 | I64)
            && match self {
                Self::ReciprocalEstimate | Self::ReciprocalSqrtEstimate => {
                    cfg!(target_arch = "x86_64") && a == I32 && b == I32 && out == I32
                }
                Self::Round(mode) => mode < 4 && a == b && out == b,
                Self::Mask(p) => p < 8 && a == b && out == b,
                Self::Compare | Self::QuietCompare => a == b && out == I8,
                Self::FromSigned | Self::ToSignedTruncate | Self::ToSignedNearest => {
                    a == b && matches!(out, I32 | I64)
                }
                Self::Convert => a == b && matches!(out, I32 | I64) && b != out,
                _ => a == b && out == b,
            }
    }

    pub(super) fn eval(self, input: Type, out: Type, a: u64, b: u64) -> u64 {
        use ScalarFloat::*;
        // Estimates are CPU-specific. Replay the host SSE instruction and
        // retain the guest opcode for emission. Never fold to 1/x or 1/sqrt(x).
        #[cfg(target_arch = "x86_64")]
        if matches!(self, ReciprocalEstimate | ReciprocalSqrtEstimate) {
            let src = safe_arch::m128::from_bits([b as u32, 0, 0, 0]);
            let result = if self == ReciprocalEstimate {
                safe_arch::reciprocal_m128_s(src)
            } else {
                safe_arch::reciprocal_sqrt_m128_s(src)
            };
            return result.to_bits()[0].into();
        }
        if self == FromSigned {
            let n = if input == I32 {
                b as i32 as i64
            } else {
                b as i64
            };
            return if out == I32 {
                u64::from((n as f32).to_bits())
            } else {
                (n as f64).to_bits()
            };
        }
        if matches!(self, ToSignedTruncate | ToSignedNearest) {
            let n = if input == I32 {
                f32::from_bits(b as u32) as f64
            } else {
                f64::from_bits(b)
            };
            let n = if self == ToSignedNearest {
                n.round_ties_even()
            } else {
                n.trunc()
            };
            let limit = if out == I32 {
                2147483648.0
            } else {
                9223372036854775808.0
            };
            return if (-limit..limit).contains(&n) {
                n as i64 as u64 & out.mask()
            } else {
                1 << (out.bits() - 1)
            };
        }
        if self == Convert {
            return if out == I64 {
                (f32::from_bits(b as u32) as f64).to_bits()
            } else {
                u64::from((f64::from_bits(b) as f32).to_bits())
            };
        }
        macro_rules! scalar {
            ($x:expr,$y:expr,$quiet:expr,$indef:expr) => {{
                let (x, y) = ($x, $y);
                match self {
                    Mask(p) => {
                        let unordered = x.is_nan() || y.is_nan();
                        let test = match p & 3 {
                            0 => x == y,
                            1 => x < y,
                            2 => x <= y,
                            _ => unordered,
                        };
                        if test ^ (p & 4 != 0) { out.mask() } else { 0 }
                    }
                    Compare | QuietCompare => {
                        if x.is_nan() || y.is_nan() {
                            0x45
                        } else if x == y {
                            0x40
                        } else if x < y {
                            1
                        } else {
                            0
                        }
                    }
                    Min => {
                        if x < y {
                            a
                        } else {
                            b
                        }
                    }
                    Max => {
                        if x > y {
                            a
                        } else {
                            b
                        }
                    }
                    Round(_) | Sqrt if y.is_nan() => b | $quiet,
                    Round(mode) => u64::from(
                        match mode {
                            0 => y.round_ties_even(),
                            1 => y.floor(),
                            2 => y.ceil(),
                            _ => y.trunc(),
                        }
                        .to_bits(),
                    ),
                    Sqrt if y < 0.0 => $indef,
                    Sqrt => u64::from(y.sqrt().to_bits()),
                    _ if x.is_nan() => a | $quiet,
                    _ if y.is_nan() => b | $quiet,
                    _ => {
                        let z = match self {
                            Add => x + y,
                            Sub => x - y,
                            Mul => x * y,
                            Div => x / y,
                            _ => unreachable!(),
                        };
                        if z.is_nan() {
                            $indef
                        } else {
                            u64::from(z.to_bits())
                        }
                    }
                }
            }};
        }
        if input == I32 {
            scalar!(
                f32::from_bits(a as u32),
                f32::from_bits(b as u32),
                1 << 22,
                0xffc00000
            )
        } else {
            scalar!(
                f64::from_bits(a),
                f64::from_bits(b),
                1 << 51,
                0xfff8000000000000
            )
        }
    }
}
