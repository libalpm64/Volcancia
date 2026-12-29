//! SIMD primitives local to a 128-bit lane. Each projection defines one
//! qword. The floating-point primitives operate on one qword per input.
use serde::Serialize;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SimdLane {
    ByteShuffle,
    ImplicitStringIndex(u8),
    ShiftLeft(u8),
    ShiftRight(u8),
    Carryless(u8),
    AesRound,
    AesLast,
    AddDwords,
    Ternary(u8),
    MaxHalf,
    FusedAddSingles,
    FusedSubSingles,
    FusedNegAddSingles,
    FusedAddDouble,
    FusedSubDouble,
    FusedNegAddDouble,
}

// VMAXPH forwards the second payload on an unordered comparison or a
// signed zero tie. Compare the remaining binary16 patterns in numeric order.
fn max_half(x: u16, y: u16) -> u16 {
    let key = |n: u16| if n & 0x8000 == 0 { n ^ 0x8000 } else { !n };
    if x & 0x7fff > 0x7c00 || y & 0x7fff > 0x7c00 || (x | y) & 0x7fff == 0 || key(x) <= key(y) {
        y
    } else {
        x
    }
}

fn fused_single(kind: SimdLane, x: u32, y: u32, z: u32) -> u32 {
    // Quiet the first NaN in arithmetic operand order. For invalid
    // products or infinite cancellation x86 returns the indefinite NaN.
    let [a, b, c] = [x, y, z].map(f32::from_bits);
    for n in [a, b, c] {
        if n.is_nan() {
            return n.to_bits() | 0x0040_0000;
        }
    }
    // The sign change applies to the arithmetic, never to an input NaN.
    let value = match kind {
        SimdLane::FusedSubSingles => a.mul_add(b, -c),
        SimdLane::FusedNegAddSingles => (-a).mul_add(b, c),
        _ => a.mul_add(b, c),
    };
    if value.is_nan() {
        0xffc0_0000
    } else {
        value.to_bits()
    }
}

// PCMPISTRI returns a zero-extended index and six status bits. Keep the
// low dword for ECX and pack the flags at their RFLAGS offsets in the
// high dword. Neither vector operand is modified.
fn implicit_string_index(left: u128, right: u128, control: u8) -> u64 {
    let width = if control & 1 == 0 { 8 } else { 16 };
    let count = 128 / width;
    let element = |v: u128, i: usize| {
        let shifted = (v >> (i * width)) as i32;
        let low = shifted << (32 - width);
        if control & 2 == 0 {
            ((low as u32) >> (32 - width)) as i32
        } else {
            low >> (32 - width)
        }
    };
    let len = |v| (0..count).find(|&i| element(v, i) == 0).unwrap_or(count);
    let (n, m) = (len(left), len(right));
    let mut mask = 0u32;
    for j in 0..count {
        let b = element(right, j);
        let bit = match (control >> 2) & 3 {
            0 => j < m && (0..n).any(|i| element(left, i) == b),
            1 => {
                j < m
                    && (0..n / 2)
                        .any(|k| (element(left, 2 * k)..=element(left, 2 * k + 1)).contains(&b))
            }
            2 => {
                if j < n && j < m {
                    element(left, j) == b
                } else {
                    j >= n && j >= m
                }
            }
            // A prefix may extend beyond the physical end of the right lane.
            // An earlier NUL invalidates a required element.
            _ => (0..n.min(count - j))
                .all(|i| j + i < m && element(left, i) == element(right, j + i)),
        };
        mask |= u32::from(bit) << j;
    }
    match (control >> 4) & 3 {
        1 => mask ^= (1 << count) - 1,
        3 => mask ^= (1 << m) - 1,
        _ => {}
    }
    let index = if mask == 0 {
        count as u32
    } else if control & 64 == 0 {
        mask.trailing_zeros()
    } else {
        31 - mask.leading_zeros()
    };
    let flags = u32::from(mask != 0)
        | (u32::from(m < count) << 6)
        | (u32::from(n < count) << 7)
        | ((mask & 1) << 11);
    u64::from(index) | (u64::from(flags) << 32)
}

impl SimdLane {
    pub(super) fn eval(self, high: bool, [a, b, c, d]: [u64; 4]) -> u64 {
        let pair = |l, h| u128::from(l) | (u128::from(h) << 64);
        let x = pair(a, b);
        let y = pair(c, d);
        let value = match self {
            Self::ImplicitStringIndex(control) => return implicit_string_index(x, y, control),
            Self::FusedAddDouble | Self::FusedSubDouble | Self::FusedNegAddDouble => {
                let [x, y, z] = [a, b, c].map(f64::from_bits);
                // NaN precedence follows arithmetic operand order. Quiet
                // the selected payload before applying any sign changes.
                for n in [x, y, z] {
                    if n.is_nan() {
                        return n.to_bits() | 0x0008_0000_0000_0000;
                    }
                }
                let result = match self {
                    Self::FusedSubDouble => x.mul_add(y, -z),
                    Self::FusedNegAddDouble => (-x).mul_add(y, z),
                    _ => x.mul_add(y, z),
                };
                return if result.is_nan() {
                    0xfff8_0000_0000_0000
                } else {
                    result.to_bits()
                };
            }
            Self::MaxHalf => {
                return [0, 16, 32, 48].into_iter().fold(0u64, |out, shift| {
                    out | (u64::from(max_half((a >> shift) as u16, (b >> shift) as u16)) << shift)
                });
            }
            Self::FusedAddSingles | Self::FusedSubSingles | Self::FusedNegAddSingles => {
                return [0, 32].into_iter().fold(0u64, |out, shift| {
                    let [x, y, z] = [a, b, c].map(|n| (n >> shift) as u32);
                    out | (u64::from(fused_single(self, x, y, z)) << shift)
                });
            }
            Self::ShiftLeft(n) => x.checked_shl(8 * u32::from(n)).unwrap_or(0),
            Self::ShiftRight(n) => x.checked_shr(8 * u32::from(n)).unwrap_or(0),
            Self::ByteShuffle => {
                let bytes = x.to_le_bytes();
                u128::from_le_bytes(y.to_le_bytes().map(|i| {
                    if i & 128 != 0 {
                        0
                    } else {
                        bytes[usize::from(i & 15)]
                    }
                }))
            }
            Self::Carryless(control) => {
                let left = u128::from(if control & 1 == 0 { a } else { b });
                let right = if control & 16 == 0 { c } else { d };
                let mut product = 0;
                for k in 0..64 {
                    if (right >> k) & 1 != 0 {
                        product ^= left << k;
                    }
                }
                product
            }
            Self::AddDwords => {
                let mut out = 0u128;
                for shift in [0, 32, 64, 96] {
                    let sum = ((x >> shift) as u32).wrapping_add((y >> shift) as u32);
                    out |= u128::from(sum) << shift;
                }
                out
            }
            Self::Ternary(table) => {
                let mut result = 0;
                for k in 0..8 {
                    if table & (1 << k) != 0 {
                        result |= (if k & 4 != 0 { a } else { !a })
                            & (if k & 2 != 0 { b } else { !b })
                            & (if k & 1 != 0 { c } else { !c });
                    }
                }
                return result;
            }
            Self::AesRound | Self::AesLast => {
                let bytes = x.to_le_bytes();
                let mut out = [0; 16];
                for (col, chunk) in out.as_chunks_mut::<4>().0.iter_mut().enumerate() {
                    for (row, v) in chunk.iter_mut().enumerate() {
                        *v = SBOX[usize::from(bytes[4 * ((col + row) % 4) + row])];
                    }
                    if self == Self::AesRound {
                        let v = [chunk[0], chunk[1], chunk[2], chunk[3]];
                        let all = v[0] ^ v[1] ^ v[2] ^ v[3];
                        for k in 0..4 {
                            let t = v[k] ^ v[(k + 1) % 4];
                            chunk[k] ^= all ^ (t << 1) ^ if t & 128 == 0 { 0 } else { 27 };
                        }
                    }
                }
                u128::from_le_bytes(out) ^ y
            }
        };
        (value >> if high { 64 } else { 0 }) as u64
    }
}
// AES instruction substitution table. For instruction evaluation only.
const SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];
#[cfg(test)]
#[path = "../../../tests/unit/ir/simd.rs"]
mod tests;
