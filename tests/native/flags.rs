use volcanica::ir::{Location, Location::*};

pub const FLAGS: [(Location, u32); 7] = [
    (Cf, 0),
    (Pf, 2),
    (Af, 4),
    (Zf, 6),
    (Sf, 7),
    (Df, 10),
    (Of, 11),
];

// Only compare architecturally defined flags against the CPU. For every
// other flag require the interpreter to report an unknown bit.
pub fn defined_flag(name: &str, b: u64, flag: Location) -> bool {
    match name {
        name if name.starts_with("div") || name.starts_with("idiv") => flag == Df,
        "bsf64" | "bsr64" => matches!(flag, Zf | Df),
        "tzcnt32" | "lzcnt64" => matches!(flag, Cf | Zf | Df),
        name if name.starts_with("bt") => matches!(flag, Cf | Zf | Df),
        "logical" | "parity8" => flag != Af,
        "countdown" if b & 7 == 0 => flag != Af,
        "imul64" | "imul16" | "imul8" | "mul_high" | "imul_high" => matches!(flag, Cf | Of | Df),
        "rol8" | "ror64" | "rcl8" | "rcr16" | "rcl64" | "rcr32" => {
            let n = b & if name.ends_with("64") { 63 } else { 31 };
            flag != Of || n <= 1
        }
        "shl64" | "shr32" | "sar16" | "shl8" | "shr8" => {
            let n = b & if name == "shl64" { 63 } else { 31 };
            match flag {
                Af => n == 0,
                Of => n <= 1,
                Cf if matches!(name, "shl8" | "shr8") => n < 8,
                _ => true,
            }
        }
        _ => true,
    }
}
