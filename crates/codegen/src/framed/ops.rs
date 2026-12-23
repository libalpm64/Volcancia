//! Shared mnemonic sets for frame analysis. Membership alone never proves
//! operand shape, implicit writes, stack safety or selector availability.
//! Keep IMUL separate because its one-operand form also writes RDX.

pub(super) fn basic_integer(op: &str) -> bool {
    matches!(
        op,
        "mov"
            | "movzx"
            | "movsx"
            | "movsxd"
            | "lea"
            | "add"
            | "sub"
            | "or"
            | "xor"
            | "and"
            | "shr"
            | "sar"
            | "rol"
            | "ror"
            | "shl"
            | "inc"
            | "dec"
            | "neg"
            | "not"
    )
}

pub(super) fn integer(op: &str) -> bool {
    basic_integer(op)
        || matches!(
            op,
            "bswap" | "sbb" | "adc" | "popcnt" | "tzcnt" | "lzcnt" | "bsf" | "bsr"
        )
}

pub(super) fn scalar_sse(op: &str) -> bool {
    matches!(
        op,
        "cvtsi2sd"
            | "cvtsi2ss"
            | "cvttsd2si"
            | "cvttss2si"
            | "cvtss2sd"
            | "cvtsd2ss"
            | "comisd"
            | "comiss"
            | "ucomisd"
            | "ucomiss"
            | "addsd"
            | "addss"
            | "subsd"
            | "subss"
            | "mulsd"
            | "mulss"
            | "divsd"
            | "divss"
            | "minsd"
            | "minss"
            | "maxsd"
            | "maxss"
    )
}
