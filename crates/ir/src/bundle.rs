//! One producer for an x64 ALU status word, projected only where needed.
use super::{Bits, Type, Value};
use crate::cfg;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FlagKind {
    Add,
    Sub,
    Logic,
}

const CF: u16 = 1;
const OF: u16 = 1 << 11;
const STATUS: u16 = 0x8d5;

/// Demand after one instruction, in architectural bit positions.
#[derive(Clone, Copy, Debug)]
pub struct FlagDemand(pub(super) u16);

/// Local must-overwrite proof. Expose all status bits at block boundaries
/// and unfamiliar instructions. No proof crosses a call or a variable shift.
pub fn flag_plan(block: &cfg::Block) -> Vec<FlagDemand> {
    let mut live = STATUS;
    let mut plan = vec![FlagDemand(STATUS); block.instructions.len()];
    for (slot, loc) in plan.iter_mut().zip(&block.instructions).rev() {
        slot.0 = live;
        let i = &loc.instruction;
        live = match i.mnemonic {
            "cmp" | "test" | "add" | "sub" | "and" | "xor" | "or" | "neg" | "xadd" | "cmpxchg" => 0,
            "adc" | "sbb" => CF,
            "inc" | "dec" => live & CF,
            "adcx" => live | CF,
            "adox" => live | OF,
            "mov" | "movzx" | "movsx" | "movsxd" | "lea" | "not" | "nop" | "xchg" | "bswap"
            | "cdq" | "cqo" | "cdqe" | "push" | "pop" => live,
            _ => STATUS,
        };
    }
    plan
}

// The knownness rules mirror the scalar SSA operations. In particular
// subtraction of the same SSA value has a known borrow even for unknown bits.
pub(super) fn evaluate(
    kind: FlagKind,
    ty: Type,
    ids: [Value; 4],
    read: impl Fn(Value) -> Bits,
) -> Bits {
    let [lhs, rhs, first, result] = ids;
    let [a, b, f, r] = ids.map(read);
    let full = ty.mask();
    let sign = 1u64 << (ty.bits() - 1);
    let mut word = Bits::default();
    let mut set = |bit: u8, value: Option<bool>| {
        if let Some(v) = value {
            word.known |= 1 << bit;
            word.value |= u64::from(v) << bit;
        }
    };
    set(
        2,
        (r.known & 255 == 255).then_some((r.value as u8).count_ones().is_multiple_of(2)),
    );
    set(6, (r.value != 0 || r.known == full).then_some(r.value == 0));
    set(7, (r.known & sign != 0).then_some(r.value & sign != 0));
    if kind == FlagKind::Logic {
        set(0, Some(false));
        set(11, Some(false));
        // AF is architecturally undefined for logical operations.
        return word;
    }
    let ult = |x: Bits, y: Bits| {
        if (x.value | (full & !x.known)) < y.value {
            Some(true)
        } else if x.value >= (y.value | (full & !y.known)) {
            Some(false)
        } else {
            None
        }
    };
    let add = kind == FlagKind::Add;
    let carry = if add {
        ult(f, a)
    } else if lhs == rhs {
        Some(false)
    } else {
        ult(a, b)
    };
    let second = if first == result {
        Some(false)
    } else if add {
        ult(r, f)
    } else {
        ult(f, r)
    };
    set(
        0,
        match (carry, second) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        },
    );
    let ab = if lhs == rhs {
        Bits {
            known: full,
            value: 0,
        }
    } else {
        let known = a.known & b.known;
        Bits {
            value: (a.value ^ b.value) & known,
            known,
        }
    };
    set(
        4,
        (ab.known & r.known & 16 != 0).then_some((ab.value ^ r.value) & 16 != 0),
    );
    let signs = (ab.known & sign != 0).then_some((ab.value & sign != 0) ^ add);
    let changed = (a.known & r.known & sign != 0).then_some((a.value ^ r.value) & sign != 0);
    set(
        11,
        match (signs, changed) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
    );
    word
}

#[cfg(test)]
#[path = "../../../tests/unit/ir/bundle.rs"]
mod tests;
