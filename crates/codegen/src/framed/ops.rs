//! Shared mnemonic sets for frame analysis. Membership alone never proves
//! operand shape, implicit writes, stack safety or selector availability.
//! Keep IMUL separate because its one-operand form also writes RDX.

// Each row gives independent permissions. Adding an analysis or a new
// mnemonic grants nothing by default, even for closely related proofs.
#[derive(Clone, Copy)]
pub(super) enum Proof {
    Scalar,
    Basic,
    Integer,
    HomeOutput,
    BoundsLoad,
    LocalCursor,
    Indexed,
    LeafOutput,
    Aligned,
    Dynamic,
    Tail,
    TailExtended,
    Locked,
    PairedLocked,
}

// Keep the table declarative. Rust checks both sides of each row and
// rejects duplicate mnemonic patterns when expanding the match.
macro_rules! proof_rules {
    ($table:ident; $($($name:literal)|+ => $($proof:ident)|+,)+) => {
        impl $table {
            #[deny(unreachable_patterns)]
            pub(super) fn allows(self, name: &str) -> bool {
                match name {
                    $($($name)|+ => matches!(self, $($table::$proof)|+),)+
                    _ => false,
                }
            }
        }
    };
}

proof_rules! { Proof;
    "add" | "and" | "sub" | "xor" => Scalar | Basic | Integer | HomeOutput | BoundsLoad
        | LocalCursor | Indexed | LeafOutput | Aligned | Dynamic | Tail | TailExtended | Locked
        | PairedLocked,
    "mov" => Scalar | Basic | Integer | HomeOutput | BoundsLoad | LocalCursor | Indexed
        | LeafOutput | Aligned | Dynamic | Tail | TailExtended,
    "or" => Scalar | Basic | Integer | HomeOutput | BoundsLoad | LocalCursor | Indexed
        | LeafOutput | Aligned | Dynamic | Locked | PairedLocked,
    "inc" => Scalar | Basic | Integer | HomeOutput | BoundsLoad | LocalCursor | Dynamic | Tail
        | TailExtended | Locked | PairedLocked,
    "lea" => Scalar | Basic | Integer | HomeOutput | BoundsLoad | LocalCursor | LeafOutput
        | Aligned | Dynamic | Tail | TailExtended,
    "movsxd" => Scalar | Basic | Integer | HomeOutput | BoundsLoad | LocalCursor | Indexed
        | LeafOutput | Dynamic | TailExtended,
    "movzx" => Scalar | Basic | Integer | HomeOutput | BoundsLoad | LocalCursor | Indexed
        | Dynamic | Tail | TailExtended,
    "dec" => Scalar | Basic | Integer | HomeOutput | BoundsLoad | LocalCursor | Dynamic | Locked
        | PairedLocked,
    "cmp" | "test" => BoundsLoad | LocalCursor | Indexed | LeafOutput | Aligned | Dynamic | Tail
        | TailExtended,
    "movsx" => Scalar | Basic | Integer | HomeOutput | BoundsLoad | LocalCursor | Indexed
        | TailExtended,
    "shl" | "shr" => Scalar | Basic | Integer | LocalCursor | LeafOutput | Aligned | Tail
        | TailExtended,
    "neg" => Scalar | Basic | Integer | Dynamic,
    "nop" => BoundsLoad | LocalCursor | LeafOutput | Aligned,
    "not" => Scalar | Basic | Integer | TailExtended,
    "sar" => Scalar | Basic | Integer | LeafOutput,
    "rol" | "ror" => Basic | Integer | TailExtended,
    "cmpxchg" | "xadd" => Locked | PairedLocked,
    "sbb" => Integer | Dynamic,
    "adc" | "bsf" | "bsr" | "bswap" | "lzcnt" | "popcnt" | "tzcnt" => Integer,
    "cdqe" | "sete" => Dynamic,
    "cmovb" | "kmovq" | "kmovw" => Aligned,
    "xchg" => Locked,
}

// Home permissions are independent of general frame proofs. Even for
// a shared opcode, the caller must verify its operands and implicit effects.
#[derive(Clone, Copy)]
pub(super) enum Home {
    Release,
    ReleaseMove,
    CapturedBase,
    VectorRead,
    IntegerRead,
    ArgumentAccess,
    Reload,
    Independent,
    Delayed,
    CaptureStore,
    PreserveCapture,
}

proof_rules! { Home;
    "movaps" => ReleaseMove | CapturedBase | ArgumentAccess | Reload | Independent | Delayed
        | CaptureStore | PreserveCapture,
    "movsd" | "movss" => Release | ReleaseMove | CapturedBase | Reload | Delayed | CaptureStore
        | PreserveCapture,
    "movdqa" | "movdqu" | "movups" => ReleaseMove | CapturedBase | ArgumentAccess | Reload
        | Independent | Delayed,
    "movd" | "movq" => Release | CapturedBase | Reload | Independent | Delayed,
    "xorpd" | "xorps" => Release | CapturedBase | Independent | Delayed | PreserveCapture,
    "mov" => ReleaseMove | ArgumentAccess | Reload | CaptureStore | PreserveCapture,
    "movapd" => ReleaseMove | CapturedBase | Delayed | CaptureStore | PreserveCapture,
    "pxor" => Release | CapturedBase | Independent | Delayed,
    "shufps" => Release | VectorRead | Independent | Delayed,
    "adc" | "sbb" => CapturedBase | IntegerRead | Independent,
    "nop" => CapturedBase | Delayed | PreserveCapture,
    "imul" => Release | IntegerRead | Delayed,
    "shufpd" => Release | VectorRead | Delayed,
    "movsx" | "movsxd" | "movzx" => ArgumentAccess | Reload,
    "prefetcht0" | "prefetcht1" | "rol" | "ror" | "sar" | "shl" | "shr" => CapturedBase
        | Independent,
    "cmp" | "test" => Delayed | PreserveCapture,
    "add" | "sub" => IntegerRead | PreserveCapture,
    "bsf" | "bsr" | "lzcnt" | "popcnt" | "tzcnt" => IntegerRead | Independent,
    "unpcklpd" => Release | Independent,
    "unpcklps" => Release | Delayed,
    "movupd" => ReleaseMove | CapturedBase,
    "addsd" | "addss" | "cvtsd2ss" | "cvtsi2sd" | "cvtsi2ss" | "cvtss2sd" | "divsd" | "divss"
        | "mulsd" | "mulss" | "subsd" | "subss" => VectorRead | Delayed,
    "lea" => ArgumentAccess,
    "bt" | "neg" | "not" | "pop" => CapturedBase,
    "addps" | "andps" | "call" | "cmova" | "cmovae" | "cmovb" | "cmovbe" | "cmove" | "cmovg"
        | "cmovge" | "cmovl" | "cmovle" | "cmovne" | "divps" | "jmp" | "movhlps" | "movlhps"
        | "mulps" | "orps" | "subps" | "unpckhps" => Delayed,
    "btc" | "btr" | "bts" | "prefetchw" | "psrldq" | "shld" | "shrd" | "unpckhpd"
        | "xchg" => Independent,
    "and" | "or" | "xor" => IntegerRead,
    "cvtdq2pd" | "cvtps2pd" => Release,
    "comisd" | "comiss" | "maxsd" | "maxss" | "minsd" | "minss" | "ucomisd"
        | "ucomiss" => VectorRead,
}

pub(super) fn basic_integer(op: &str) -> bool {
    Proof::Basic.allows(op)
}

pub(super) fn integer(op: &str) -> bool {
    Proof::Integer.allows(op)
}

pub(super) use volcanica_ir::simd_rules::scalar_sse;

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_ops.rs"]
mod tests;
