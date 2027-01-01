//! Generated lane expressions and specialized lowering for operations that
//! need wider operands, scalar counts or access to neighboring elements.
use super::{
    Binary, Builder, Op,
    Type::{self, I8, I16, I32, I64},
    Value,
};

#[derive(Clone, Copy)]
pub(super) enum Rule {
    Expression(Type, fn(&mut Builder, Value, Value) -> Value),
    Shift(Type, Binary),
    Elements(Type, Element),
    Widen(Type, Type, bool),
    Pack(Type, Type, bool),
    MulDwords(bool),
    Dot(Type),
    ShuffleDwords(bool),
    ShuffleWords(usize),
    ShuffleDoubles,
    ShuffleBytes,
    Unpack(Type, bool),
    MoveHigh,
    Blend(Type),
    Horizontal(Binary),
    SumGaps,
    AddDwords,
}

#[derive(Clone, Copy)]
pub(super) enum Element {
    Absolute,
    Average,
    RoundedProduct,
    Equal,
    Greater,
    Min(bool),
    Max(bool),
    Saturate(Binary, bool),
}
use {Element::*, Rule::*};

// Substitute the same concrete width into every cast in a pattern.
// For example u16(right(u64(u32(x)), count)) must never match.
macro_rules! lane {
    ($u:ident, $ty:ident $(, $i:ident $(, $sat:ident, $usat:ident)?)?) => {
        macro_rules! $u {
            (left(x, count)) => { Shift(Type::$ty, Binary::Shl) };
            (right(u64($u(x)), count)) => { Shift(Type::$ty, Binary::LShr) };
            (equal(u64($u(x ^ y)))) => { Elements(Type::$ty, Equal) };
            $(
            (arithmetic(i64($i(x)), count)) => { Shift(Type::$ty, Binary::AShr) };
            (maximum(i64($i(y)), -i64($i(y)))) => { Elements(Type::$ty, Absolute) };
            (greater(i64($i(x)), i64($i(y)))) => { Elements(Type::$ty, Greater) };
            (minimum(i64($i(x)), i64($i(y)))) => { Elements(Type::$ty, Min(true)) };
            (minimum(i64($u(x)), i64($u(y)))) => { Elements(Type::$ty, Min(false)) };
            (maximum(i64($i(x)), i64($i(y)))) => { Elements(Type::$ty, Max(true)) };
            (maximum(i64($u(x)), i64($u(y)))) => { Elements(Type::$ty, Max(false)) };
            $(
            ((u64($u(x)) + u64($u(y)) + 1) >> 1) => { Elements(Type::$ty, Average) };
            ($sat(i64($i(x)) + i64($i(y)))) => { Elements(Type::$ty, Saturate(Binary::Add, true)) };
            ($sat(i64($i(x)) - i64($i(y)))) => { Elements(Type::$ty, Saturate(Binary::Sub, true)) };
            ($usat(i64($u(x)) + i64($u(y)))) => { Elements(Type::$ty, Saturate(Binary::Add, false)) };
            ($usat(i64($u(x)) - i64($u(y)))) => { Elements(Type::$ty, Saturate(Binary::Sub, false)) };
            )?
            )?
        }
    };
}
lane!(u8, I8, i8, sat8, usat8);
lane!(u16, I16, i16, sat16, usat16);
lane!(u32, I32, i32);
lane!(u64, I64);

macro_rules! binary_rules {
    // Bindings after the layout are ordinary VC, including helper calls.
    (@inputs $(fn $intrinsic:ident ($($args:tt)*) { $($body:tt)* })*
     let x = symbolic<u64>("x")
     let y = symbolic<u64>("y")
     let count = symbolic<u64>("count")
     let bit = symbolic<u64>("bit")
     let narrow = symbolic<u64>("narrow")
     let x0 = symbolic<u64>("x0")
     let x1 = symbolic<u64>("x1")
     let y0 = symbolic<u64>("y0")
     let y1 = symbolic<u64>("y1")
     let half = bit >> 6
     let lo = choose(x0, y0, half)
     let hi = choose(x1, y1, half)
     let pair = at(lo, hi, (bit & 63) << 1)
     $($rest:tt)*) => {};
    (@inputs $($bad:tt)*) => { compile_error!("invalid packed VC input layout") };

    // A widening cast fixes the stride. A different divisor cannot match.
    (@lane u16 (i8(narrow >> (bit / 2)))) => { Widen(I8, I16, true) };
    (@lane u16 (u8(narrow >> (bit / 2)))) => { Widen(I8, I16, false) };
    (@lane u32 (i8(narrow >> (bit / 4)))) => { Widen(I8, I32, true) };
    (@lane u32 (u8(narrow >> (bit / 4)))) => { Widen(I8, I32, false) };
    (@lane u64 (i8(narrow >> (bit / 8)))) => { Widen(I8, I64, true) };
    (@lane u64 (u8(narrow >> (bit / 8)))) => { Widen(I8, I64, false) };
    (@lane u32 (i16(narrow >> (bit / 2)))) => { Widen(I16, I32, true) };
    (@lane u32 (u16(narrow >> (bit / 2)))) => { Widen(I16, I32, false) };
    (@lane u64 (i16(narrow >> (bit / 4)))) => { Widen(I16, I64, true) };
    (@lane u64 (u16(narrow >> (bit / 4)))) => { Widen(I16, I64, false) };
    (@lane u64 (i32(narrow >> (bit / 2)))) => { Widen(I32, I64, true) };
    (@lane u64 (u32(narrow >> (bit / 2)))) => { Widen(I32, I64, false) };
    (@lane u8 (sat8(i64(i16(pair))))) => { Pack(I16, I8, true) };
    (@lane u8 (usat8(i64(i16(pair))))) => { Pack(I16, I8, false) };
    (@lane u16 (sat16(i64(i32(pair))))) => { Pack(I32, I16, true) };
    (@lane u16 (usat16(i64(i32(pair))))) => { Pack(I32, I16, false) };

    (@lane u16 ((i64(i16(x)) * i64(i16(y))) >> 16)) => { Expression(I16, |b,x,y| b.binary(I16, Binary::SMulHigh, x, y)) };
    (@lane u16 ((u64(u16(x)) * u64(u16(y))) >> 16)) => { Expression(I16, |b,x,y| b.binary(I16, Binary::UMulHigh, x, y)) };
    (@lane u16 ((i64(i16(x)) * i64(i16(y)) + 16384) >> 15)) => { Elements(I16, RoundedProduct) };
    (@lane u64 (i64(i32(x)) * i64(i32(y)))) => { MulDwords(true) };
    (@lane u64 (u64(u32(x)) * u64(u32(y)))) => { MulDwords(false) };
    (@lane u32 (i64(i16(x)) * i64(i16(y)) + i64(i16(x >> 16)) * i64(i16(y >> 16)))) => { Dot(I16) };
    (@lane u16 (sat16(i64(u8(x)) * i64(i8(y)) + i64(u8(x >> 8)) * i64(i8(y >> 8))))) => { Dot(I8) };

    (@lane u32 (dword(y0, y1, bit, count))) => { ShuffleDwords(false) };
    (@lane u32 (dword(lo, hi, bit, count))) => { ShuffleDwords(true) };
    (@lane u64 (choose(lo, hi, count >> half))) => { ShuffleDoubles };
    (@lane u16 (choose(word(y0, bit, count), y, half))) => { ShuffleWords(0) };
    (@lane u16 (choose(y, word(y1, bit, count), half))) => { ShuffleWords(1) };
    (@lane u8 (at(x0, x1, (y & 15) << 3) & equal((y >> 7) & 1))) => { ShuffleBytes };

    (@lane u8 (zip(x0, y0, bit, 8))) => { Unpack(I8, false) };
    (@lane u8 (zip(x1, y1, bit, 8))) => { Unpack(I8, true) };
    (@lane u16 (zip(x0, y0, bit, 16))) => { Unpack(I16, false) };
    (@lane u16 (zip(x1, y1, bit, 16))) => { Unpack(I16, true) };
    (@lane u32 (zip(x0, y0, bit, 32))) => { Unpack(I32, false) };
    (@lane u32 (zip(x1, y1, bit, 32))) => { Unpack(I32, true) };
    (@lane u64 (choose(x0, y0, half))) => { Unpack(I64, false) };
    (@lane u64 (choose(x1, y1, half))) => { Unpack(I64, true) };
    (@lane u64 (choose(y1, x1, half))) => { MoveHigh };
    (@lane u16 (choose(x, y, count >> (bit / 16)))) => { Blend(I16) };
    (@lane u32 (choose(x, y, count >> (bit / 32)))) => { Blend(I32) };
    (@lane u64 (choose(x, y, count >> (bit / 64)))) => { Blend(I64) };
    (@lane u32 (pair + (pair >> 32))) => { Horizontal(Binary::Add) };
    (@lane u32 (pair - (pair >> 32))) => { Horizontal(Binary::Sub) };
    (@lane u64 (sum_gaps(x, y))) => { SumGaps };

    (@lane u8 $e:tt) => { u8!$e };
    (@lane u16 $e:tt) => { u16!$e };
    (@lane u32 $e:tt) => { u32!$e };
    (@lane u64 $e:tt) => { u64!$e };
    ($name:ident : $ty:ident $e:tt) => { binary_rules!(@lane $ty $e) };
}

include!(concat!(env!("OUT_DIR"), "/binary_rules.rs"));
