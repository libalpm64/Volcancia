//! First containing interval in a strided table. Match typed operands,
//! including truncation of the upper endpoint and both unsigned tests.
use super::*;
#[cfg(test)]
#[path = "../../../../tests/unit/ir/cross_call_scan_indexed.rs"]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub(in super::super) struct Search {
    pub header: u32,
    pub lower: u32,
    pub upper: u32,
    pub latch: u32,
    pub exhausted: u32,
    pub found: u32,
    pub base: Location,
    pub index_offset: i64,
    pub cursor_offset: i64,
    pub limit_pointer_offset: i64,
    pub limit_field: i64,
    pub key_offset: i64,
    pub lower_field: i64,
    pub size_field: i64,
    pub stride: u64,
}

// Prove that v equals source, zero extended to v's width. Removing a
// low extract is sound only if every retained bit of source survives.
fn zero_copy(b: &Block, mut v: Value, source: &Definition) -> bool {
    for _ in 0..12 {
        if v == source.value {
            return true;
        }
        let Some(d) = def(b, v) else { return false };
        if d.ty.bits() < source.ty.bits() {
            return false;
        }
        match d.op {
            Op::Extend {
                source,
                signed: false,
            }
            | Op::Extract { source, offset: 0 } => v = source,
            _ => return false,
        }
    }
    false
}

fn branch(b: &Block) -> Option<(Value, &Target, &Target)> {
    if let Exit::Branch {
        condition,
        taken,
        otherwise,
    } = &b.exit
    {
        Some((*condition, taken, otherwise))
    } else {
        None
    }
}
fn less(b: &Block, v: Value) -> Option<(Value, Value)> {
    if let binary_op!(Binary::Ult, lhs, rhs) = def(b, v)?.op {
        Some((lhs, rhs))
    } else {
        None
    }
}
fn field(b: &Block, ptr: &Definition, load: &Definition, ty: Type) -> Option<i64> {
    if ptr.ty != Type::I64 || load.ty != ty {
        return None;
    }
    let at = read(load)?;
    let (p, n) = displacement(b, at).unwrap_or((at, 0));
    (p == ptr.value).then_some(n)
}
fn slot(b: &Block, load: &Definition, base: Location, ty: Type) -> Option<i64> {
    let (loc, n) = address(b, read(load)?)?;
    (loc == base && load.ty == ty).then_some(n)
}
fn bump(b: &Block, pair: &[&Definition], base: Location, ty: Type) -> Option<(i64, u64)> {
    let &[load, store] = pair else { return None };
    let Op::Store {
        address: at,
        source,
        alignment: 1,
        range: RangeTag::ProgramVisible,
    } = store.op
    else {
        return None;
    };
    if store.ty != ty || read(load)? != at {
        return None;
    }
    let (v, step) = displacement(b, source)?;
    (v == load.value && step > 0).then_some((slot(b, load, base, ty)?, step as u64))
}

pub(in super::super) fn find(f: &Function) -> Option<Search> {
    f.blocks.iter().find_map(|(&at, b)| {
        if let Exit::Jump { target } = &b.exit {
            derive(f, at, target.rva)
        } else {
            None
        }
    })
}

impl Search {
    pub fn valid(self, f: &Function) -> bool {
        derive(f, self.latch, self.header) == Some(self)
    }

    // All predicates use only the frame base and ordered memory. Never
    // accept a result that silently uses another loop-carried register.
    pub fn permits(self, loc: Location, f: &Function) -> bool {
        let identity = |from: u32, to: u32| {
            let b = &f.blocks[&from];
            b.params.get(&loc).is_some_and(|v| {
                b.exit
                    .edges(None)
                    .any(|t| t.rva == to && t.arguments.get(&loc) == Some(v))
            })
        };
        identity(self.header, self.lower)
            && identity(self.lower, self.upper)
            && identity(self.lower, self.latch)
            && identity(self.upper, self.latch)
            && identity(self.latch, self.header)
    }
}

fn derive(f: &Function, latch: u32, header: u32) -> Option<Search> {
    let h = f.blocks.get(&header)?;
    let l = f.blocks.get(&latch)?;
    if !matches!(&l.exit,Exit::Jump{target} if target.rva==header) {
        return None;
    }
    let (bound, go, exhausted) = branch(h)?;
    let lower = go.rva;
    let a = f.blocks.get(&lower)?;
    let (lo, skip, next) = branch(a)?;
    let upper = next.rva;
    let b = f.blocks.get(&upper)?;
    let (hi, miss, found) = branch(b)?;
    if skip.rva != latch
        || miss.rva != latch
        || BTreeSet::from([header, lower, upper, latch, found.rva, exhausted.rva]).len() != 6
        || [lower, upper, latch].contains(&f.range.begin_rva)
    {
        return None;
    }
    let ops = effects(l)?;
    if ops.len() != 4 {
        return None;
    }
    let (base, _) = address(l, read(ops[0])?)?;
    let (index_offset, 1) = bump(l, &ops[..2], base, Type::I32)? else {
        return None;
    };
    let (cursor_offset, stride) = bump(l, &ops[2..], base, Type::I64)?;
    // Check overlap modulo 2^64, including cells straddling address zero.
    if (index_offset.wrapping_sub(cursor_offset) as u64) < 8
        || (cursor_offset.wrapping_sub(index_offset) as u64) < 4
    {
        return None;
    }
    let reads = effects(h)?;
    let &[ptr, limit, index] = reads.as_slice() else {
        return None;
    };
    let (i, n) = less(h, bound)?;
    if i != index.value
        || slot(h, index, base, Type::I32)? != index_offset
        || !zero_copy(h, n, limit)
    {
        return None;
    }
    let limit_pointer_offset = slot(h, ptr, base, Type::I64)?;
    let limit_field = field(h, ptr, limit, Type::I16)?;

    let reads = effects(a)?;
    let &[cursor, start, key] = reads.as_slice() else {
        return None;
    };
    let (k, lo_value) = less(a, lo)?;
    let key_offset = slot(a, key, base, Type::I64)?;
    let lower_field = field(a, cursor, start, Type::I32)?;
    if k != key.value
        || slot(a, cursor, base, Type::I64)? != cursor_offset
        || !zero_copy(a, lo_value, start)
    {
        return None;
    }

    let reads = effects(b)?;
    let &[p, start, q, size, key] = reads.as_slice() else {
        return None;
    };
    if slot(b, p, base, Type::I64)? != cursor_offset
        || slot(b, q, base, Type::I64)? != cursor_offset
        || field(b, p, start, Type::I32)? != lower_field
        || slot(b, key, base, Type::I64)? != key_offset
    {
        return None;
    }
    let size_field = field(b, q, size, Type::I32)?;
    let Op::Not { source } = def(b, hi)?.op else {
        return None;
    };
    let (k, end) = less(b, source)?;
    if k != key.value
        || !b.definitions.iter().any(|d| {
            let binary_op!(Binary::Add, lhs, rhs) = d.op else {
                return false;
            };
            d.ty == Type::I32
                && zero_copy(b, end, d)
                && ((zero_copy(b, lhs, start) && zero_copy(b, rhs, size))
                    || (zero_copy(b, lhs, size) && zero_copy(b, rhs, start)))
        })
    {
        return None;
    }
    for (&at, block) in &f.blocks {
        for edge in block.exit.edges(None) {
            if (edge.rva == lower && at != header)
                || (edge.rva == upper && at != lower)
                || (edge.rva == latch && at != lower && at != upper)
            {
                return None;
            }
        }
    }
    let s = Search {
        header,
        lower,
        upper,
        latch,
        found: found.rva,
        exhausted: exhausted.rva,
        base,
        index_offset,
        cursor_offset,
        limit_pointer_offset,
        limit_field,
        key_offset,
        lower_field,
        size_field,
        stride,
    };
    s.permits(base, f).then_some(s)
}
