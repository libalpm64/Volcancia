//! An exact loop rule for pre-tested bounded scans. All locations are SSA
//! operands or displacements. No symbol, image, instruction string or RVA
//! selects this rule. See docs/analysis.md#bounded-scans for the induction and alias model.
use super::*;
#[path = "scan_copying.rs"]
pub(super) mod copying;
#[path = "scan_indexed.rs"]
pub(super) mod indexed;
#[cfg(test)]
#[path = "../../../../tests/unit/ir/cross_call_scan.rs"]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub(super) struct Scan {
    pub header: u32,
    pub test: u32,
    pub latch: u32,
    pub exit: u32,
    pub base: Location,
    pub count_offset: i64,
    pub cursor_offset: i64,
    pub element_bytes: u8,
}

// A proof node denotes the memory version immediately before the last header
// visit. For overlapping data the probe reads M_i, never an immutable M_0.
pub(super) const MEMORY: Value = Value(u32::MAX);

fn def(b: &Block, v: Value) -> Option<&Definition> {
    b.definitions.iter().find(|d| d.value == v)
}
fn literal(b: &Block, v: Value) -> Option<u64> {
    if let Op::Constant { bits } = def(b, v)?.op {
        Some(bits)
    } else {
        None
    }
}
fn displacement(b: &Block, v: Value) -> Option<(Value, i64)> {
    let Op::Binary { kind, lhs, rhs } = def(b, v)?.op else {
        return None;
    };
    match kind {
        Binary::Add => literal(b, rhs)
            .map(|n| (lhs, n as i64))
            .or_else(|| literal(b, lhs).map(|n| (rhs, n as i64))),
        Binary::Sub => Some((lhs, (literal(b, rhs)? as i64).wrapping_neg())),
        _ => None,
    }
}
fn address(b: &Block, v: Value) -> Option<(Location, i64)> {
    let (base, offset) = displacement(b, v).unwrap_or((v, 0));
    let (&loc, _) = b.params.iter().find(|(_, id)| **id == base)?;
    matches!(loc, Location::Rsp | Location::Rbp).then_some((loc, offset))
}

// Candidate generation reads the stores. Acceptance below independently checks
// both branch predicates, every ordered effect and the closed register cycle.
pub(super) fn find(f: &Function) -> Option<Scan> {
    for (&latch, b) in &f.blocks {
        if let Exit::Jump { target } = &b.exit
            && let Some(s) = propose(f, latch, target.rva)
            && s.valid(f)
        {
            return Some(s);
        }
    }
    None
}
fn propose(f: &Function, latch: u32, header: u32) -> Option<Scan> {
    let b = &f.blocks[&latch];
    let Exit::Branch {
        taken, otherwise, ..
    } = &f.blocks.get(&header)?.exit
    else {
        return None;
    };
    let exit = taken.rva;
    let test = otherwise.rva;
    let mut count = None;
    let mut cursor = None;
    for d in &b.definitions {
        if let Op::Store {
            address: at,
            source,
            ..
        } = d.op
        {
            let (loc, offset) = address(b, at)?;
            let (_, step) = displacement(b, source)?;
            match step {
                -1 => count = Some((loc, offset)),
                1 | 2 | 4 | 8 => cursor = Some((offset, step as u8)),
                _ => return None,
            }
        }
    }
    let (base, count_offset) = count?;
    let (cursor_offset, element_bytes) = cursor?;
    Some(Scan {
        header,
        test,
        latch,
        exit,
        base,
        count_offset,
        cursor_offset,
        element_bytes,
    })
}

// Reduce a zero test to its original load, preserving all tested bits.
// In particular, narrowing a larger load is NOT a test of the full word.
pub(super) fn tested(b: &Block, condition: Value, nonzero: bool) -> Option<Value> {
    let c = if nonzero {
        let Op::Not { source } = def(b, condition)?.op else {
            return None;
        };
        source
    } else {
        condition
    };
    let binary_op!(Binary::Eq, lhs, rhs) = def(b, c)?.op else {
        return None;
    };
    let mut v = if literal(b, rhs) == Some(0) {
        lhs
    } else if literal(b, lhs) == Some(0) {
        rhs
    } else {
        return None;
    };
    let width = def(b, v)?.ty.bits();
    for _ in 0..12 {
        let d = def(b, v)?;
        if d.ty.bits() < width {
            return None;
        }
        v = match d.op {
            Op::Load { .. } if d.ty.bits() == width => return Some(v),
            binary_op!(Binary::And, lhs, rhs) if lhs == rhs => lhs,
            binary_op!(Binary::Sub, lhs, rhs) if literal(b, rhs) == Some(0) => lhs,
            Op::Extract { source, offset: 0 } | Op::Extend { source, .. } => source,
            _ => return None,
        };
    }
    None
}

fn effects(b: &Block) -> Option<Vec<&Definition>> {
    if b.definitions.iter().any(|d| {
        matches!(
            d.op,
            Op::Divide { .. } | Op::LFence | Op::FlagPreserve { .. }
        )
    }) {
        return None;
    }
    Some(
        b.definitions
            .iter()
            .filter(|d| d.op.is_memory_effect())
            .collect(),
    )
}
fn read(d: &Definition) -> Option<Value> {
    if let Op::Load {
        address,
        range: RangeTag::ProgramVisible,
        alignment: 1,
        forwarded_from: None,
    } = d.op
    {
        Some(address)
    } else {
        None
    }
}

impl Scan {
    pub fn valid(self, f: &Function) -> bool {
        self.verify(f).is_some()
    }
    fn verify(self, f: &Function) -> Option<()> {
        let Self {
            header,
            test,
            latch,
            exit,
            base,
            count_offset,
            cursor_offset,
            element_bytes,
        } = self;
        if BTreeSet::from([header, test, latch, exit]).len() != 4
            || !matches!(element_bytes, 1 | 2 | 4 | 8)
            || count_offset.wrapping_sub(cursor_offset).unsigned_abs() < 8
            || [test, latch].contains(&f.range.begin_rva)
        {
            return None;
        }
        let (h, t, l) = (
            f.blocks.get(&header)?,
            f.blocks.get(&test)?,
            f.blocks.get(&latch)?,
        );
        let Exit::Branch {
            condition: bound,
            taken: stop,
            otherwise: go,
        } = &h.exit
        else {
            return None;
        };
        let Exit::Branch {
            condition: data,
            taken: advance,
            otherwise: done,
        } = &t.exit
        else {
            return None;
        };
        let Exit::Jump { target: back } = &l.exit else {
            return None;
        };
        if (stop.rva, go.rva, advance.rva, done.rva, back.rva) != (exit, test, latch, exit, header)
        {
            return None;
        }
        for (&at, b) in &f.blocks {
            for edge in b.exit.edges(None) {
                if (edge.rva == test && at != header) || (edge.rva == latch && at != test) {
                    return None;
                }
            }
        }
        // All header parameters must be identical after one successful lap.
        // Reject even a changed flag if it is carried around the loop.
        for (loc, &v) in &h.params {
            if go.arguments.get(loc) != Some(&v)
                || advance.arguments.get(loc) != Some(t.params.get(loc)?)
                || back.arguments.get(loc) != Some(l.params.get(loc)?)
            {
                return None;
            }
        }
        if !matches!(base, Location::Rsp | Location::Rbp) || !h.params.contains_key(&base) {
            return None;
        }
        let reads = effects(h)?;
        let [n] = reads.as_slice() else { return None };
        if n.ty != Type::I64
            || address(h, read(n)?)? != (base, count_offset)
            || tested(h, *bound, false)? != n.value
        {
            return None;
        }
        let reads = effects(t)?;
        let [pointer, probe] = reads.as_slice() else {
            return None;
        };
        let a = read(probe)?;
        if pointer.ty != Type::I64
            || address(t, read(pointer)?)? != (base, cursor_offset)
            || (a != pointer.value && displacement(t, a) != Some((pointer.value, 0)))
            || probe.ty.bits() != element_bytes * 8
            || tested(t, *data, true)? != probe.value
        {
            return None;
        }

        // Two distinct little-endian 64-bit cells. No intervening effects.
        let ops = effects(l)?;
        if ops.len() != 4 {
            return None;
        }
        let mut wanted = BTreeMap::from([
            (count_offset, -1),
            (cursor_offset, i64::from(element_bytes)),
        ]);
        for &[load, store] in ops.as_chunks::<2>().0 {
            let Op::Store {
                address: at,
                source,
                alignment: 1,
                range: RangeTag::ProgramVisible,
            } = store.op
            else {
                return None;
            };
            let (loc, offset) = address(l, at)?;
            if loc != base || load.ty != Type::I64 || store.ty != Type::I64 || read(load)? != at {
                return None;
            }
            let step = wanted.remove(&offset)?;
            let Op::Binary { kind, lhs, rhs } = def(l, source)?.op else {
                return None;
            };
            let correct = match kind {
                Binary::Add => {
                    (lhs == load.value && literal(l, rhs) == Some(step as u64))
                        || (rhs == load.value && literal(l, lhs) == Some(step as u64))
                }
                Binary::Sub => {
                    lhs == load.value && literal(l, rhs) == Some(step.wrapping_neg() as u64)
                }
                _ => false,
            };
            if !correct {
                return None;
            }
        }
        wanted.is_empty().then_some(())
    }
}
