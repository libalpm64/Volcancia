//! Ordered first-stop recurrence for a forward copy with one or two bounds.
//! Pointer and counter cells are distinct. The data need not be disjoint.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub(in super::super) struct CopyLoop {
    pub header: u32,
    pub second: Option<u32>,
    pub test: u32,
    pub latch: u32,
    pub exit: u32,
    pub base: Location,
    pub count: i64,
    pub limit: Option<i64>,
    pub source: i64,
    pub destination: i64,
    pub element_bytes: u8,
}

fn update(b: &Block, pair: &[&Definition], base: Location, delta: i64) -> Option<i64> {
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
    let (loc, n) = address(b, read(load)?)?;
    (load.ty == Type::I64
        && store.ty == Type::I64
        && loc == base
        && address(b, at)? == (base, n)
        && displacement(b, source)? == (load.value, delta))
        .then_some(n)
}

fn bound(b: &Block, base: Location, slot: i64) -> Option<(u32, u32)> {
    let Exit::Branch {
        condition,
        taken,
        otherwise,
    } = &b.exit
    else {
        return None;
    };
    let ops = effects(b)?;
    let &[n] = ops.as_slice() else {
        return None;
    };
    (n.ty == Type::I64
        && address(b, read(n)?)? == (base, slot)
        && tested(b, *condition, false)? == n.value)
        .then_some((taken.rva, otherwise.rva))
}

fn indirect(b: &Block, v: Value, pointer: Value) -> bool {
    v == pointer || displacement(b, v) == Some((pointer, 0))
}

fn low_copy(b: &Block, mut v: Value, src: &Definition) -> bool {
    for _ in 0..8 {
        if v == src.value {
            return true;
        }
        let Some(d) = def(b, v) else {
            return false;
        };
        if d.ty.bits() < src.ty.bits() {
            return false;
        }
        match d.op {
            Op::Extend { source, .. } | Op::Extract { source, offset: 0 } => v = source,
            _ => return false,
        }
    }
    false
}

pub(in super::super) fn find(f: &Function) -> Option<CopyLoop> {
    f.blocks.keys().find_map(|&at| derive(f, at))
}
impl CopyLoop {
    pub fn valid(self, f: &Function) -> bool {
        derive(f, self.latch) == Some(self)
    }
    // The copy summary carries memory, never the scratch registers.
    pub fn permits(self, loc: Location, f: &Function) -> bool {
        let mut prev = self.latch;
        for at in [
            Some(self.header),
            self.second,
            Some(self.test),
            Some(self.latch),
        ]
        .into_iter()
        .flatten()
        {
            let b = &f.blocks[&prev];
            if !b.params.get(&loc).is_some_and(|v| {
                b.exit
                    .edges(None)
                    .any(|e| e.rva == at && e.arguments.get(&loc) == Some(v))
            }) {
                return false;
            }
            prev = at;
        }
        true
    }
}
fn derive(f: &Function, latch: u32) -> Option<CopyLoop> {
    let b = f.blocks.get(&latch)?;
    let Exit::Jump { target } = &b.exit else {
        return None;
    };
    let header = target.rva;
    let ops = effects(b)?;
    if !matches!(ops.len(), 8 | 10) {
        return None;
    }
    let (base, _) = address(b, read(ops[0])?)?;
    let width = ops[4].ty;
    let element_bytes = width.bits() / 8;
    if !matches!(width, Type::I8 | Type::I16 | Type::I32 | Type::I64) {
        return None;
    }
    // Read both old pointers, updating each cell immediately. The data
    // load is from the OLD source pointer but sees BOTH pointer writes.
    let source = update(b, &ops[..2], base, element_bytes.into())?;
    let destination = update(b, &ops[2..4], base, element_bytes.into())?;
    let Op::Store {
        address: to,
        source: data,
        alignment: 1,
        range: RangeTag::ProgramVisible,
    } = ops[5].op
    else {
        return None;
    };
    if ops[5].ty != width
        || !indirect(b, read(ops[4])?, ops[0].value)
        || !indirect(b, to, ops[2].value)
        || !low_copy(b, data, ops[4])
    {
        return None;
    }
    let count = update(b, &ops[6..8], base, -1)?;
    let (exit, mut test) = bound(f.blocks.get(&header)?, base, count)?;
    let mut limit = None;
    let mut second = None;
    if ops.len() == 10 {
        let n = update(b, &ops[8..], base, -1)?;
        let (stop, next) = bound(f.blocks.get(&test)?, base, n)?;
        if stop != exit {
            return None;
        }
        limit = Some(n);
        second = Some(test);
        test = next;
    }
    let mut slots = BTreeSet::new();
    for off in [Some(source), Some(destination), Some(count), limit]
        .into_iter()
        .flatten()
    {
        for i in 0..8 {
            if !slots.insert(off.wrapping_add(i)) {
                return None;
            }
        }
    }
    let t = f.blocks.get(&test)?;
    let Exit::Branch {
        condition,
        taken,
        otherwise,
    } = &t.exit
    else {
        return None;
    };
    let probe = effects(t)?;
    let &[p, x] = probe.as_slice() else {
        return None;
    };
    if p.ty != Type::I64
        || address(t, read(p)?)? != (base, source)
        || x.ty != width
        || !indirect(t, read(x)?, p.value)
        || tested(t, *condition, true)? != x.value
        || taken.rva != latch
        || otherwise.rva != exit
    {
        return None;
    }
    let mut chain = vec![header];
    chain.extend(second);
    chain.extend([test, latch, exit]);
    if chain.iter().collect::<BTreeSet<_>>().len() != chain.len() {
        return None;
    }
    for pair in chain[..chain.len() - 1].windows(2) {
        if pair[1] == f.range.begin_rva
            || f.blocks
                .iter()
                .any(|(&at, b)| at != pair[0] && b.exit.edges(None).any(|e| e.rva == pair[1]))
        {
            return None;
        }
    }
    let rule = CopyLoop {
        header,
        second,
        test,
        latch,
        exit,
        base,
        count,
        limit,
        source,
        destination,
        element_bytes,
    };
    rule.permits(base, f).then_some(rule)
}
