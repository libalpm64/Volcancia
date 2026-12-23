//! A count has at most 65 possible outputs. Keep a separate known-bit
//! mask for each case as it flows through the DAG. Never correlate
//! independent counts or multiply the number of cases at a join.
use super::*;

struct Table {
    count: Value,
    rows: Vec<Bits>,
}

pub(super) struct Cases {
    tables: HashMap<Value, Table>,
    pub remaining: usize,
}

impl Cases {
    pub fn new(remaining: usize) -> Self {
        Self {
            tables: HashMap::new(),
            remaining,
        }
    }

    fn table(&mut self, v: Value, mut op: Op, slots: &[(Type, Bits)]) -> Option<Table> {
        let ty = slots[v.0 as usize].0;
        if let Op::Count { kind, source } = op {
            let (from, bits) = slots[source.0 as usize];
            let (lo, hi) = if kind == crate::ir::Count::Ones {
                (
                    bits.value.count_ones(),
                    (bits.value | (!bits.known & from.mask())).count_ones(),
                )
            } else {
                (0, u32::from(from.bits()))
            };
            self.remaining = self.remaining.checked_sub((hi - lo + 1) as usize)?;
            let rows = (lo..=hi)
                .map(|k| Bits {
                    value: k as u64,
                    known: ty.mask(),
                })
                .collect();
            return Some(Table { count: v, rows });
        }
        let mut inputs = Vec::new();
        op.operands(|id| {
            let arg = *id;
            *id = Value(inputs.len() as u32);
            inputs.push(arg);
        });
        let origin = inputs.iter().find_map(|id| self.tables.get(id))?;
        let count = origin.count;
        let size = origin.rows.len();
        self.remaining = self.remaining.checked_sub(size)?;
        let mut args = inputs
            .iter()
            .map(|id| slots[id.0 as usize])
            .collect::<Vec<_>>();
        let mut rows = Vec::with_capacity(size);
        let def = Definition {
            ty,
            value: v,
            rva: 0,
            op,
        };
        for n in 0..size {
            for (i, id) in inputs.iter().enumerate() {
                if let Some(table) = self.tables.get(id)
                    && table.count == count
                {
                    args[i].1 = table.rows[n];
                }
            }
            rows.push(eval::eval(&def, &args));
        }
        Some(Table { count, rows })
    }

    // A masked self-shift can correlate the data and the next shift count.
    // Split at most six low bits, leaving every higher bit independent.
    fn self_shift(
        &mut self,
        v: Value,
        op: Op,
        slots: &[(Type, Bits)],
        ops: &HashMap<Value, Op>,
    ) -> Option<Table> {
        let binary_op!(Binary::Shl, lhs, rhs) = op else {
            return None;
        };
        let &binary_op!(Binary::And, a, b) = ops.get(&rhs)? else {
            return None;
        };
        let known = |id: Value| {
            let (ty, bits) = slots[id.0 as usize];
            bits.concrete(ty)
        };
        let (mask, source) = if let Some(n) = known(a) {
            (n, b)
        } else {
            (known(b)?, a)
        };
        if !(1..=63).contains(&mask) {
            return None;
        }
        let low = |mut x: Value| {
            for _ in 0..4 {
                if slots[x.0 as usize].0.mask() < mask {
                    return None;
                }
                match ops.get(&x) {
                    Some(Op::Extract { source, offset: 0 } | Op::Extend { source, .. }) => {
                        x = *source
                    }
                    _ => return Some(x),
                }
            }
            None
        };
        if low(lhs)? != low(source)? {
            return None;
        }
        let (ty, prior) = slots[lhs.0 as usize];
        let low_mask = ty.mask().min(63);
        self.remaining = self.remaining.checked_sub(low_mask as usize + 1)?;
        let rows = (0..=low_mask)
            .filter(|n| (n ^ prior.value) & prior.known & low_mask == 0)
            .map(|n| {
                let shift = n & mask;
                Bits {
                    value: ((prior.value | n) << shift) & ty.mask(),
                    known: (((prior.known | low_mask) << shift) | !(u64::MAX << shift)) & ty.mask(),
                }
            })
            .collect();
        Some(Table { count: v, rows })
    }

    pub fn apply(
        &mut self,
        v: Value,
        op: Op,
        slots: &mut [(Type, Bits)],
        ops: &HashMap<Value, Op>,
    ) -> bool {
        let (ty, prior) = slots[v.0 as usize];
        if self.remaining == 0 || prior.concrete(ty).is_some() {
            return false;
        }
        let Some(mut table) = self
            .self_shift(v, op, slots, ops)
            .or_else(|| self.table(v, op, slots))
        else {
            return false;
        };
        // Some enumerated cases can be unreachable. Only add global
        // facts which agree with the bits known in a particular row.
        for b in &mut table.rows {
            if (prior.value ^ b.value) & prior.known & b.known == 0 {
                b.known |= prior.known;
                b.value |= prior.value;
            }
        }
        let common = table.rows.iter().copied().reduce(Bits::merge).unwrap();
        let changed = common.known & !prior.known != 0;
        debug_assert_eq!((prior.value ^ common.value) & prior.known & common.known, 0);
        slots[v.0 as usize].1 = Bits {
            known: prior.known | common.known,
            value: prior.value | common.value,
        };
        if table.rows.iter().any(|x| *x != common) {
            self.tables.insert(v, table);
        }
        changed
    }
}
