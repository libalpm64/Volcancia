//! Exact bit relations between arithmetic boundaries in one SSA visit.
//! Use a fresh symbolic word for an unexpanded computation. Every use
//! of that particular value sees the same bits, even across slices.
use super::{
    bdd::{Bit, Checked, MAX_WORK, Manager, TRUE},
    word::{Word, arithmetic_bit, operation},
};
use crate::ir::{Binary, Bits, Op, Type, Value};
use std::collections::HashMap;

#[derive(Default)]
pub(in crate::ir) struct BitRelations {
    logic: Manager,
    pub full_negations: bool,
    values: HashMap<Value, Word>,
    seen: HashMap<Word, Value>,
    pub limited: bool,
}

impl BitRelations {
    pub fn new(budget: usize) -> Self {
        let mut this = Self::default();
        this.logic.work = MAX_WORK.saturating_sub(budget);
        this
    }

    fn leaf(&mut self, id: Value, slots: &[(Type, Bits)]) -> Checked<()> {
        if self.values.contains_key(&id) {
            return Ok(());
        }
        let (ty, b) = slots[id.0 as usize];
        let mut bits = Vec::with_capacity(ty.bits() as usize);
        for i in 0..ty.bits() {
            bits.push(if b.known >> i & 1 != 0 {
                (b.value >> i & 1) as Bit
            } else {
                self.logic.input(id.0, i as usize, 0)?
            });
        }
        let word: Word = bits.into();
        self.seen.entry(word.clone()).or_insert(id);
        self.values.insert(id, word);
        Ok(())
    }

    fn derive(
        &mut self,
        id: Value,
        mut op: Op,
        slots: &mut [(Type, Bits)],
    ) -> Checked<Option<Value>> {
        let (ty, prior) = slots[id.0 as usize];
        let mut ok = Ok(());
        op.operands(|v| {
            if ok.is_ok() {
                ok = self.leaf(*v, slots)
            }
        });
        ok?;
        let row = match op {
            // A constant or a broadcast sign bit makes it inexpensive to
            // propagate a carry across a register slice. Stop at the
            // selected width, leaving the rest as independent symbols.
            binary_op!(kind @ (Binary::Add | Binary::Sub | Binary::Mul), lhs, rhs) => {
                let (a, b) = (&self.values[&lhs], &self.values[&rhs]);
                let width = ty.bits() as usize;
                let broadcast = |word: &Word| {
                    width >= 32
                        && word[width / 2] > TRUE
                        && word[width / 2..].iter().all(|&bit| bit == word[width / 2])
                };
                let simple =
                    |word: &Word| word.iter().filter(|&&bit| bit > TRUE).take(2).count() <= 1;
                let mut row = Vec::with_capacity(width);
                let exact = |v: Value| slots[v.0 as usize].1.concrete(ty);
                if kind == Binary::Mul {
                    let scale = exact(lhs)
                        .map(|k| (k, b))
                        .or_else(|| exact(rhs).map(|k| (k, a)));
                    if let Some((k, src)) = scale
                        && k.is_power_of_two()
                    {
                        let n = k.trailing_zeros() as usize;
                        row.resize(n, 0);
                        row.extend_from_slice(&src[..width - n]);
                    } else {
                        row.push(self.logic.and(a[0], b[0])?);
                    }
                } else {
                    let n = if broadcast(a)
                        || broadcast(b)
                        || (kind == Binary::Sub
                            && (exact(rhs) == Some(1)
                                || (self.full_negations
                                    && a.iter()
                                        .zip(b.iter())
                                        .skip_while(|(x, y)| x == y)
                                        .all(|(&x, _)| x == 0)))
                            && self.logic.len() < 10000)
                    {
                        width
                    } else if (simple(a) || simple(b) || width <= 8) && self.logic.len() < 20000 {
                        width.min(16)
                    } else {
                        1
                    };
                    // Identical low bits subtract to zero with no borrow.
                    // The next column starts with the same initial carry.
                    if kind == Binary::Sub {
                        row.resize(
                            a.iter().zip(b.iter()).take_while(|(x, y)| x == y).count(),
                            0,
                        );
                    }
                    let mut carry = 0;
                    for j in row.len()..n {
                        row.push(arithmetic_bit(
                            &mut self.logic,
                            a[j],
                            b[j],
                            &mut carry,
                            kind == Binary::Sub,
                            j + 1 == n,
                        )?);
                    }
                }
                for i in row.len()..width {
                    row.push(if prior.known >> i & 1 == 1 {
                        (prior.value >> i & 1) as Bit
                    } else {
                        self.logic.input(id.0, i, 0)?
                    });
                }
                row
            }
            _ => {
                let Some(row) = operation(&mut self.logic, ty.bits() as usize, op, |v| {
                    &self.values[&v]
                })?
                else {
                    return Ok(None);
                };
                row
            }
        };
        let mut bits = prior;
        // Keep the exact relation when it exists. A fact about the low
        // bit on incoming paths need not be present on the header input.
        // Replacing just one side by a literal would obscure identities.
        for (i, x) in row.iter().enumerate() {
            if *x <= TRUE {
                debug_assert!(prior.known >> i & 1 == 0 || prior.value >> i & 1 == u64::from(*x));
                bits.known |= 1 << i;
                bits.value |= u64::from(*x) << i;
            }
        }
        slots[id.0 as usize].1 = bits;
        let word: Word = row.into();
        if let Some(&same) = self.seen.get(&word) {
            return Ok(Some(same));
        }
        self.values.insert(id, word.clone());
        self.seen.insert(word, id);
        Ok(None)
    }

    pub fn work(&self) -> usize {
        self.logic.work
    }

    // Complemented decision-diagram edges differ exactly in their low bit.
    pub fn inverse(&self, id: Value) -> Option<Value> {
        let row = self.values.get(&id)?;
        let opposite = row.iter().map(|x| x ^ 1).collect::<Vec<_>>();
        self.seen.get(&opposite[..]).copied()
    }

    // A partial write may be invisible to the consuming mask, even when
    // the modified bits are symbolic. Compare the complete result before
    // bypassing the write. Other consumers still see the original value.
    pub fn bypass_insert(&mut self, id: Value, op: Op, ops: &HashMap<Value, Op>) -> Op {
        let binary_op!(kind @ (Binary::And | Binary::Or), lhs, rhs) = op else {
            return op;
        };
        let Some(expected) = self.values.get(&id) else {
            return op;
        };
        for (a, b) in [(lhs, rhs), (rhs, lhs)] {
            let Some(&Op::Insert { base, .. }) = ops.get(&b) else {
                continue;
            };
            if self.limited || !self.values.contains_key(&base) {
                continue;
            }
            let candidate = Op::binary(kind, a, base);
            match operation(&mut self.logic, expected.len(), candidate, |v| {
                &self.values[&v]
            }) {
                Ok(Some(bits)) if bits[..] == expected[..] => return candidate,
                Err(_) => self.limited = true,
                _ => {}
            }
        }
        op
    }

    pub fn apply(&mut self, id: Value, op: Op, slots: &mut [(Type, Bits)]) -> Option<Value> {
        // Multiplication and unrestricted carry chains belong to the
        // arithmetic pass. Do not spend the Boolean budget expanding them.
        if self.limited {
            return None;
        }
        match op {
            Op::Binary {
                kind:
                    Binary::And
                    | Binary::Or
                    | Binary::Xor
                    | Binary::Add
                    | Binary::Sub
                    | Binary::Mul
                    | Binary::Eq,
                ..
            }
            | Op::ByteSwap { .. }
            | Op::Extract { .. }
            | Op::Extend { .. }
            | Op::Insert { .. }
            | Op::Not { .. }
            | Op::Select { .. }
            | Op::FlagPreserve { .. } => {}
            Op::Binary {
                kind: Binary::Shl | Binary::LShr | Binary::AShr,
                rhs,
                ..
            } if slots[id.0 as usize].0.bits() <= 8
                || slots[rhs.0 as usize]
                    .1
                    .concrete(slots[rhs.0 as usize].0)
                    .is_some() => {}
            _ => return None,
        }
        self.derive(id, op, slots).unwrap_or_else(|_| {
            self.limited = true;
            None
        })
    }
}
