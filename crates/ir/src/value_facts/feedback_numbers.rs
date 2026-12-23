//! Value numbers denote total expressions over immutable entry inputs.
//! An SSA load, an undefined value or a parameter at a cyclic entry is
//! never an independent variable shared between dynamic occurrences.
use super::*;
use crate::ir::flow::iteration::{Expression, Source};
use std::collections::HashMap;

pub(super) struct Numbers {
    // Keys use class IDs in the operands, never raw SSA IDs. Entry
    // parameters are reserved leaves below the first synthetic number.
    nodes: HashMap<(Type, Op), Value>,
    pub(super) expressions: Vec<(Type, Op)>,
    pub(super) representatives: HashMap<Value, Value>,
    pub cuts: usize,
    pub work: usize,
    pub(super) entry: BTreeMap<Value, Type>,
    pub bindings: Vec<Option<Value>>,
    pub exported: BTreeMap<Value, (u32, Value)>,
}

impl Numbers {
    pub fn new(f: &Function, g: &Control) -> Self {
        let mut bindings = vec![None; f.value_count()];
        let mut entry = BTreeMap::new();
        if g.incoming[&g.entry].is_empty() {
            for (&loc, &v) in &f.blocks[&g.entry].params {
                entry.insert(v, loc.ty());
                bindings[v.0 as usize] = Some(v);
            }
        }
        Self {
            expressions: vec![],
            representatives: HashMap::new(),
            cuts: 0,
            work: 0,
            nodes: HashMap::new(),
            entry,
            bindings,
            exported: BTreeMap::new(),
        }
    }

    pub fn get(&self, v: Value) -> Option<Value> {
        self.bindings[v.0 as usize].map(|id| self.canonical(id))
    }

    pub fn canonical(&self, id: Value) -> Value {
        self.representatives.get(&id).copied().unwrap_or(id)
    }

    pub fn constant(&mut self, ty: Type, bits: u64) -> Value {
        self.intern(
            ty,
            Op::Constant {
                bits: bits & ty.mask(),
            },
        )
    }

    fn intern(&mut self, ty: Type, mut op: Op) -> Value {
        op.order_operands();
        let id = *self.nodes.entry((ty, op)).or_insert_with(|| {
            let v = Value((self.bindings.len() + self.expressions.len()) as u32);
            self.expressions.push((ty, op));
            v
        });
        self.canonical(id)
    }

    fn expression(&self, id: Value) -> Option<Op> {
        let offset = (id.0 as usize).checked_sub(self.bindings.len())?;
        self.expressions.get(offset).map(|&(_, op)| op)
    }

    pub(super) fn literal(&self, id: Value) -> Option<u64> {
        match self.expression(id)? {
            Op::Constant { bits } => Some(bits),
            _ => None,
        }
    }

    // Canonicalize short associative chains modulo their own width. Do
    // not expand products, duplicate a large DAG or cross an extension.
    // If the allowance runs out, structural interning remains sound.
    fn normalize(&mut self, ty: Type, op: Op) -> Value {
        use Binary::*;
        let mask = ty.mask();
        let (kind, lhs, rhs) = match op {
            Op::Not { source } => (Xor, source, self.constant(ty, mask)),
            binary_op!(Sub, lhs, rhs) if self.literal(rhs).is_some() => (
                Add,
                lhs,
                self.constant(ty, self.literal(rhs).unwrap().wrapping_neg()),
            ),
            binary_op!(kind @ (Add | Mul | Or | And | Xor), lhs, rhs) => (kind, lhs, rhs),
            _ => return self.intern(ty, op),
        };
        let identity = match kind {
            Mul => 1,
            And => mask,
            _ => 0,
        };
        let mut k = identity;
        let mut todo = vec![lhs, rhs];
        let mut terms = Vec::new();
        let start = self.work;
        while let Some(v) = todo.pop() {
            if self.work - start >= 24 || self.work >= 500_000 {
                self.cuts += 1;
                return self.intern(ty, op);
            }
            self.work += 1;
            match self.expression(v) {
                Some(binary_op!(inner, lhs, rhs)) if inner == kind => todo.extend([lhs, rhs]),
                Some(Op::Constant { bits }) => {
                    k = match kind {
                        Add => k.wrapping_add(bits) & mask,
                        Mul => k.wrapping_mul(bits) & mask,
                        And => k & bits,
                        Or => k | bits,
                        Xor => k ^ bits,
                        _ => unreachable!(),
                    }
                }
                _ => terms.push(v),
            }
        }
        if (k == 0 && matches!(kind, And | Mul)) || (k == mask && kind == Or) {
            return self.constant(ty, k);
        }
        terms.sort_unstable();
        if kind == Xor {
            let mut n = 0;
            for i in 0..terms.len() {
                if n != 0 && terms[n - 1] == terms[i] {
                    n -= 1;
                } else {
                    terms[n] = terms[i];
                    n += 1;
                }
            }
            terms.truncate(n);
        } else if matches!(kind, And | Or) {
            terms.dedup();
        }
        if k != identity || terms.is_empty() {
            terms.push(self.constant(ty, k));
        }
        terms
            .into_iter()
            .reduce(|lhs, rhs| self.intern(ty, Op::Binary { kind, lhs, rhs }))
            .unwrap()
    }

    pub(super) fn pure(op: Op) -> bool {
        matches!(
            op,
            Op::Constant { .. }
                | Op::Binary { .. }
                | Op::Not { .. }
                | Op::ByteSwap { .. }
                | Op::Extract { .. }
                | Op::Extend { .. }
                | Op::Insert { .. }
                | Op::Parity { .. }
                | Op::Count { .. }
                | Op::Select { .. }
        )
    }

    // Import just the root's transitive operands. Equal IDs or printed
    // strings from two different projection tables prove nothing.
    fn import(
        &mut self,
        root: Value,
        expressions: &[Expression],
        inputs: &BTreeMap<Value, (Type, Value)>,
    ) -> Option<Value> {
        let rows = expressions
            .iter()
            .map(|r| (r.ssa, r))
            .collect::<BTreeMap<_, _>>();
        if rows.get(&root)?.ty != Type::I64 {
            return None;
        }
        let mut mapped = BTreeMap::new();
        let mut todo = vec![(root, false)];
        let mut visited = BTreeSet::new();
        while let Some((v, ready)) = todo.pop() {
            if mapped.contains_key(&v) {
                continue;
            }
            let row = rows.get(&v)?;
            let Some(mut op) = row.op else {
                let &(ty, class) = inputs.get(&v)?;
                if row.input.is_none() || ty != row.ty {
                    return None;
                }
                mapped.insert(v, class);
                continue;
            };
            if !Self::pure(op) {
                return None;
            }
            if !ready {
                if !visited.insert(v) {
                    return None;
                }
                todo.push((v, true));
                op.operands(|x| todo.push((*x, false)));
            } else {
                op.operands(|x| *x = mapped[x]);
                mapped.insert(v, self.normalize(row.ty, op));
            }
        }
        mapped.get(&root).copied()
    }

    pub fn import_exits(&mut self, facts: &Facts, report: &mut Report) {
        // Only name whole, independently proved entry values. A partial
        // overwrite, unresolved alias or barrier leaves the load opaque.
        let mut inputs: BTreeMap<_, _> = self.entry.iter().map(|(&v, &ty)| (v, (ty, v))).collect();
        let mut stack = BTreeMap::new();
        for (&v, &(ty, source)) in &facts.iterations.stack.bindings {
            let id = match source {
                Source::Parameter { ssa, .. } if self.entry.get(&ssa) == Some(&ty) => ssa,
                Source::Parameter { .. } => continue,
                Source::Constant { bits } => self.constant(ty, bits),
                Source::EntryStack { offset } => {
                    let id = *stack.entry((offset, ty.bits())).or_insert(v);
                    self.entry.insert(id, ty);
                    id
                }
            };
            self.bindings[v.0 as usize] = Some(id);
            inputs.insert(v, (ty, id));
        }
        let mut first = BTreeMap::new();
        for (header, root, rows, loads) in facts.iterations.exit_equations() {
            if let Some(class) = self.import(root, rows, &inputs) {
                report.entry_formulas += 1;
                let representative = *first.entry(class).or_insert(header);
                if header != representative {
                    report.equal_exit_words.insert(header, representative);
                }
                for load in loads {
                    self.exported.insert(load, (header, class));
                }
            }
        }
    }

    // A concrete result is published separately from its expression.
    // A bit proved only in one block is never broadcast to the class.
    pub fn derive(&mut self, ty: Type, mut op: Op) -> (Option<Value>, Option<u64>) {
        if !Self::pure(op) {
            return (None, None);
        }
        if let Op::Select { yes, no, .. } = op
            && let Some(a) = self.get(yes)
            && self.get(no) == Some(a)
        {
            return (Some(a), None);
        }
        let mut complete = true;
        op.operands(|v| match self.get(*v) {
            Some(id) => *v = id,
            None => complete = false,
        });
        if !complete {
            return (None, None);
        }
        if let Op::Binary { kind, lhs, rhs } = op
            && lhs == rhs
        {
            match kind {
                Binary::Sub | Binary::Xor | Binary::Eq | Binary::Ult => {
                    let n = u64::from(kind == Binary::Eq);
                    return (Some(self.constant(ty, n)), Some(n));
                }
                Binary::And | Binary::Or => return (Some(lhs), None),
                _ => {}
            }
        }
        let value = self.normalize(ty, op);
        (Some(value), self.literal(value))
    }

    pub fn classes(&self) -> usize {
        self.nodes.len() + self.entry.len()
    }
}
