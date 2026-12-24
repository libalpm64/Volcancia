//! Bounded, return-only partial evaluation for closed integer procedures.
//! All memory operations must be proven in range even if their result dies.
use super::*;
use crate::expr::{Binary, Expr, Unary};
use anyhow::bail;
use std::collections::HashMap;

type Id = usize;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Xor,
    Or,
    And,
    Shl,
    Shr,
    Eq,
}
use Op::*;

impl Op {
    fn apply(self, x: u64, y: u64) -> u64 {
        match self {
            Add => x.wrapping_add(y),
            Sub => x.wrapping_sub(y),
            Mul => x.wrapping_mul(y),
            And => x & y,
            Or => x | y,
            Xor => x ^ y,
            Shl => x.wrapping_shl(y as u32),
            Shr => x.wrapping_shr(y as u32),
            Eq => u64::from(x == y),
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Input(usize),
    Const(u64),
    Bin(Op, Id, Id),
    // Indices are statically bounded. Tables contain only literal words.
    Table(Id, Vec<u64>),
    Choose(Id, Id, Id),
}

#[derive(Default, Debug, Serialize)]
pub struct Reductions {
    pub specializations: usize,
    pub periodic_sums: usize,
    pub prefix_tables: usize,
    pub packed_counts: usize,
}

#[derive(Default)]
pub struct Plan {
    pub terms: Vec<Term>,
    pub root: Id,
    pub stats: Reductions,
}

#[derive(Default)]
struct Builder {
    terms: Vec<Term>,
    stats: Reductions,
    packed: std::collections::BTreeSet<Id>,
    periodic: std::collections::BTreeSet<Id>,
    prefix: std::collections::BTreeSet<Id>,
    ids: HashMap<Term, Id>,
    max: Vec<u64>,
    work: usize,
}
const WORD: u64 = u32::MAX as u64;
impl Builder {
    fn intern(&mut self, t: Term, max: u64) -> Id {
        if let Some(&id) = self.ids.get(&t) {
            return id;
        }
        let id = self.terms.len();
        self.ids.insert(t.clone(), id);
        self.terms.push(t);
        self.max.push(max);
        id
    }
    fn c(&mut self, x: u64) -> Id {
        self.intern(Term::Const(x), x)
    }
    fn literal(&self, id: Id) -> Option<u64> {
        if let Term::Const(x) = self.terms[id] {
            Some(x)
        } else {
            None
        }
    }
    fn imm(&mut self, op: Op, a: Id, x: u64) -> Id {
        let b = self.c(x);
        self.bin(op, a, b)
    }
    fn narrow(&mut self, id: Id, ty: Type) -> Id {
        if ty.word_bits() == Type::U32 && self.max[id] > WORD {
            self.imm(And, id, WORD)
        } else {
            id
        }
    }
    fn bin(&mut self, op: Op, mut a: Id, mut b: Id) -> Id {
        if let Some(x) = self.literal(a) {
            if let Some(y) = self.literal(b) {
                return self.c(op.apply(x, y));
            }
            if !matches!(op, Sub | Shl | Shr) {
                std::mem::swap(&mut a, &mut b)
            }
        }
        if let Some(k) = self.literal(b) {
            match (op, k) {
                (Add | Sub | Xor | Or | Shl | Shr, 0) | (Mul, 1) => return a,
                (Mul | And, 0) => return b,
                (And, _) if k & k.wrapping_add(1) == 0 && self.max[a] <= k => return a,
                _ => {}
            }
            if let Term::Bin(prev, x, y) = self.terms[a]
                && let Some(j) = self.literal(y)
            {
                if op == prev {
                    if matches!(op, Add | Mul | And | Or | Xor) {
                        return self.imm(op, x, op.apply(j, k));
                    }
                    if matches!(op, Shr | Shl) {
                        return if j + k >= 64 {
                            self.c(0)
                        } else {
                            self.imm(op, x, j + k)
                        };
                    }
                }
                // Distribute literal scaling to collapse affine recurrences.
                if op == Mul && prev == Add {
                    let product = self.imm(Mul, x, k);
                    return self.imm(Add, product, j.wrapping_mul(k));
                }
            }
        }
        let (x, y) = (self.max[a], self.max[b]);
        let max = match op {
            And => x.min(y),
            Eq => 1,
            Add => x.saturating_add(y),
            Mul => x.saturating_mul(y),
            Shr => x >> self.literal(b).unwrap_or(0),
            _ => u64::MAX,
        };
        self.intern(Term::Bin(op, a, b), max)
    }
    fn choose(&mut self, test: Id, a: Id, b: Id) -> Id {
        if a == b {
            return a;
        }
        if let Some(k) = self.literal(test) {
            return if k == 0 { b } else { a };
        }
        self.intern(Term::Choose(test, a, b), self.max[a].max(self.max[b]))
    }
    fn table(&mut self, i: Id, values: Vec<u64>) -> Id {
        let max = *values.iter().max().unwrap();
        self.intern(Term::Table(i, values), max)
    }
    fn lookup(&mut self, i: Id, values: &[Id]) -> Result<Id> {
        self.lookup_at(i, values, 0)
    }
    fn lookup_at(&mut self, i: Id, values: &[Id], depth: usize) -> Result<Id> {
        ensure!(depth < 32, "array expression depth");
        ensure!(self.max[i] < values.len() as u64, "index range not proven");
        if let Some(k) = self.literal(i) {
            return Ok(values[k as usize]);
        }
        let values = &values[..=self.max[i] as usize];
        if values.iter().all(|&v| v == values[0]) {
            return Ok(values[0]);
        }
        if let Some(literals) = values
            .iter()
            .map(|&v| self.literal(v))
            .collect::<Option<Vec<_>>>()
        {
            return Ok(self.table(i, literals));
        }
        ensure!(values.len() <= 16, "too many alternatives");
        // Keep the common literal lanes in a compact table, override only
        // those indices whose value depends on the arguments.
        if let Term::Bin(And, _, mask) = self.terms[values[0]]
            && let Some(left) = values
                .iter()
                .map(|&v| match self.terms[v] {
                    Term::Bin(And, a, b) if b == mask => Some(a),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
        {
            let selected = self.lookup_at(i, &left, depth + 1)?;
            return Ok(self.bin(And, selected, mask));
        }
        if let Term::Bin(op @ (Add | Xor), _, rhs) = self.terms[values[0]]
            && let Some(left) = values
                .iter()
                .map(|&v| match self.terms[v] {
                    Term::Bin(p, a, b) if p == op && b == rhs => Some(a),
                    Term::Bin(p, a, b) if p == op && a == rhs => Some(b),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
        {
            let selected = self.lookup_at(i, &left, depth + 1)?;
            return Ok(self.bin(op, selected, rhs));
        }
        let literals = values
            .iter()
            .filter(|&&v| self.literal(v).is_some())
            .count();
        let table = literals >= 3;
        let mut out = if table {
            self.table(
                i,
                values
                    .iter()
                    .map(|&v| self.literal(v).unwrap_or(0))
                    .collect(),
            )
        } else {
            values[0]
        };
        for (j, &v) in values.iter().enumerate() {
            if (table && self.literal(v).is_some()) || (!table && (j == 0 || v == values[0])) {
                continue;
            }
            let test = self.imm(Eq, i, j as u64);
            out = self.choose(test, v, out);
        }
        Ok(out)
    }
    fn specialize(&mut self, i: Id, values: &[Id]) -> Result<Id> {
        self.stats.specializations += 1;
        // Prove the prefix recurrence by inspecting every attainable length.
        let terms = values
            .windows(2)
            .map(|w| match self.terms[w[1]] {
                Term::Bin(Add, a, b) if a == w[0] => Some(b),
                Term::Bin(Add, a, b) if b == w[0] => Some(a),
                _ if self.literal(w[0]) == Some(0) => Some(w[1]),
                _ => None,
            })
            .collect::<Option<Vec<_>>>();
        if let Some(terms) = terms
            && terms.len() >= 4
        {
            for period in [1usize, 2, 4] {
                if terms.len() >= 2 * period
                    && terms
                        .iter()
                        .enumerate()
                        .all(|(j, &v)| v == terms[j % period])
                {
                    let mut block = self.c(0);
                    let mut tail = vec![];
                    for &v in &terms[..period] {
                        tail.push(block);
                        block = self.bin(Add, block, v)
                    }
                    let count = self.imm(Shr, i, period.trailing_zeros().into());
                    let rem = self.imm(And, i, period as u64 - 1);
                    let rest = self.lookup(rem, &tail)?;
                    let full = self.bin(Mul, count, block);
                    let sum = self.bin(Add, full, rest);
                    self.periodic.insert(sum);
                    return Ok(self.bin(Add, values[0], sum));
                }
            }
            if let Some(sum) = self.xor_prefix(i, &terms) {
                self.prefix.insert(sum);
                return Ok(self.bin(Add, values[0], sum));
            }
        }
        self.lookup(i, values)
    }
    // sum(x ^ k[j]) = n * high(x) + prefix[low(x),n] when all k fit
    // in the low field. Bound both the table footprint and index range.
    fn xor_prefix(&mut self, i: Id, terms: &[Id]) -> Option<Id> {
        let Term::Bin(Xor, x, _) = self.terms[terms[0]] else {
            return None;
        };
        let keys = terms
            .iter()
            .map(|&t| match self.terms[t] {
                Term::Bin(Xor, a, b) if a == x => self.literal(b),
                _ if t == x => Some(0),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let size = keys
            .iter()
            .max()?
            .checked_add(1)?
            .checked_next_power_of_two()?;
        let stride = terms.len() as u64 + 1;
        if size > 2048 / stride {
            return None;
        }
        let mut table = vec![];
        for lo in 0..size {
            let mut total = 0;
            table.push(0);
            for k in &keys {
                total += lo ^ k;
                table.push(total)
            }
        }
        let low = self.imm(And, x, size - 1);
        let base = self.imm(Mul, low, stride);
        let index = self.bin(Add, base, i);
        let partial = self.table(index, table);
        let high = self.imm(And, x, !(size - 1));
        let linear = self.bin(Mul, high, i);
        Some(self.bin(Add, linear, partial))
    }
    // Reduce repeated equality tests on regularly spaced fields to a
    // parallel bit comparison and a carry-free horizontal sum.
    fn packed_count(&mut self, keys: &[Id], needle: Id) -> Option<Id> {
        if keys.len() < 3 {
            return None;
        }
        let mut source = None;
        let mut stride = 0;
        let mut mask = 0;
        let mut rep = 0;
        for (j, &id) in keys.iter().enumerate() {
            let Term::Bin(And, x, k) = self.terms[id] else {
                return None;
            };
            let m = self.literal(k)?;
            if j == 0 {
                if !matches!(m, 1 | 3 | 7 | 15) || self.max[needle] > m {
                    return None;
                }
                source = Some(x);
                mask = m;
            } else {
                let Term::Bin(Shr, a, b) = self.terms[x] else {
                    return None;
                };
                let offset = self.literal(b)? as usize;
                if j == 1 {
                    stride = offset
                }
                if Some(a) != source || mask != m || offset != stride * j {
                    return None;
                }
            }
            rep |= 1u64 << (j * stride);
        }
        let width = mask.count_ones() as usize;
        if width > stride
            || stride * (keys.len() - 1) + width.max(keys.len().ilog2() as usize + 1) > 64
            || keys.len() as u64 >= 1u64 << stride
        {
            return None;
        }
        let pattern = self.imm(Mul, needle, rep);
        let diff = self.bin(Xor, source?, pattern);
        let mut mismatch = diff;
        for j in 1..width {
            let next = self.imm(Shr, diff, j as u64);
            mismatch = self.bin(Or, mismatch, next);
        }
        let set = self.imm(And, mismatch, rep);
        let matches = self.imm(Xor, set, rep);
        let counts = self.imm(Mul, matches, rep);
        let top = self.imm(Shr, counts, ((keys.len() - 1) * stride) as u64);
        let count = self.imm(And, top, (1u64 << stride) - 1);
        self.packed.insert(count);
        Some(count)
    }
    fn read(&mut self, a: &ArrayState, i: Id, ty: Type) -> Result<Id> {
        let mut v = self.lookup(i, &a.initial)?;
        if let Some(count) = self.packed_count(&a.increments, i) {
            v = self.bin(Add, v, count)
        } else {
            for &key in &a.increments {
                let hit = self.bin(Eq, key, i);
                v = self.bin(Add, v, hit)
            }
        }
        Ok(self.narrow(v, ty))
    }
    fn expr(&mut self, f: &Formula, frame: &Frame) -> Result<Id> {
        let mut ids = Vec::new();
        for n in &f.nodes {
            let v = match &n.expr {
                Expr::Symbol(s) => {
                    frame.slots[s.strip_prefix('s').context("slot name")?.parse::<usize>()?]
                }
                Expr::Literal(x) => self.c(x.as_u64().context("word literal")?),
                Expr::Cast(a) => ids[*a],
                Expr::Unary(Unary::Complement, a) => self.imm(Xor, ids[*a], u64::MAX),
                Expr::Unary(Unary::Negate, a) => {
                    let zero = self.c(0);
                    self.bin(Sub, zero, ids[*a])
                }
                Expr::Binary(op, a, b) => {
                    let op = match op {
                        Binary::Add => Add,
                        Binary::Sub => Sub,
                        Binary::Mul => Mul,
                        Binary::BitAnd => And,
                        Binary::BitOr => Or,
                        Binary::BitXor => Xor,
                        Binary::Shl => Shl,
                        Binary::Shr => Shr,
                        _ => bail!("unsupported scalar operation"),
                    };
                    if matches!(op, Shl | Shr) {
                        let bits = if n.ty == Type::U32 { 32 } else { 64 };
                        ensure!(
                            self.literal(ids[*b]).is_some_and(|x| x < bits),
                            "nonconstant shift"
                        );
                    }
                    self.bin(op, ids[*a], ids[*b])
                }
                _ => bail!("unsupported expression"),
            };
            ids.push(self.narrow(v, n.ty))
        }
        Ok(ids[f.columns["value"]])
    }
    fn rhs(
        &mut self,
        p: &Program,
        f: &Procedure,
        state: &Frame,
        r: &Rhs,
        depth: usize,
    ) -> Result<Id> {
        match r {
            Rhs::Expression { formula, .. } => self.expr(formula, state),
            Rhs::Call {
                function,
                arguments,
            } => {
                let mut next = Frame::new(&p.0[*function]);
                for (j, &a) in arguments.iter().enumerate() {
                    next.slots[j] = state.atom(self, a)
                }
                self.trace(p, &p.0[*function], next, 0, depth + 1)
            }
            Rhs::Load { array, index } => {
                let i = state.atom(self, *index);
                self.read(&state.arrays[*array], i, f.arrays[*array].ty)
            }
            Rhs::Select { .. } => bail!("conditional selection retained in checked code"),
        }
    }
    fn trace(
        &mut self,
        p: &Program,
        f: &Procedure,
        mut state: Frame,
        mut ip: usize,
        depth: usize,
    ) -> Result<Id> {
        ensure!(depth <= 8, "specialization depth");
        loop {
            self.work += 1;
            ensure!(
                self.work <= 4096 && self.terms.len() < 4096,
                "specialization budget"
            );
            match &f.statements[ip] {
                Statement::Trap { .. } => bail!("guarded return"),
                Statement::Branch {
                    ty,
                    left,
                    test,
                    right,
                    otherwise,
                } => {
                    let a = state.atom(self, *left);
                    let b = state.atom(self, *right);
                    if let (Some(x), Some(y)) = (self.literal(a), self.literal(b)) {
                        if !test.compare(*ty, x, y) {
                            ip = *otherwise;
                            continue;
                        }
                    } else {
                        let (atom, id) = if self.literal(b).is_none() {
                            (right, b)
                        } else {
                            (left, a)
                        };
                        let Atom::Local(slot) = *atom else {
                            bail!("unknown predicate")
                        };
                        ensure!(self.max[id] <= 31, "unbounded branch domain");
                        let mut cases = vec![];
                        for k in 0..=self.max[id] {
                            let mut next = state.clone();
                            next.slots[slot] = self.c(k);
                            cases.push(self.trace(p, f, next, ip, depth + 1)?);
                        }
                        return self.specialize(id, &cases);
                    }
                }
                Statement::Jump(target) => {
                    ip = *target;
                    continue;
                }
                Statement::Set { slot, value } => {
                    state.slots[*slot] = self.rhs(p, f, &state, value, depth)?
                }
                Statement::Init { array, values } => {
                    let initial = values.iter().map(|&v| state.atom(self, v)).collect();
                    state.arrays[*array] = ArrayState {
                        initial,
                        increments: vec![],
                    };
                }
                Statement::Map {
                    dst,
                    left,
                    right,
                    xor,
                } => {
                    let mut initial = vec![];
                    for j in 0..f.arrays[*dst].length {
                        let index = self.c(j as u64);
                        let ty = f.arrays[*dst].ty;
                        let a = self.read(&state.arrays[*left], index, ty)?;
                        let b = self.read(&state.arrays[*right], index, ty)?;
                        let val = self.bin(if *xor { Xor } else { Add }, a, b);
                        initial.push(self.narrow(val, ty));
                    }
                    state.arrays[*dst] = ArrayState {
                        initial,
                        increments: vec![],
                    };
                }
                Statement::Store {
                    array,
                    index,
                    value,
                } => {
                    let i = state.atom(self, *index);
                    let new = state.atom(self, *value);
                    let a = &mut state.arrays[*array];
                    let ty = f.arrays[*array].ty;
                    let old = self.read(a, i, ty)?;
                    let inc = self.imm(Add, old, 1);
                    ensure!(
                        self.narrow(inc, ty) == new && a.increments.len() < 32,
                        "general array store"
                    );
                    a.increments.push(i);
                }
                Statement::Return(v) => return self.rhs(p, f, &state, v, depth),
            }
            ip += 1;
        }
    }
    // During specialization, array updates can produce intermediate counts
    // that are not part of the final expression. Retain only reachable terms.
    fn finish(mut self, root: Id) -> Plan {
        let mut live = vec![false; self.terms.len()];
        live[root] = true;
        for i in (0..=root).rev() {
            if !live[i] {
                continue;
            }
            match self.terms[i] {
                Term::Bin(_, a, b) => {
                    live[a] = true;
                    live[b] = true
                }
                Term::Table(i, _) => live[i] = true,
                Term::Choose(c, a, b) => {
                    live[c] = true;
                    live[a] = true;
                    live[b] = true
                }
                _ => {}
            }
        }
        let count = |set: &std::collections::BTreeSet<Id>| set.iter().filter(|&&i| live[i]).count();
        self.stats.packed_counts = count(&self.packed);
        self.stats.periodic_sums = count(&self.periodic);
        self.stats.prefix_tables = count(&self.prefix);
        let mut ids = vec![0; live.len()];
        let mut terms = vec![];
        for (i, t) in self.terms.into_iter().enumerate() {
            if !live[i] {
                continue;
            }
            ids[i] = terms.len();
            terms.push(match t {
                Term::Bin(op, a, b) => Term::Bin(op, ids[a], ids[b]),
                Term::Table(i, data) => Term::Table(ids[i], data),
                Term::Choose(c, a, b) => Term::Choose(ids[c], ids[a], ids[b]),
                leaf => leaf,
            })
        }
        Plan {
            root: ids[root],
            terms,
            stats: self.stats,
        }
    }
}
impl Plan {
    pub fn evaluate(&self, inputs: &[u64]) -> Result<u64> {
        let mut v = Vec::new();
        for t in &self.terms {
            let x = match *t {
                Term::Const(k) => k,
                Term::Input(i) => *inputs.get(i).context("missing input")?,
                Term::Bin(op, a, b) => op.apply(v[a], v[b]),
                Term::Choose(c, a, b) => {
                    if v[c] != 0 {
                        v[a]
                    } else {
                        v[b]
                    }
                }
                Term::Table(i, ref items) => {
                    *items.get(v[i] as usize).context("invalid table index")?
                }
            };
            v.push(x)
        }
        Ok(v[self.root])
    }
}

#[derive(Clone, Default)]
struct ArrayState {
    initial: Vec<Id>,
    increments: Vec<Id>,
}
#[derive(Clone)]
struct Frame {
    slots: Vec<Id>,
    arrays: Vec<ArrayState>,
}
impl Frame {
    fn new(f: &Procedure) -> Self {
        Self {
            slots: vec![0; f.slots.len()],
            arrays: vec![ArrayState::default(); f.arrays.len()],
        }
    }
    fn atom(&self, g: &mut Builder, a: Atom) -> Id {
        match a {
            Atom::Local(i) => self.slots[i],
            Atom::Constant(k) => g.c(k),
        }
    }
}

impl Program {
    pub fn return_plan(&self) -> Result<Plan> {
        ensure!(
            self.entry().arrays.iter().all(|a| a.buffer.is_none()),
            "buffer programs require the checked backend"
        );
        let mut plan = Builder::default();
        let f = self.entry();
        let mut state = Frame::new(f);
        for (j, slot) in f.slots.iter().take(f.parameters).enumerate() {
            let arg = plan.intern(Term::Input(j), u64::MAX);
            state.slots[j] = plan.narrow(arg, slot.ty)
        }
        let root = plan.trace(self, f, state, 0, 0)?;
        Ok(plan.finish(root))
    }
}
