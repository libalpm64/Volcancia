use super::super::bdd::{FALSE, TRUE};
use super::*;

/// IDs here are representatives of the unmodified root SSA. They are
/// meaningful for this visit only. Constants and pure expressions share
/// terms, while each unknown effect keeps its own independent identity.
pub(super) struct Model<'a> {
    pub slots: &'a mut Vec<(Type, Bits)>,
    pub logic: Circuit,
    pub words: BTreeMap<Vec<usize>, Value>,
    pub aliases: HashMap<Value, Value>,
    names: HashMap<Value, String>,
    ops: HashMap<Value, Op>,
    interned: HashMap<(Type, Op), Value>,
}

impl<'a> Model<'a> {
    pub fn new(slots: &'a mut Vec<(Type, Bits)>) -> Self {
        Self {
            slots,
            logic: Circuit::default(),
            words: BTreeMap::new(),
            aliases: HashMap::new(),
            names: HashMap::new(),
            ops: HashMap::new(),
            interned: HashMap::new(),
        }
    }

    // A second slice needs the unreduced definitions. Reducing one slice
    // discards dead operations and may rename IDs used by the other.
    pub fn for_slice<'b>(&self, slots: &'b mut Vec<(Type, Bits)>) -> Model<'b> {
        slots.clone_from(self.slots);
        Model {
            slots,
            logic: Circuit::default(),
            words: self.words.clone(),
            aliases: self.aliases.clone(),
            names: self.names.clone(),
            ops: self.ops.clone(),
            interned: self.interned.clone(),
        }
    }

    pub fn choice(&self, v: Value) -> Option<(Value, Value, Value)> {
        match *self.ops.get(&self.resolve(v))? {
            Op::Select { condition, yes, no } => Some((condition, yes, no)),
            _ => None,
        }
    }

    pub fn input(&mut self, v: Value, ty: Type, name: String) {
        self.slots[v.0 as usize] = (ty, Bits::default());
        self.names.insert(v, name);
    }

    pub fn fresh(&mut self, ty: Type, name: String) -> Value {
        let v = Value(self.slots.len() as u32);
        self.slots.push((ty, Bits::default()));
        self.input(v, ty, name);
        v
    }

    pub fn zero(&mut self, v: Value, ty: Type) {
        self.slots[v.0 as usize] = (
            ty,
            Bits {
                known: ty.mask(),
                value: 0,
            },
        );
        self.ops.insert(v, Op::Constant { bits: 0 });
    }

    pub fn add_inputs(&mut self, lhs: Value, rhs: Value) -> Value {
        self.local(Type::I64, Op::binary(Binary::Add, lhs, rhs))
    }

    // A local proof node never overwrites an original SSA definition.
    pub fn local(&mut self, ty: Type, op: Op) -> Value {
        let v = Value(self.slots.len() as u32);
        self.slots.push((ty, Bits::default()));
        self.ops.insert(v, op);
        v
    }

    pub fn name(&self, v: Value) -> Option<&str> {
        self.names.get(&v).map(String::as_str)
    }

    pub fn leaves(&self, root: Value) -> BTreeSet<Value> {
        let mut seen = BTreeSet::new();
        let mut leaves = BTreeSet::new();
        let mut pending = vec![self.resolve(root)];
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(mut op) = self.ops.get(&id).copied() {
                op.operands(|v| pending.push(*v));
            } else {
                leaves.insert(id);
            }
        }
        leaves
    }

    pub fn resolve(&self, v: Value) -> Value {
        self.aliases.get(&v).copied().unwrap_or(v)
    }

    pub fn alias(&mut self, v: Value, to: Value) {
        let src = self.resolve(to);
        self.slots[v.0 as usize] = self.slots[src.0 as usize];
        self.aliases.insert(v, src);
    }

    fn constant(&self, v: Value) -> Option<u64> {
        let (ty, bits) = self.slots[v.0 as usize];
        bits.concrete(ty)
    }

    fn identity(&self, op: Op, ty: Type) -> Option<Value> {
        use Binary::*;
        match op {
            Op::Select { condition, yes, no } => {
                if yes == no {
                    return Some(yes);
                }
                return self
                    .constant(condition)
                    .map(|b| if b == 0 { no } else { yes });
            }
            Op::Binary { kind, lhs, rhs } => {
                if lhs == rhs && matches!(kind, And | Or) {
                    return Some(lhs);
                }
                if self.constant(rhs) == Some(0) && matches!(kind, Sub | Shl | LShr | AShr) {
                    return Some(lhs);
                }
                for (x, y) in [(lhs, rhs), (rhs, lhs)] {
                    match (kind, self.constant(y)) {
                        (Add | Or | Xor, Some(0)) | (Mul, Some(1)) => return Some(x),
                        (And, Some(v)) if v == ty.mask() => return Some(x),
                        _ => {}
                    }
                    if kind == Xor
                        && let Some(binary_op!(Xor, a, b)) = self.ops.get(&x)
                    {
                        if *a == y {
                            return Some(*b);
                        }
                        if *b == y {
                            return Some(*a);
                        }
                    }
                }
            }
            Op::Extract { source, offset: 0 } => {
                if let Some(Op::Extend {
                    source: original, ..
                }) = self.ops.get(&source)
                    && self.slots[original.0 as usize].0 == ty
                {
                    return Some(*original);
                }
            }
            _ => {}
        }
        None
    }

    pub fn apply(&mut self, d: &Definition, facts: &Facts) {
        self.apply_with(d, facts.get(d.value).1);
    }

    // Closed forms have no original instruction or preexisting global
    // facts. Evaluate and intern them exactly like the consuming code.
    pub fn calc(&mut self, ty: Type, op: Op) -> Value {
        let value = Value(self.slots.len() as u32);
        self.slots.push((ty, Bits::default()));
        self.apply_with(
            &Definition {
                value,
                ty,
                op,
                rva: 0,
            },
            Bits::default(),
        );
        self.resolve(value)
    }

    fn apply_with(&mut self, d: &Definition, all: Bits) {
        let mut op = d.op;
        op.operands(|v| *v = self.resolve(*v));
        if let Some(to) = self.identity(op, d.ty) {
            self.alias(d.value, to);
            return;
        }
        let local = eval::eval(&Definition { op, ..*d }, self.slots);
        debug_assert_eq!((local.value ^ all.value) & local.known & all.known, 0);
        let bits = Bits {
            known: local.known | all.known,
            value: local.value | all.value,
        };
        if let Some(bits) = bits.concrete(d.ty) {
            op = Op::Constant { bits }
        }
        op.order_operands();
        if !op.is_memory_effect()
            && !matches!(
                op,
                Op::Undefined | Op::Divide { .. } | Op::KnownPrefix { .. }
            )
        {
            if let Some(&src) = self.interned.get(&(d.ty, op)) {
                self.alias(d.value, src);
                return;
            }
            self.interned.insert((d.ty, op), d.value);
        }
        self.slots[d.value.0 as usize] = (d.ty, bits);
        self.ops.insert(d.value, op);
    }

    pub fn simplify(
        &mut self,
        roots: &[Value],
        budget: usize,
    ) -> (crate::ir::symbolic::Stats, crate::ir::symbolic::Relations) {
        let proof = crate::ir::symbolic::reduce(
            roots,
            &mut self.ops,
            self.slots,
            &mut self.aliases,
            budget,
        );
        for (&id, &op) in &self.ops {
            self.logic.record(id, Expr::Operation(op));
        }
        proof
    }

    // A conserved sum alone does not establish the particular update.
    // Require both reduced expressions to use the very same two inputs.
    pub fn carry_add(&self, x: Value, y: Value, next: Value, word: Value) -> bool {
        let pair = |id, op| {
            matches!(self.ops.get(&id), Some(&Op::Binary { kind, lhs, rhs })
                if kind == op && ((lhs, rhs) == (x, y) || (lhs, rhs) == (y, x)))
        };
        let Some(&Op::Binary { kind, lhs, rhs }) = self.ops.get(&next) else {
            return false;
        };
        let carry = match kind {
            Binary::Shl if self.constant(rhs) == Some(1) => lhs,
            Binary::Add if lhs == rhs => lhs,
            Binary::Mul if self.constant(rhs) == Some(2) => lhs,
            Binary::Mul if self.constant(lhs) == Some(2) => rhs,
            _ => return false,
        };
        pair(carry, Binary::And) && pair(word, Binary::Xor)
    }

    // Follow the rewritten roots, including shared leaves. Keep the
    // original definition RVA even when its expression is now shorter.
    pub fn expressions(&self, roots: &[Value], ix: &Index<'_>) -> (Vec<Expression>, usize) {
        let mut pending =
            std::collections::VecDeque::from_iter(roots.iter().map(|&v| self.resolve(v)));
        let mut seen = BTreeSet::new();
        let mut rows = Vec::new();
        while let Some(ssa) = pending.pop_front() {
            if !seen.insert(ssa) {
                continue;
            }
            let op = self.ops.get(&ssa).copied();
            if let Some(mut d) = op {
                d.operands(|v| pending.push_back(*v));
            }
            if rows.len() < 512 {
                rows.push(Expression {
                    ssa,
                    rva: ix.defs.definition(ssa).map(|d| d.rva),
                    ty: self.slots[ssa.0 as usize].0,
                    op,
                    input: self.names.get(&ssa).cloned(),
                });
            }
        }
        let omitted = seen.len() - rows.len();
        (rows, omitted)
    }

    pub fn load(&mut self, d: &Definition, bytes: &[ByteDef], mem: &MemorySsa) {
        if let Some(store) = writer(bytes)
            && self.slots[store.0 as usize].0 == d.ty
        {
            self.alias(d.value, store);
            return;
        }
        if let Some((store, offset)) = ByteDef::stored_slice(bytes)
            && self.slots[store.0 as usize].0.bits() >= offset * 8 + d.ty.bits()
        {
            self.slots[d.value.0 as usize] = (d.ty, Bits::default());
            self.ops
                .insert(d.value, Op::extract(self.resolve(store), offset * 8));
            return;
        }
        let versions = bytes
            .iter()
            .map(|v| match *v {
                ByteDef::Phi { version } => Some(version),
                _ => None,
            })
            .collect::<Option<Vec<_>>>();
        if let Some(ids) = versions {
            if let Some(&root) = self.words.get(&ids) {
                self.alias(d.value, root);
            } else {
                let first = &mem.phis[ids[0]];
                self.input(
                    d.value,
                    d.ty,
                    format!("word({},{:+})", ids[0], first.offset),
                );
                self.words.insert(ids, d.value);
            }
        } else {
            self.input(d.value, d.ty, format!("read@{:#x}", d.rva));
        }
    }

    // A narrow read can precede the wider read. Use the full ordered
    // version tuple, never just an address or a shared first byte.
    pub fn link_views(&mut self) {
        for (wide, &base) in &self.words {
            let source = self.resolve(base);
            for n in [1, 2, 4].into_iter().filter(|&n| n < wide.len()) {
                for (offset, part) in wide.windows(n).enumerate() {
                    if let Some(&narrow) = self.words.get(part)
                        && self.slots[narrow.0 as usize].0.bits() == 8 * n as u8
                        && self.slots[source.0 as usize].0.bits() == 8 * wide.len() as u8
                    {
                        self.ops
                            .insert(narrow, Op::extract(source, 8 * offset as u8));
                        self.names.remove(&narrow);
                    }
                }
            }
        }
    }

    // Reports may abbreviate a term to a local SSA ID. Such an abbreviation
    // must never become part of an exported entry-relative expression.
    pub fn full_text(&self, v: Value) -> Option<String> {
        let abbreviated = std::cell::Cell::new(false);
        let text = self.render(self.resolve(v), 6, &abbreviated);
        (!abbreviated.get() && text.len() <= 1024).then_some(text)
    }

    fn render(&self, v: Value, depth: u8, abbreviated: &std::cell::Cell<bool>) -> String {
        if let Some(name) = self.names.get(&v) {
            return name.clone();
        }
        if let Some(k) = self.constant(v) {
            return format!("{k:#x}");
        }
        if depth > 0
            && let Some(&Op::Not { source }) = self.ops.get(&v)
        {
            if let Some(&binary_op!(Binary::Xor, lhs, rhs)) = self.ops.get(&source) {
                for (src, k) in [(lhs, rhs), (rhs, lhs)] {
                    if let Some(n) = self.constant(k) {
                        let mask = self.slots[v.0 as usize].0.mask();
                        return format!(
                            "({} ^ {:#x})",
                            self.render(src, depth - 1, abbreviated),
                            mask ^ n
                        );
                    }
                }
            }
            return format!("~{}", self.render(source, depth - 1, abbreviated));
        }
        if depth > 0
            && let Some(op) = self.ops.get(&v)
        {
            let sub = |id| self.render(id, depth - 1, abbreviated);
            let bits = self.slots[v.0 as usize].0.bits();
            match *op {
                Op::Extract { source, offset } => {
                    return format!("extract({},{offset},{bits})", sub(source));
                }
                Op::Insert { base, part, offset } => {
                    return format!("insert({},{},{offset})", sub(base), sub(part));
                }
                Op::Extend { source, signed } => {
                    return format!(
                        "{}{}({})",
                        if signed { "i" } else { "u" },
                        bits,
                        sub(source)
                    );
                }
                Op::Select { condition, yes, no } => {
                    return format!("select({},{},{})", sub(condition), sub(yes), sub(no));
                }
                _ => {}
            }
        }
        if depth > 0
            && let Some(Op::Binary { kind, lhs, rhs }) = self.ops.get(&v)
        {
            let symbol = match kind {
                Binary::Add => "+",
                Binary::Sub => "-",
                Binary::And => "&",
                Binary::Or => "|",
                Binary::Xor => "^",
                Binary::Mul => "*",
                Binary::Shl => "<<",
                Binary::LShr => ">>",
                Binary::Eq => "==",
                _ => {
                    abbreviated.set(true);
                    return v.to_string();
                }
            };
            return format!(
                "({} {symbol} {})",
                self.render(*lhs, depth - 1, abbreviated),
                self.render(*rhs, depth - 1, abbreviated)
            );
        }
        abbreviated.set(true);
        v.to_string()
    }

    pub fn term(&self, v: Value, ix: &Index<'_>) -> Term {
        let ssa = self.resolve(v);
        Term {
            ssa,
            rva: ix.defs.definition(ssa).map(|d| d.rva),
            known: self.slots[ssa.0 as usize].1,
            expression: self.render(ssa, 6, &std::cell::Cell::new(false)),
        }
    }

    // If the lowest k bits are clear, the next word must have at least
    // k+1 clear low bits. This is an induction over widths, no unrolling.
    pub fn progress(&mut self, parameter: Value, next: Value) -> Checked<u8> {
        let before = self.logic.word(parameter, self.slots)?;
        let after = self.logic.word(next, self.slots)?;
        let mut prefix = TRUE;
        for (i, (&a, &b)) in before.iter().zip(after.iter()).enumerate() {
            if self.logic.mgr.and(prefix, b)? != FALSE {
                return Ok(i as u8);
            }
            prefix = self.logic.mgr.and(prefix, a ^ 1)?;
        }
        Ok(before.len() as u8)
    }

    pub fn sum(&mut self, x: Value, y: Value, a: Value, b: Value) -> Checked<u8> {
        let x = self.logic.word(x, self.slots)?;
        let y = self.logic.word(y, self.slots)?;
        let a = self.logic.word(a, self.slots)?;
        let b = self.logic.word(b, self.slots)?;
        // Compare low bits first. A disagreement can rule out this
        // proof long before building either complete carry chain.
        let (mut left, mut right) = (FALSE, FALSE);
        let m = &mut self.logic.mgr;
        for i in 0..x.len() {
            let last = i + 1 == x.len();
            if word::arithmetic_bit(m, x[i], y[i], &mut left, false, last)?
                != word::arithmetic_bit(m, a[i], b[i], &mut right, false, last)?
            {
                return Ok(i as u8);
            }
        }
        Ok(x.len() as u8)
    }

    /// A failed full-width proof need not discard its small consequences.
    /// Each projection starts with independent symbols. Charge all of them
    /// against one additional bounded allowance.
    pub fn retry_low_bits(
        &mut self,
        parameter: Value,
        next: Value,
        progress: &mut u8,
        words: &mut [Word],
    ) -> usize {
        let mut work = 0;
        for width in [1, 2, 4] {
            if self.ops.len() > MAX_WORK - work {
                break;
            }
            self.logic = Circuit::low_bits(width, &self.ops, self.slots);
            self.logic.mgr.work = work + self.ops.len();
            if let Ok(bits) = self.progress(parameter, next) {
                *progress = (*progress).max(bits);
            }
            for w in words
                .iter_mut()
                .filter(|w| !w.is_mirror && w.sum_low_bits < width as u8)
            {
                match self.sum(parameter, w.load, next, w.next.ssa) {
                    Ok(bits) => w.sum_low_bits = w.sum_low_bits.max(bits),
                    Err(_) => break,
                }
            }
            work = self.logic.mgr.work;
        }
        work
    }
}
