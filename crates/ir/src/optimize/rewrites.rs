//! Analysis-only rewrites. Keep every memory effect, including reads used by
//! a conditional move. Values have both a bit vector and a known-bit mask.
use super::*;
use crate::{cfg::Graph, ir::Count};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Rule {
    OrAndSum,
    PopcntSwap,
    ByteSwapPair,
    RotatePair,
    InverseMultiply,
    XorSelf,
    OrSelf,
    AndSelf,
    AddZero,
    MultiplyOne,
    XorZero,
    OrZero,
    AndFull,
    DoubleNot,
    ExclusiveMoves,
}
impl Rule {
    pub const ALL: [Self; 15] = [
        Self::OrAndSum,
        Self::PopcntSwap,
        Self::ByteSwapPair,
        Self::RotatePair,
        Self::InverseMultiply,
        Self::XorSelf,
        Self::OrSelf,
        Self::AndSelf,
        Self::AddZero,
        Self::MultiplyOne,
        Self::XorZero,
        Self::OrZero,
        Self::AndFull,
        Self::DoubleNot,
        Self::ExclusiveMoves,
    ];
}
#[derive(Debug, Default, Serialize)]
pub struct RuleCounts {
    pub fires: usize,
    pub removed: usize,
}
#[derive(Debug, Default, Serialize)]
pub struct RewriteSummary {
    pub rules: BTreeMap<Rule, RuleCounts>,
    pub before: usize,
    pub after: usize,
    pub select_pairs: Vec<[u32; 2]>,
    pub sites: BTreeMap<Rule, Vec<u32>>,
}

type Ops = HashMap<Value, Op>;
fn literal(ops: &Ops, id: Value) -> Option<u64> {
    match ops.get(&id)? {
        Op::Constant { bits } => Some(*bits),
        _ => None,
    }
}
fn product(ops: &Ops, op: Op) -> Option<(Value, u64)> {
    let binary_op!(Binary::Mul, lhs, rhs) = op else {
        return None;
    };
    literal(ops, rhs)
        .map(|k| (lhs, k))
        .or_else(|| literal(ops, lhs).map(|k| (rhs, k)))
}

// Canonicalize both rotation directions as a left count. Require both
// halves to refer to the same value and the two shifts to sum to the width.
fn rotation(ops: &Ops, op: Op, width: u64) -> Option<(Value, u64)> {
    let binary_op!(Binary::Or, lhs, rhs) = op else {
        return None;
    };
    for (a, b) in [(lhs, rhs), (rhs, lhs)] {
        if let Some(&binary_op!(Binary::Shl, x, l)) = ops.get(&a)
            && let Some(&binary_op!(Binary::LShr, y, r)) = ops.get(&b)
            && x == y
            && let (Some(l), Some(r)) = (literal(ops, l), literal(ops, r))
            && l < width
            && r < width
            && l + r == width
        {
            return Some((x, l));
        }
    }
    None
}
fn rule(d: &Definition, ops: &Ops) -> Option<(Rule, Op)> {
    use Binary::*;
    use Rule::*;
    let copy = |source| Op::Extract { source, offset: 0 };
    let bit = |kind, lhs, rhs| Op::Binary { kind, lhs, rhs };
    match d.op {
        Op::Count {
            kind: Count::Ones,
            source,
        } => {
            if let Some(&Op::ByteSwap { source: x }) = ops.get(&source) {
                return Some((
                    PopcntSwap,
                    Op::Count {
                        kind: Count::Ones,
                        source: x,
                    },
                ));
            }
        }
        Op::ByteSwap { source } => {
            if let Some(&Op::ByteSwap { source: x }) = ops.get(&source) {
                return Some((ByteSwapPair, copy(x)));
            }
        }
        Op::Not { source } => {
            if let Some(&Op::Not { source: x }) = ops.get(&source) {
                return Some((DoubleNot, copy(x)));
            }
        }
        Op::Binary { kind, lhs, rhs } => {
            if lhs == rhs {
                match kind {
                    Xor => return Some((XorSelf, Op::Constant { bits: 0 })),
                    Or => return Some((OrSelf, copy(lhs))),
                    And => return Some((AndSelf, copy(lhs))),
                    _ => {}
                }
            }
            if kind == Add {
                for (or, and) in [(lhs, rhs), (rhs, lhs)] {
                    if let Some(&binary_op!(Or, a, b)) = ops.get(&or)
                        && let Some(&binary_op!(And, c, e)) = ops.get(&and)
                        && ((a == c && b == e) || (a == e && b == c))
                    {
                        return Some((OrAndSum, bit(Add, a, b)));
                    }
                }
            }
            if kind == Or {
                let width = u64::from(d.ty.bits());
                if let Some((a, k)) = rotation(ops, d.op, width)
                    && let Some(op) = ops.get(&a)
                    && let Some((x, j)) = rotation(ops, *op, width)
                    && j + k == width
                {
                    return Some((RotatePair, copy(x)));
                }
            }
            if let Some((a, k)) = product(ops, d.op)
                && k != 1
                && k & 1 == 1
                && let Some(op) = ops.get(&a)
                && let Some((source, j)) = product(ops, *op)
                && k.wrapping_mul(j) & d.ty.mask() == 1
            {
                return Some((InverseMultiply, Op::KnownPrefix { source }));
            }
            for (source, c) in [(lhs, rhs), (rhs, lhs)] {
                match (kind, literal(ops, c)) {
                    (Add, Some(0)) => return Some((AddZero, copy(source))),
                    (Mul, Some(1)) => return Some((MultiplyOne, Op::KnownPrefix { source })),
                    (Xor, Some(0)) => return Some((XorZero, copy(source))),
                    (Or, Some(0)) => return Some((OrZero, copy(source))),
                    (And, Some(x)) if x == d.ty.mask() => return Some((AndFull, copy(source))),
                    _ => {}
                }
            }
        }
        _ => {}
    }
    None
}

// A 3-valued proof includes the interpreter's unknown flag state. If one
// predicate is definitely true, the other must be definitely false. Treat
// unrelated comparisons as independent atoms. Bound both depth and fan-in.
fn exclusive(a: Value, b: Value, ops: &Ops) -> bool {
    fn expr(v: Value, ops: &Ops, atoms: &mut Vec<Value>, n: u32, budget: &mut u32) -> Option<u8> {
        *budget = budget.checked_sub(1)?;
        Some(match ops.get(&v) {
            Some(Op::Constant { bits }) => *bits as u8,
            Some(Op::Not { source }) => match expr(*source, ops, atoms, n, budget)? {
                0 => 1,
                1 => 0,
                _ => 2,
            },
            Some(binary_op!(kind @ (Binary::Or | Binary::Xor | Binary::And), lhs, rhs)) => {
                let l = expr(*lhs, ops, atoms, n, budget)?;
                let r = expr(*rhs, ops, atoms, n, budget)?;
                match kind {
                    Binary::Or if l == 1 || r == 1 => 1,
                    Binary::And if l == 0 || r == 0 => 0,
                    Binary::Xor if lhs == rhs => 0,
                    _ if l == 2 || r == 2 => 2,
                    Binary::Xor => l ^ r,
                    _ => l,
                }
            }
            _ => {
                if !atoms.contains(&v) {
                    atoms.push(v);
                }
                let i = atoms.iter().position(|a| *a == v)?;
                if i >= 6 {
                    return None;
                }
                ((n / 3u32.pow(i as u32)) % 3) as u8
            }
        })
    }
    let mut atoms = Vec::new();
    let mut n = 0;
    let mut reachable = [false; 2];
    loop {
        let mut budget = 48;
        let (Some(x), Some(y)) = (
            expr(a, ops, &mut atoms, n, &mut budget),
            expr(b, ops, &mut atoms, n, &mut budget),
        ) else {
            return false;
        };
        if (x == 1 && y != 0) || (y == 1 && x != 0) {
            return false;
        }
        reachable[0] |= x == 1;
        reachable[1] |= y == 1;
        n += 1;
        if n >= 3u32.pow(atoms.len() as u32) {
            return reachable == [true, true];
        }
    }
}

fn recover(f: &mut Function, g: &Graph, stats: &mut RewriteSummary) -> usize {
    let mut pairs = BTreeMap::new();
    for block in &g.blocks {
        for p in block.instructions.windows(2) {
            let (a, b) = (&p[0].instruction, &p[1].instruction);
            if a.mnemonic.starts_with("cmov")
                && b.mnemonic.starts_with("cmov")
                && a.operands.first() == b.operands.first()
            {
                pairs.insert(p[1].rva, p[0].rva);
            }
        }
    }
    let mut next = f.value_count();
    if pairs.is_empty() {
        return next;
    }
    for block in f.blocks.values_mut() {
        let mut ops = Ops::new();
        let mut sites = HashMap::new();
        let mut last = None;
        for mut d in std::mem::take(&mut block.definitions) {
            if let Op::Select {
                condition: b,
                yes: y,
                no: z,
            } = d.op
                && let Some(&rva) = pairs.get(&d.rva)
                && last != Some(rva)
            {
                let inner = match ops.get(&z) {
                    Some(&Op::Extract { source, offset: 0 }) => match ops.get(&source) {
                        Some(&Op::Extend {
                            source,
                            signed: false,
                        }) => source,
                        Some(&Op::Insert {
                            part, offset: 0, ..
                        }) => part,
                        _ => z,
                    },
                    _ => z,
                };
                if sites.get(&inner) == Some(&(rva, d.ty))
                    && let Some(&Op::Select {
                        condition: a,
                        yes: x,
                        no: base,
                    }) = ops.get(&inner)
                    && exclusive(a, b, &ops)
                {
                    let id = Value(next as u32);
                    next += 1;
                    block.definitions.push(Definition {
                        value: id,
                        ty: d.ty,
                        rva: d.rva,
                        op: Op::Select {
                            condition: b,
                            yes: y,
                            no: base,
                        },
                    });
                    d.op = Op::Select {
                        condition: a,
                        yes: x,
                        no: id,
                    };
                    last = Some(d.rva);
                    stats.select_pairs.push([rva, d.rva]);
                }
            }
            ops.insert(d.value, d.op);
            sites.insert(d.value, (d.rva, d.ty));
            block.definitions.push(d);
        }
    }
    next
}

impl Function {
    /// Transform only the selected root. Direct callees retain their separate
    /// SSA namespaces. Report marginal DCE savings in a fixed rule order.
    pub fn optimize_rewrites(&self, graph: &Graph) -> Result<(Self, RewriteSummary)> {
        self.verify()?;
        ensure!(
            self.range.begin_rva == graph.range.begin_rva,
            "wrong source graph"
        );
        let mut f = self.clone();
        let mut stats = RewriteSummary {
            before: self.value_count(),
            ..Default::default()
        };
        for b in f.blocks.values_mut() {
            for d in &mut b.definitions {
                if let Op::Load { forwarded_from, .. } = &mut d.op {
                    *forwarded_from = None;
                }
            }
        }
        let mut base = Optimization::default();
        let mut count = f.value_count();
        f.remove_dead(count, &mut base);
        count = f.value_count();
        let cap = recover(&mut f, graph, &mut stats);
        if cap > count {
            f.remove_dead(cap, &mut base);
            stats.rules.insert(
                Rule::ExclusiveMoves,
                RuleCounts {
                    fires: stats.select_pairs.len(),
                    removed: count.saturating_sub(f.value_count()),
                },
            );
            f.verify()?;
        }
        for round in 0..32 {
            let before = f.value_count();
            let mut active = BTreeSet::new();
            for b in f.blocks.values() {
                let ops = b.definitions.iter().map(|d| (d.value, d.op)).collect();
                for d in &b.definitions {
                    if let Some((k, _)) = rule(d, &ops) {
                        active.insert(k);
                    }
                }
            }
            let mut matched = false;
            for which in active {
                let start = f.value_count();
                let mut hits = Vec::new();
                for b in f.blocks.values_mut() {
                    let mut ops = Ops::new();
                    let mut aliases = HashMap::new();
                    for d in &mut b.definitions {
                        let resolve = |v: Value| aliases.get(&v).copied().unwrap_or(v);
                        let sensitive = matches!(d.op,Op::Binary{kind:Binary::Eq|Binary::Ult|Binary::Sub|Binary::Xor,lhs,rhs}
                            if lhs!=rhs && resolve(lhs)==resolve(rhs));
                        if !sensitive {
                            d.op.operands(|v| *v = resolve(*v));
                        }
                        if let Some((k, op)) = rule(d, &ops)
                            && k == which
                        {
                            hits.push(d.rva);
                            d.op = op;
                            if let Op::Extract { source, .. } = op {
                                aliases.insert(d.value, source);
                            }
                        }
                        ops.insert(d.value, d.op);
                    }
                    let rename = |v: &mut Value| {
                        if let Some(&n) = aliases.get(v) {
                            *v = n;
                        }
                    };
                    b.exit
                        .rewrite(rename, |e| e.arguments.values_mut().for_each(rename));
                }
                if !hits.is_empty() {
                    matched = true;
                    f.remove_dead(start, &mut base);
                    let counters = stats.rules.entry(which).or_default();
                    counters.fires += hits.len();
                    counters.removed += start - f.value_count();
                    stats.sites.entry(which).or_default().extend(hits);
                    f.verify()?;
                }
            }
            let n = f.value_count();
            let changed = f.fold(&mut base, true)?;
            f.remove_dead(n, &mut base);
            f.verify()?;
            if !matched && !changed && before == f.value_count() {
                stats.after = f.value_count();
                return Ok((f, stats));
            }
            ensure!(round < 31, "analysis rewrite convergence limit");
        }
        unreachable!()
    }
}
