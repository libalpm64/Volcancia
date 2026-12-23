//! Compare weighted expressions at the operand width. Every term follows
//! the same incoming edge. Sums and differences can stay invariant while
//! their operands change. Bitwise results and unsigned order need both.
use super::*;
use crate::ir::{Type, symbolic::Form};

#[path = "arithmetic_propagation.rs"]
mod propagation;
pub(super) use propagation::propagate;

type Word = Form<Source>;
const DEPTH: usize = 24;
const WITNESSES: usize = 4;
const ARITHMETIC_WORK: usize = 2_400_000;
// Reserve room for notifications from equality saturation after the
// initial propagation. Both stages still share ARITHMETIC_WORK.
const MAX_ROUNDS: usize = 16;
const MAX_EXPRESSIONS: usize = 128;
// A retry can substitute polynomials on both sides and multiply them
// at a bitwise root. Spend the extra work only on notified readers.
// All rounds and retries still draw from a single function budget.
const RETRY_WORK: usize = QUERY * 4;

// Transient reverse dependencies. A later pass only revisits failed
// queries that read a newly solved word, including a scale or shift count.
#[derive(Default)]
pub(in crate::ir) struct Worklist {
    readers: HashMap<Value, Vec<Value>>,
    ready: BTreeSet<Value>,
    copies: propagation::CopiesGraph,
}

#[derive(Serialize)]
struct Pass {
    round: usize,
    queries: usize,
    proved: usize,
    strengthened: usize,
    expressions: usize,
    work: usize,
}

#[derive(Default, Serialize)]
pub(in crate::ir) struct Scan {
    #[serde(flatten)]
    budget: Budget,
    pub proved: usize,
    pub partial: usize,
    pub strengthened: usize,
    limited_sites: BTreeSet<u32>,
    pub expressions: BTreeMap<Value, Expression>,
    omitted_expressions: usize,
    passes: Vec<Pass>,
    pub propagation: propagation::Report,
}

#[derive(Serialize)]
pub(in crate::ir) struct Expression {
    rva: u32,
    operation: Binary,
    bits: u8,
    form: String,
    #[serde(skip)]
    word: Word,
    arithmetic: Derivation,
    #[serde(flatten)]
    evidence: Evidence,
}

#[derive(PartialEq, Eq)]
enum Outcome {
    Fixed(u64),
    Symbolic(Word),
}

fn fixed(word: &Word, mask: u64) -> Option<u64> {
    word.0
        .keys()
        .all(Vec::is_empty)
        .then(|| word.0.values().next().copied().unwrap_or(0).wrapping_neg() & mask)
}

impl Scan {
    pub fn incomplete(&self) -> bool {
        self.budget.incomplete() || self.propagation.limited
    }
}

#[derive(Default, Serialize)]
pub(super) struct Derivation {
    round: usize,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    substitutions: BTreeSet<Value>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    transfers: BTreeSet<Value>,
    operations: BTreeSet<Value>,
    known_inputs: BTreeMap<Value, u64>,
    witnesses: Vec<Witness>,
    omitted_witnesses: usize,
}

#[derive(Serialize)]
struct Witness {
    block: u32,
    lhs: String,
    rhs: String,
}

struct Trace<'a, 'f> {
    query: Query<'a, 'f>,
    slots: &'a [(Type, Bits)],
    expressions: &'a BTreeMap<Value, Expression>,
    propagation: &'a propagation::Report,
    reads: &'a mut BTreeSet<Value>,
    prefix: Option<u8>,
    copied_prefix: Option<u8>,
    derivation: Derivation,
    // A cached expansion ends at *this block's* parameters and memory
    // versions. Never cache a substitution through one of its predecessors.
    local: HashMap<(Source, bool), Word>,
}

impl Trace<'_, '_> {
    // A split reload or a narrowing write can still support a smaller
    // modular query. Never analyze the upper part as a separate sum.
    fn note_prefix(&mut self, source: &Source) {
        let Source::Slice(v, start) = *source else {
            return;
        };
        let ix = self.query.ix;
        let Some(d) = ix.definition(v) else {
            return;
        };
        let width = self.query.width;
        let bits = match d.op {
            Op::Load { .. } if start % 8 == 0 => {
                let Some(bytes) = ix.memory.loads[&v]
                    .get((start / 8) as usize..((start as usize + width as usize) / 8))
                else {
                    return;
                };
                let Some(n) = (1..width / 8)
                    .rev()
                    .find(|&n| Source::memory(&bytes[..n as usize]).is_some())
                else {
                    return;
                };
                n * 8
            }
            Op::Extend { source, .. } => ix.ty(source).unwrap().bits().saturating_sub(start),
            Op::Insert { offset, part, .. } => {
                if start < offset {
                    offset - start
                } else {
                    (offset + ix.ty(part).unwrap().bits()).saturating_sub(start)
                }
            }
            _ => return,
        };
        if bits >= 8 && bits % 8 == 0 && bits < width {
            self.prefix = Some(self.prefix.unwrap_or(width).min(bits));
        }
    }

    fn constant(&mut self, v: Value) -> Option<u64> {
        let (ty, bits) = self.slots[v.0 as usize];
        let Some(k) = bits.concrete(ty) else {
            self.reads.insert(v);
            return None;
        };
        match self.query.ix.definition(v).map(|d| d.op) {
            Some(Op::Constant { .. }) => {}
            Some(
                Op::Load { .. }
                | Op::Store { .. }
                | Op::Undefined
                | Op::Divide { .. }
                | Op::LFence
                | Op::KnownPrefix { .. },
            ) => return None,
            _ => {
                self.derivation.known_inputs.insert(v, k);
            }
        }
        Some(k)
    }

    // Low-bit truncation commutes with modular arithmetic. Moving a
    // higher slice through a formula additionally needs a carry-free
    // identity at its *original* width, as does expanding under AND.
    fn substitute(&mut self, v: Value, start: u8, gate: bool) -> Option<Word> {
        let expr = self.expressions.get(&v)?;
        let mask = self.query.mask;
        if start.checked_add(self.query.width)? > expr.bits
            || (start != 0 && !expr.word.bitwise(u64::MAX >> (64 - expr.bits)))
            || (gate && !expr.word.bitwise(mask))
        {
            return None;
        }
        let mut word = Word::default();
        for (key, &k) in &expr.word.0 {
            let mut shifted = key.clone();
            for atom in &mut shifted {
                let Source::Slice(_, offset) = atom else {
                    return None;
                };
                *offset = offset.checked_add(start)?;
            }
            word.add(shifted, k, mask)?;
        }
        self.derivation.substitutions.insert(v);
        Some(word)
    }

    fn expand(&mut self, source: Source, gate: bool, depth: usize) -> Option<Word> {
        self.query.charge(1)?;
        if depth == DEPTH {
            return Some(Word::atom(source));
        }
        let key = (source.clone(), gate);
        if let Some(form) = self.local.get(&key) {
            return Some(form.clone());
        }
        // A split reload may have no single store to peel. Record the
        // dependency before peeling, even when the ordinary trace fails.
        if let Source::Slice(v, offset) = source {
            let (ty, bits) = self.slots[v.0 as usize];
            if bits.concrete(ty).is_none() {
                self.reads.insert(v);
            }
            if let Some(form) = self.transferred(v, offset, gate) {
                self.query.charge(form.0.len())?;
                self.local.insert(key, form.clone());
                return Some(form);
            }
        }
        let mut t = Term {
            source,
            ops: Vec::new(),
        };
        let valid = self.query.peel(&mut t, false);
        if valid.is_none() || matches!(t.source, Source::Slice(..)) {
            self.note_prefix(&t.source);
        }
        valid?;
        let mut substitution = None;
        if let Source::Slice(v, start) = t.source {
            if let Some(k) = self.constant(v) {
                t.source = Source::Literal((k >> start) & self.query.mask);
            } else {
                substitution = self.substitute(v, start, gate);
            }
        }
        let form = match substitution {
            Some(word) => word,
            None => self.operation(t.source, gate, depth + 1)?,
        };
        self.query.charge(form.0.len())?;
        self.local.insert(key, form.clone());
        Some(form)
    }

    fn operation(&mut self, atom: Source, gate: bool, depth: usize) -> Option<Word> {
        use Binary::*;
        let mask = self.query.mask;
        let mut out = Word::default();
        // In Form the empty intersection denotes the all-ones word (-1).
        // An arbitrary bit mask inside AND must remain a word of its own.
        if let Source::Literal(k) = atom
            && (!gate || k == 0 || k == mask)
        {
            out.add(vec![], k.wrapping_neg(), mask)?;
            return Some(out);
        }
        let Source::Slice(v, 0) = atom else {
            return Some(Word::atom(atom));
        };
        let ix = self.query.ix;
        let Some(d) = ix.definition(v) else {
            return Some(Word::atom(atom));
        };
        // When an intersection contains a sum, preserve the sum as a
        // single independent word. Arithmetic carries are not bitwise.
        let input = |s: &mut Self, id, bitwise| s.expand(Source::Slice(id, 0), bitwise, depth);
        match d.op {
            Op::Not { source } => {
                out.add(vec![], 1, mask)?;
                out.scaled(&input(self, source, gate)?, mask, mask)?;
            }
            binary_op!(kind @ (Add | Sub), lhs, rhs) if !gate => {
                out = input(self, lhs, false)?;
                out.scaled(
                    &input(self, rhs, false)?,
                    if kind == Add { 1 } else { mask },
                    mask,
                )?;
            }
            binary_op!(kind @ (Mul | Shl), lhs, rhs) if !gate => {
                let (id, k) = if kind == Shl
                    && let Some(count) = self.constant(rhs)
                {
                    (lhs, 1u64.checked_shl(count.min(64) as u32).unwrap_or(0))
                } else if kind == Mul
                    && let Some(k) = self.constant(rhs)
                {
                    (lhs, k)
                } else if kind == Mul
                    && let Some(k) = self.constant(lhs)
                {
                    (rhs, k)
                } else {
                    return Some(Word::atom(atom));
                };
                out.scaled(&input(self, id, false)?, k, mask)?;
            }
            binary_op!(kind @ (And | Or | Xor), lhs, rhs) => {
                let a = input(self, lhs, true)?;
                let b = input(self, rhs, true)?;
                out = self.combine(kind, &a, &b)?;
            }
            _ => return Some(Word::atom(atom)),
        }
        self.derivation.operations.insert(v);
        Some(out)
    }

    fn combine(&mut self, kind: Binary, a: &Word, b: &Word) -> Option<Word> {
        let mask = self.query.mask;
        self.query.charge(a.0.len() * b.0.len())?;
        let mut out = Word::default();
        if kind == Binary::And {
            out.intersection(a, b, 1, mask)?;
        } else {
            out.scaled(a, 1, mask)?;
            out.scaled(b, 1, mask)?;
            out.intersection(a, b, if kind == Binary::Or { mask } else { mask - 1 }, mask)?;
        }
        Some(out)
    }

    // Substitute a predecessor binding into every factor of the word.
    // Only singleton factors may expand to arithmetic expressions.
    fn cross(
        &mut self,
        word: &Word,
        block: u32,
        edge: usize,
        bindings: &mut HashMap<Source, Source>,
    ) -> Option<Word> {
        let mask = self.query.mask;
        let mut out = Word::default();
        for (key, &k) in &word.0 {
            // A substitution can introduce a whole polynomial over
            // immutable entry inputs. Move its terms through unchanged
            // instead of re-expanding them at every predecessor.
            if key.iter().all(|a| self.entry_input(a)) {
                self.query.charge(1)?;
                out.add(key.clone(), k, mask)?;
                continue;
            }
            self.query.charge(1)?;
            let mut fixed = Vec::new();
            let mut product: Option<Word> = None;
            for atom in key {
                if self.entry_input(atom) {
                    fixed.push(atom.clone());
                    continue;
                }
                self.query.charge(1)?;
                let next = if let Some(source) = bindings.get(atom) {
                    source.clone()
                } else {
                    let ix = self.query.ix;
                    if let Source::Bytes(ids) = atom {
                        self.query.charge(ids.len())?;
                    }
                    let Some(next) = atom.cross(ix, block, edge) else {
                        // The partial overwrite can be in a predecessor
                        // rather than the block containing the actual load.
                        if let Source::Bytes(ids) = atom {
                            for n in (1..ids.len()).rev() {
                                self.query.charge(n)?;
                                if Source::Bytes(ids[..n].to_vec())
                                    .cross(ix, block, edge)
                                    .is_some()
                                {
                                    let bits = n as u8 * 8;
                                    self.prefix = Some(self.prefix.unwrap_or(bits).min(bits));
                                    break;
                                }
                            }
                        }
                        return None;
                    };
                    bindings.insert(atom.clone(), next.clone());
                    next
                };
                let gate = key.len() > 1 || matches!(self.query.kind, Binary::And | Binary::Or);
                let factor = self.expand(next, gate, 0)?;
                product = Some(if let Some(prior) = product {
                    self.query.charge(prior.0.len() * factor.0.len())?;
                    let mut both = Word::default();
                    both.intersection(&prior, &factor, 1, mask)?;
                    both
                } else {
                    factor
                });
            }
            let term = product?;
            if fixed.is_empty() {
                out.scaled(&term, k, mask)?;
            } else {
                out.intersection(&term, &Form(BTreeMap::from([(fixed, 1)])), k, mask)?;
            }
        }
        Some(out)
    }

    fn witness(&mut self, block: u32, left: &Word, right: &Word) {
        let atoms = left.0.keys().flatten().collect::<BTreeSet<_>>();
        for atom in right.0.keys().flatten() {
            if let Source::Slice(v, _) = atom
                && atoms.contains(atom)
            {
                self.query.evidence.shared(self.query.ix, *v);
            }
        }
        if self.derivation.witnesses.len() < WITNESSES {
            self.derivation.witnesses.push(Witness {
                block,
                lhs: self.render(left),
                rhs: self.render(right),
            });
        } else {
            self.derivation.omitted_witnesses += 1;
        }
    }

    fn render(&self, word: &Word) -> String {
        let ix = self.query.ix;
        let name = |s: &Source| match s {
            Source::Slice(v, off) => {
                let base = match ix.bindings[v.0 as usize] {
                    Some(Binding::Param(at, loc))
                        if at == ix.control.entry && ix.control.incoming[&at].is_empty() =>
                    {
                        format!("entry.{loc}")
                    }
                    Some(Binding::Param(at, loc)) => format!("block({at:#x}).{loc}"),
                    _ => v.to_string(),
                };
                if *off == 0 && ix.ty(*v).unwrap().bits() == self.query.width {
                    base
                } else {
                    format!("extract({base},{off},{})", self.query.width)
                }
            }
            Source::Bytes(ids) => format!("bytes{ids:?}"),
            Source::Literal(k) => format!("{k:#x}"),
            Source::Entry => unreachable!(),
        };
        if let Some((kind, a, b)) = word.bit_pair(self.query.mask) {
            let op = if kind == Binary::Xor { "^" } else { "|" };
            return format!("u{}({} {op} {})", self.query.width, name(a), name(b));
        }
        let mut result = String::new();
        for (key, &k) in &word.0 {
            let k = if key.is_empty() {
                k.wrapping_neg() & self.query.mask
            } else {
                k
            };
            let negative = k > self.query.mask / 2;
            let magnitude = if negative {
                k.wrapping_neg() & self.query.mask
            } else {
                k
            };
            if result.is_empty() {
                if negative {
                    result.push('-');
                }
            } else {
                result.push_str(if negative { " - " } else { " + " });
            }
            if key.is_empty() {
                result.push_str(&format!("{magnitude:#x}"));
                continue;
            }
            let mut factor = key.iter().map(name).collect::<Vec<_>>().join(" & ");
            if key.len() > 1 {
                factor = format!("({factor})");
            }
            if magnitude != 1 {
                result.push_str(&format!("{magnitude:#x}*"));
            }
            result.push_str(&factor);
        }
        if result.is_empty() {
            return "0".into();
        }
        format!("u{}({result})", self.query.width)
    }

    fn entry_input(&self, source: &Source) -> bool {
        let ix = self.query.ix;
        let entry = ix.control.entry;
        ix.control.incoming[&entry].is_empty()
            && matches!(source,Source::Slice(v,_) if
            matches!(ix.bindings[v.0 as usize],Some(Binding::Param(at,_)) if at==entry))
    }

    fn entry_expression(&self, word: &Word) -> bool {
        let composed = !self.derivation.substitutions.is_empty();
        (self.derivation.operations.len() >= 2 || composed)
            && (word.bit_pair(self.query.mask).is_some()
                || (composed && word.0.len() <= 6)
                || (word.0.len() <= 3 && word.0.keys().all(|k| k.len() <= 1)))
            && word.0.keys().flatten().all(|s| self.entry_input(s))
    }

    fn prove(&mut self, at: u32, lhs: Value, rhs: Value) -> Option<Outcome> {
        // An AND/OR root has no additive comparison to prove. Leave
        // arithmetic below it opaque until a carry-free proof arrives.
        let gate = matches!(self.query.kind, Binary::And | Binary::Or);
        let mut pending = vec![(
            at,
            self.expand(Source::Slice(lhs, 0), gate, 0)?,
            self.expand(Source::Slice(rhs, 0), gate, 0)?,
        )];
        let mut seen = HashMap::new();
        let mut answer = None;
        let ix = self.query.ix;
        let mask = self.query.mask;
        while let Some((block, left, right)) = pending.pop() {
            self.query.charge(1 + left.0.len() + right.0.len())?;
            let mut delta = left.clone();
            delta.scaled(
                &right,
                if self.query.kind == Binary::Add {
                    1
                } else {
                    mask
                },
                mask,
            )?;
            let ordered = self.query.kind == Binary::Ult;
            let logical = gate || self.query.kind == Binary::Xor;
            let result = if logical
                && !self.derivation.substitutions.is_empty()
                && left.bitwise(mask)
                && right.bitwise(mask)
            {
                let result = self.combine(self.query.kind, &left, &right)?;
                if let Some(k) = fixed(&result, mask) {
                    Some(Outcome::Fixed(k))
                } else {
                    self.entry_expression(&result)
                        .then_some(Outcome::Symbolic(result))
                }
            } else if !gate && let Some(k) = fixed(&delta, mask) {
                // A nonzero difference does not determine unsigned order.
                let value = match self.query.kind {
                    Binary::Add | Binary::Sub => k,
                    Binary::Eq => u64::from(k == 0),
                    Binary::Xor | Binary::Ult if k == 0 => 0,
                    _ => return None,
                };
                Some(Outcome::Fixed(value))
            } else if ordered && left.bitwise(mask) && right.bitwise(mask) && delta.bitwise(mask) {
                // For each bit assignment the two operands are 0 or 1.
                // The difference is also 0 or 1, ruling out (0,1) and
                // hence any borrow. An arithmetic difference alone cannot.
                Some(Outcome::Fixed(0))
            } else if matches!(self.query.kind, Binary::Add | Binary::Sub)
                && self.entry_expression(&delta)
            {
                Some(Outcome::Symbolic(delta.clone()))
            } else {
                None
            };
            if let Some(value) = result {
                if answer.as_ref().is_some_and(|prior| prior != &value) {
                    return None;
                }
                self.witness(block, &left, &right);
                answer = Some(value);
                continue;
            }
            let incoming = &ix.control.incoming[&block];
            if block == ix.control.entry || incoming.is_empty() {
                return None;
            }
            // Only a parameter or a memory version can move to an earlier
            // occurrence. A surviving local atom cannot be translated.
            if delta.0.keys().flatten().any(|s| matches!(s,Source::Slice(v,_) if !matches!(ix.bindings[v.0 as usize],Some(Binding::Param(..))))) {
                return None;
            }
            let k = delta.0.remove(&Vec::new()).unwrap_or(0);
            // Order and logical operations need both operands, even if
            // the modular difference is unchanged on the back edge.
            let goal = (k, (ordered || logical).then_some(&left).cloned());
            if let Some(prior) = seen.insert((block, delta), goal.clone()) {
                if goal != prior {
                    return None;
                }
                continue;
            }
            self.query.charge(incoming.len())?;
            for &edge in incoming {
                let from = self.query.track_edge(edge)?;
                let mut bindings = HashMap::new();
                pending.push((
                    from,
                    self.cross(&left, block, edge, &mut bindings)?,
                    self.cross(&right, block, edge, &mut bindings)?,
                ));
            }
        }
        // Plain copies are the responsibility of the original paired trace.
        if self.derivation.operations.is_empty() && self.derivation.substitutions.is_empty() {
            return None;
        }
        answer
    }
}

pub(super) fn analyze(
    ix: &Copies<'_>,
    slots: &[(Type, Bits)],
    report: &mut Report,
    worklist: &mut Worklist,
) {
    let scan = &mut report.arithmetic;
    let budget = &mut scan.budget;
    if budget.limited {
        return;
    }
    let round = scan.passes.len() + 1;
    let mut retry = std::mem::take(&mut worklist.ready);
    if round > 1 {
        worklist.readers.retain(|v, readers| {
            let (ty, bits) = slots[v.0 as usize];
            if scan.expressions.contains_key(v) || bits.concrete(ty).is_some() {
                retry.extend(readers.iter().copied());
                false
            } else {
                true
            }
        });
        if retry.is_empty() {
            return;
        }
    }
    if round > MAX_ROUNDS {
        budget.limited = true;
        return;
    }
    let mut additions = BTreeMap::new();
    let before = (scan.proved, budget.work, scan.strengthened);
    let mut queries = 0;
    'blocks: for (&at, block) in &ix.f.blocks {
        for d in &block.definitions {
            if round > 1 && !retry.contains(&d.value) {
                continue;
            }
            let Op::Binary {
                kind:
                    operation @ (Binary::Add
                    | Binary::Sub
                    | Binary::Xor
                    | Binary::Eq
                    | Binary::Ult
                    | Binary::Or
                    | Binary::And),
                lhs,
                rhs,
            } = d.op
            else {
                continue;
            };
            let width = ix.ty(lhs).unwrap().bits();
            if width < 8
                || lhs == rhs
                || slots[d.value.0 as usize].1.concrete(d.ty).is_some()
                || report
                    .proofs
                    .get(&d.value)
                    .is_some_and(|p| p.result.known == d.ty.mask())
                || scan.expressions.contains_key(&d.value)
                || [lhs, rhs]
                    .into_iter()
                    .any(|v| matches!(ix.definition(v).map(|d| d.op), Some(Op::Constant { .. })))
            {
                continue;
            }
            let limit = if round == 1 { QUERY } else { RETRY_WORK };
            let mut fuel = limit.min(ARITHMETIC_WORK - budget.work);
            if fuel == 0 {
                budget.limited = true;
                break 'blocks;
            }
            queries += 1;
            let mut reads = BTreeSet::new();
            let mut bits = width;
            loop {
                let mut trace = Trace {
                    query: Query {
                        ix,
                        width: bits,
                        mask: u64::MAX >> (64 - bits),
                        kind: operation,
                        fuel,
                        evidence: Evidence::default(),
                    },
                    slots,
                    expressions: &scan.expressions,
                    propagation: &scan.propagation,
                    reads: &mut reads,
                    prefix: None,
                    copied_prefix: None,
                    local: HashMap::new(),
                    derivation: Derivation {
                        round,
                        ..Derivation::default()
                    },
                };
                let value = trace.prove(at, lhs, rhs);
                budget.work += fuel - trace.query.fuel;
                fuel = trace.query.fuel;
                if fuel == 0 {
                    budget.query_limits += 1;
                    scan.limited_sites.insert(d.rva);
                    break;
                }
                if bits == width
                    && let Some(Outcome::Symbolic(word)) = value
                {
                    if report.proofs.contains_key(&d.value) {
                        break;
                    }
                    if scan.expressions.len() + additions.len() < MAX_EXPRESSIONS {
                        additions.insert(
                            d.value,
                            Expression {
                                rva: d.rva,
                                operation,
                                bits,
                                form: trace.render(&word),
                                word,
                                arithmetic: trace.derivation,
                                evidence: trace.query.evidence,
                            },
                        );
                    } else {
                        scan.omitted_expressions += 1;
                    }
                    break;
                }
                if let Some(Outcome::Fixed(value)) = value {
                    let known = d.ty.mask() & trace.query.mask;
                    if let Some(old) = report.proofs.get(&d.value) {
                        let prior = old.result;
                        if known == prior.known
                            || (known & prior.known) != prior.known
                            || (value ^ prior.value) & prior.known != 0
                        {
                            break;
                        }
                        scan.strengthened += 1;
                        if old.arithmetic.is_some() {
                            scan.partial -= 1;
                        } else {
                            scan.proved += 1;
                        }
                    } else {
                        scan.proved += 1;
                    }
                    scan.partial += usize::from(bits < width);
                    report.proofs.insert(
                        d.value,
                        Proof {
                            rva: d.rva,
                            operation,
                            lhs,
                            rhs,
                            operand_bits: width,
                            result: Bits { known, value },
                            evidence: trace.query.evidence,
                            arithmetic: Some(trace.derivation),
                        },
                    );
                    break;
                }
                // A smaller comparison cannot establish a full equality or
                // unsigned ordering. Retry only word-valued operations.
                // The byte graph can prove a run spanning several stores.
                // Try that width before the narrower single-store prefix.
                let Some(prefix) = trace.copied_prefix.or(trace.prefix) else {
                    break;
                };
                if !matches!(operation, Binary::Sub | Binary::Add | Binary::Xor)
                    || (u64::MAX >> (64 - prefix)) & !slots[d.value.0 as usize].1.known == 0
                {
                    break;
                }
                bits = prefix;
            }
            if fuel > 0
                && report
                    .proofs
                    .get(&d.value)
                    .is_none_or(|p| p.result.known != d.ty.mask())
                && !additions.contains_key(&d.value)
            {
                for v in reads {
                    if !scan.expressions.contains_key(&v) {
                        worklist.readers.entry(v).or_default().push(d.value);
                    }
                }
            }
        }
    }
    if queries == 0 {
        return;
    }
    scan.passes.push(Pass {
        round,
        queries,
        proved: scan.proved - before.0,
        strengthened: scan.strengthened - before.2,
        expressions: additions.len(),
        work: budget.work - before.1,
    });
    // A pass can read only earlier passes, independent of block ordering.
    scan.expressions.append(&mut additions);
}
