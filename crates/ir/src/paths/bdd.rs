//! Reduced ordered binary decision diagrams. A complemented edge flips
//! its low bit. False and true are terminal edges 0 and 1. Within a
//! group, input bits are ordered by significance and then SSA identity
//! to keep operations on multiple words compact.
use serde::Serialize;
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    rc::Rc,
};

pub(super) type Bit = u32;
pub(super) const FALSE: Bit = 0;
pub(super) const TRUE: Bit = 1;
pub(super) type Checked<T> = Result<T, Limit>;

pub(super) const MAX_WORK: usize = 250_000;
const MAX_NODES: usize = 32_768;
const MAX_CACHE: usize = 65_536;
const MAX_DEPTH: usize = 160;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Limit {
    Work,
    Nodes,
    Depth,
    Expressions,
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
struct Node {
    var: u64,
    lo: Bit,
    hi: Bit,
}

#[derive(Default)]
pub(super) struct Manager {
    bit_order_xor: u64,
    nodes: Vec<Node>,
    support: Vec<u128>,
    input_masks: HashMap<u32, u128>,
    intersects: HashMap<(Bit, Bit), bool>,
    unique: HashMap<Node, Bit>,
    cache: HashMap<(Bit, Bit, Bit), Bit>,
    pub work: usize,
}

impl Manager {
    /// For chains of full-width additions, put higher bits first so the
    /// lower carry predicates are shared suffixes across all 64 results.
    /// The choice is fixed before the manager interns any nodes.
    pub fn high_first() -> Self {
        Self {
            bit_order_xor: 63,
            ..Self::default()
        }
    }

    fn index(&self, var: u64) -> u64 {
        ((var >> 32) & 63) ^ self.bit_order_xor
    }

    pub fn charge(&mut self, n: usize) -> Checked<()> {
        if n > MAX_WORK - self.work {
            return Err(Limit::Work);
        }
        self.work += n;
        Ok(())
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    fn make(&mut self, var: u64, lo: Bit, hi: Bit) -> Checked<Bit> {
        if lo == hi {
            return Ok(lo);
        }
        let flip = lo & 1;
        let key = Node {
            var,
            lo: lo ^ flip,
            hi: hi ^ flip,
        };
        if let Some(&edge) = self.unique.get(&key) {
            return Ok(edge ^ flip);
        }
        if self.nodes.len() >= MAX_NODES {
            return Err(Limit::Nodes);
        }
        let id = (self.nodes.len() as u32 + 1) << 1;
        let sources = self.sources(lo) | self.sources(hi) | self.input_masks[&(var as u32)];
        self.support.push(sources);
        self.nodes.push(key);
        self.unique.insert(key, id);
        Ok(id ^ flip)
    }
    pub fn input(&mut self, id: u32, index: usize, group: u32) -> Checked<Bit> {
        // Later independent predicates sort before the existing diagram
        // so the combined guard can reuse its previous suffix unchanged.
        debug_assert!(group < 1 << 24 && index < 64);
        // Give each distinct word a bit until the filter is full. Reuse
        // can only merge components. Diagram variable IDs remain exact.
        let next = self.input_masks.len() % u128::BITS as usize;
        self.input_masks.entry(id).or_insert(1u128 << next);
        let rank = index as u64 ^ self.bit_order_xor;
        let var = (!u64::from(group) << 40) | (rank << 32) | u64::from(id);
        self.make(var, FALSE, TRUE)
    }
    fn node(&self, edge: Bit) -> Node {
        if edge <= TRUE {
            return Node {
                var: u64::MAX,
                lo: edge,
                hi: edge,
            };
        }
        let n = self.nodes[(edge as usize >> 1) - 1];
        Node {
            var: n.var,
            lo: n.lo ^ (edge & 1),
            hi: n.hi ^ (edge & 1),
        }
    }

    // An ordering hint only. A direct input or a bitwise expression
    // generally composes well from high bits down. Arithmetic high bits
    // starting at a lower variable often share an earlier carry chain.
    pub fn aligned(&self, word: &[Bit]) -> bool {
        word.iter().enumerate().all(|(i, &x)| {
            let n = self.node(x);
            (n.lo <= TRUE && n.hi <= TRUE) || self.index(n.var) == i as u64
        })
    }

    pub fn and(&mut self, x: Bit, y: Bit) -> Checked<Bit> {
        self.ite(x, y, FALSE)
    }
    pub fn or(&mut self, x: Bit, y: Bit) -> Checked<Bit> {
        self.ite(x, TRUE, y)
    }
    pub fn xor(&mut self, x: Bit, y: Bit) -> Checked<Bit> {
        self.ite(x, y ^ 1, y)
    }
    pub fn ite(&mut self, c: Bit, a: Bit, b: Bit) -> Checked<Bit> {
        self.split(c, a, b, 0)
    }
    // Complementing the predicate swaps the two arms. Complementing
    // both arms complements the result. Share one cache entry across
    // these equivalent subproblems.
    fn cache_key((mut c, mut a, mut b): (Bit, Bit, Bit)) -> ((Bit, Bit, Bit), Bit) {
        if c & 1 != 0 {
            c ^= 1;
            std::mem::swap(&mut a, &mut b);
        }
        let flip = a & 1;
        ((c, a ^ flip, b ^ flip), flip)
    }

    fn resolved(&self, (c, a, b): (Bit, Bit, Bit)) -> Option<Bit> {
        match (c, a, b) {
            (TRUE, _, _) => Some(a),
            (FALSE, _, _) => Some(b),
            _ if a == b => Some(a),
            (_, TRUE, FALSE) => Some(c),
            (_, FALSE, TRUE) => Some(c ^ 1),
            _ if c == a && c == b ^ 1 => Some(TRUE),
            _ if c == a ^ 1 && c == b => Some(FALSE),
            _ => {
                let (key, flip) = Self::cache_key((c, a, b));
                self.cache.get(&key).map(|edge| edge ^ flip)
            }
        }
    }

    fn children(&self, (c, a, b): (Bit, Bit, Bit)) -> (u64, (Bit, Bit, Bit), (Bit, Bit, Bit)) {
        let [cond, yes, no] = [self.node(c), self.node(a), self.node(b)];
        let top = cond.var.min(yes.var).min(no.var);
        let pair = |n: Node, e| if n.var == top { (n.lo, n.hi) } else { (e, e) };
        let (cl, ch) = pair(cond, c);
        let (al, ah) = pair(yes, a);
        let (bl, bh) = pair(no, b);
        (top, (cl, al, bl), (ch, ah, bh))
    }

    fn remember(&mut self, key: (Bit, Bit, Bit), top: u64, lo: Bit, hi: Bit) -> Checked<Bit> {
        let out = self.make(top, lo, hi)?;
        if self.cache.len() + self.intersects.len() < MAX_CACHE {
            let (key, flip) = Self::cache_key(key);
            self.cache.insert(key, out ^ flip);
        }
        Ok(out)
    }

    fn split(&mut self, c: Bit, a: Bit, b: Bit, depth: usize) -> Checked<Bit> {
        // Zero tests and long guard chains have only one unfinished child
        // per level. Process that spine iteratively, still charging each
        // visit. Only genuine forks need another recursive frame.
        let mut key = (c, a, b);
        let mut spine = Vec::new();
        let mut result = loop {
            self.charge(1)?;
            if let Some(v) = self.resolved(key) {
                break v;
            }
            let (top, low, high) = self.children(key);
            match (self.resolved(low), self.resolved(high)) {
                (Some(lo), Some(hi)) => {
                    self.charge(2)?;
                    break self.remember(key, top, lo, hi)?;
                }
                (Some(fixed), None) => {
                    self.charge(1)?;
                    spine.push((key, top, fixed, false));
                    key = high;
                }
                (None, Some(fixed)) => {
                    self.charge(1)?;
                    spine.push((key, top, fixed, true));
                    key = low;
                }
                (None, None) => {
                    if depth >= MAX_DEPTH {
                        return Err(Limit::Depth);
                    }
                    let lo = self.split(low.0, low.1, low.2, depth + 1)?;
                    let hi = self.split(high.0, high.1, high.2, depth + 1)?;
                    break self.remember(key, top, lo, hi)?;
                }
            }
        };
        for (key, top, fixed, is_high) in spine.into_iter().rev() {
            let (lo, hi) = if is_high {
                (result, fixed)
            } else {
                (fixed, result)
            };
            result = self.remember(key, top, lo, hi)?;
        }
        Ok(result)
    }

    fn sources(&self, edge: Bit) -> u128 {
        if edge <= TRUE {
            0
        } else {
            self.support[(edge as usize >> 1) - 1]
        }
    }

    /// Exact variable support of the reduced diagram. A retained decision
    /// has distinct children, so there is an assignment where flipping that
    /// bit changes the output. The fast word filter can have collisions and
    /// is deliberately not used for this query.
    pub fn input_bits(&mut self, roots: &[Bit]) -> Checked<BTreeMap<u32, u64>> {
        let mut masks = BTreeMap::new();
        let mut seen = HashSet::new();
        let mut pending = roots.to_vec();
        while let Some(edge) = pending.pop() {
            self.charge(1)?;
            if edge <= TRUE || !seen.insert(edge >> 1) {
                continue;
            }
            let n = self.node(edge);
            *masks.entry(n.var as u32).or_default() |= 1u64 << self.index(n.var);
            pending.extend([n.lo, n.hi]);
        }
        Ok(masks)
    }

    /// A single masked equality has exactly one accepting route. Reject
    /// disjunctions, even when one of their routes looks like a mask.
    pub fn masked_equality(&mut self, mut edge: Bit) -> Checked<Option<(u32, u64, u64)>> {
        let mut id = None;
        let (mut mask, mut value) = (0, 0);
        while edge > TRUE {
            self.charge(1)?;
            let n = self.node(edge);
            let word = n.var as u32;
            let bit = 1u64 << self.index(n.var);
            if *id.get_or_insert(word) != word || mask & bit != 0 {
                return Ok(None);
            }
            mask |= bit;
            edge = match (n.lo, n.hi) {
                (FALSE, hi) => {
                    value |= bit;
                    hi
                }
                (lo, FALSE) => lo,
                _ => return Ok(None),
            };
        }
        Ok(id.map(|word| (word, mask, value)))
    }

    fn intersection(&self, x: Bit, y: Bit) -> Option<bool> {
        if x == FALSE || y == FALSE || x == y ^ 1 {
            return Some(false);
        }
        if x == TRUE || y == TRUE || x == y || self.sources(x) & self.sources(y) == 0 {
            return Some(true);
        }
        self.intersects.get(&(x.min(y), x.max(y))).copied()
    }

    // Test intersections without constructing the conjunction. Skip empty
    // sides in a loop, including the case where only one bit can satisfy
    // the preceding guard.
    fn overlap(&mut self, mut x: Bit, mut y: Bit, depth: usize) -> Checked<bool> {
        let key = (x.min(y), x.max(y));
        let answer = loop {
            self.charge(1)?;
            if let Some(v) = self.intersection(x, y) {
                break v;
            }
            let (_, (xl, yl, _), (xh, yh, _)) = self.children((x, y, FALSE));
            match (self.intersection(xl, yl), self.intersection(xh, yh)) {
                (Some(true), _) | (_, Some(true)) => break true,
                (Some(false), _) => {
                    (x, y) = (xh, yh);
                }
                (_, Some(false)) => {
                    (x, y) = (xl, yl);
                }
                (None, None) => {
                    if depth >= MAX_DEPTH {
                        return Err(Limit::Depth);
                    }
                    break self.overlap(xl, yl, depth + 1)? || self.overlap(xh, yh, depth + 1)?;
                }
            }
        };
        if self.cache.len() + self.intersects.len() < MAX_CACHE {
            self.intersects.insert(key, answer);
        }
        Ok(answer)
    }
}

// A conjunction of nonempty components with pairwise disjoint support.
// A guard mentioning two components joins them. Earlier snapshots of the
// component list remain valid for explaining definitions in the prefix.
#[derive(Default, Clone)]
pub(super) struct Context(Rc<[Bit]>);

impl Context {
    fn relevant(&self, m: &mut Manager, bit: Bit) -> Checked<Bit> {
        m.charge(self.0.len())?;
        let mut relevant = TRUE;
        for &prior in self.0.iter() {
            if m.sources(bit) & m.sources(prior) != 0 {
                relevant = m.and(relevant, prior)?;
            }
        }
        Ok(relevant)
    }

    pub fn forced(&self, m: &mut Manager, bit: Bit) -> Checked<Option<bool>> {
        if bit <= TRUE {
            return Ok(Some(bit == TRUE));
        }
        let prior = self.relevant(m, bit)?;
        if !m.overlap(prior, bit, 0)? {
            return Ok(Some(false));
        }
        if !m.overlap(prior, bit ^ 1, 0)? {
            return Ok(Some(true));
        }
        Ok(None)
    }

    /// Only commit a condition when both outcomes were still possible.
    pub fn require(&mut self, m: &mut Manager, bit: Bit, expected: bool) -> Checked<Option<bool>> {
        if let Some(b) = self.forced(m, bit)? {
            return Ok(Some(b));
        }
        let mut parts = Vec::with_capacity(self.0.len() + 1);
        let mut combined = if expected { bit } else { bit ^ 1 };
        for &prior in self.0.iter() {
            if m.sources(prior) & m.sources(bit) == 0 {
                parts.push(prior);
            } else {
                combined = m.and(combined, prior)?;
            }
        }
        debug_assert_ne!(combined, FALSE);
        parts.push(combined);
        self.0 = parts.into();
        Ok(None)
    }
}
