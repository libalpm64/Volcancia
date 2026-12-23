//! Shared kernels for finite dataflow problems. Clients own edge policy,
//! budgets and evidence. Traversal order is observable on bounded proofs.
use super::Bits;
use std::collections::{BTreeSet, VecDeque};

/// A block may be scheduled again while its transfer is running. Coalesce
/// pending evaluations only when the transfer reads the latest input state.
#[derive(Default)]
pub(super) struct Worklist<K = u32> {
    queue: VecDeque<K>,
    pending: BTreeSet<K>,
}

impl<K: Copy + Ord> Worklist<K> {
    pub fn schedule(&mut self, at: K) {
        if self.pending.insert(at) {
            self.queue.push_back(at);
        }
    }
    pub fn pop(&mut self) -> Option<K> {
        let at = self.queue.pop_front()?;
        self.pending.remove(&at);
        Some(at)
    }
    pub fn is_empty(&self) -> bool {
        self.queue.is_empty()
    }
}

/// Propagate deltas in seed order until no join changes. Never coalesce
/// competing arrivals. An unseeded cycle has no fact, even after convergence.
pub(super) fn propagate<'a, K: Copy + 'a, T: Copy>(
    mut queue: VecDeque<(K, T)>,
    mut join: impl FnMut(K, T) -> Option<T>,
    readers: impl Fn(K) -> &'a [K],
) {
    while let Some((key, input)) = queue.pop_front() {
        if let Some(delta) = join(key, input) {
            queue.extend(readers(key).iter().map(|&to| (to, delta)));
        }
    }
}

/// Backward or forward dependency closure. A failed visitor cannot return a
/// partial set as proof. Edges are expanded in reverse insertion order.
pub(super) fn closure<K: Copy + Ord>(
    mut stack: Vec<K>,
    mut visit: impl FnMut(K, &mut Vec<K>) -> Option<()>,
) -> Option<BTreeSet<K>> {
    let mut seen = BTreeSet::new();
    while let Some(k) = stack.pop() {
        if seen.insert(k) {
            visit(k, &mut stack)?;
        }
    }
    Some(seen)
}

/// Known bits and identity are independent. Losing the source at a join
/// does not discard the bits on which every predecessor agrees.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Provenance<T> {
    pub bits: Bits,
    pub source: Option<T>,
}
impl<T> Default for Provenance<T> {
    fn default() -> Self {
        Self {
            bits: Bits::default(),
            source: None,
        }
    }
}
impl<T: PartialEq> Provenance<T> {
    pub fn merge(self, other: Self) -> Self {
        Self {
            bits: self.bits.merge(other.bits),
            source: self.source.filter(|v| Some(v) == other.source.as_ref()),
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/ir/dataflow.rs"]
mod tests;
