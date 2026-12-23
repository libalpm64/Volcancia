//! Forward frame proofs. A missing key is unreachable, while a reached
//! block may carry an unknown state. The caller defines the join and budget.
use std::collections::{BTreeMap, BTreeSet, VecDeque, btree_map::Entry};

pub(super) struct Worklist<T, M, K = u32> {
    incoming: BTreeMap<K, T>,
    queue: VecDeque<K>,
    pending: Option<BTreeSet<K>>,
    merge: M,
}

impl<K: Copy + Ord, T: Clone, M: Fn(&mut T, &T) -> bool> Worklist<T, M, K> {
    pub fn new(root: K, state: T, merge: M) -> Self {
        Self {
            incoming: BTreeMap::from([(root, state)]),
            queue: VecDeque::from([root]),
            pending: None,
            merge,
        }
    }

    /// Budgeted analyses charge for evaluating a state. Merge all pending
    /// arrivals before charging that state, including changes at loop headers.
    pub fn coalesced(mut self) -> Self {
        self.pending = Some(self.queue.iter().copied().collect());
        self
    }
    fn schedule(&mut self, at: K) {
        if self.pending.as_mut().is_none_or(|set| set.insert(at)) {
            self.queue.push_back(at);
        }
    }

    /// Additional independent roots are seeded before propagation starts.
    pub fn seed(&mut self, at: K, state: T) {
        self.incoming.insert(at, state);
        self.schedule(at);
    }

    pub fn pop(&mut self) -> Option<K> {
        let key = self.queue.pop_front()?;
        if let Some(set) = &mut self.pending {
            set.remove(&key);
        }
        Some(key)
    }
    pub fn state(&self, at: K) -> T {
        self.incoming[&at].clone()
    }
    pub fn get(&self, at: K) -> &T {
        &self.incoming[&at]
    }
    pub fn reached(&self, at: K) -> bool {
        self.incoming.contains_key(&at)
    }
    pub fn len(&self) -> usize {
        self.incoming.len()
    }

    /// Schedule the first visit and every strict change. The merge must
    /// return true precisely when it changed the stored facts.
    pub fn send(&mut self, at: K, state: &T) {
        match self.incoming.entry(at) {
            Entry::Vacant(slot) => {
                slot.insert(state.clone());
            }
            Entry::Occupied(mut slot) => {
                if !(self.merge)(slot.get_mut(), state) {
                    return;
                }
            }
        }
        self.schedule(at);
    }
}

pub(super) fn intersect<T: Copy + Eq + std::ops::BitAndAssign>(old: &mut T, new: &T) -> bool {
    let before = *old;
    *old &= *new;
    *old != before
}

#[cfg(test)]
include!("../../../../tests/unit/codegen/framed_dataflow.rs");
