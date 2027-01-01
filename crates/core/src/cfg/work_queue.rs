//! FIFO scheduling for forward analyses. Keep duplicate arrivals for
//! analyses that charge each visit. Coalesce only when a visit reads
//! the latest merged state and the budget counts pending blocks once.
use std::collections::{BTreeMap, BTreeSet, VecDeque, btree_map::Entry};

pub struct WorkQueue<K = u32> {
    queue: VecDeque<K>,
    pending: Option<BTreeSet<K>>,
}

impl<K: Copy + Ord> WorkQueue<K> {
    pub fn fifo() -> Self {
        Self {
            queue: VecDeque::new(),
            pending: None,
        }
    }

    pub fn coalesced() -> Self {
        Self {
            queue: VecDeque::new(),
            pending: Some(BTreeSet::new()),
        }
    }

    pub fn schedule(&mut self, at: K) {
        if self.pending.as_mut().is_none_or(|set| set.insert(at)) {
            self.queue.push_back(at);
        }
    }

    pub fn pop(&mut self) -> Option<K> {
        let at = self.queue.pop_front()?;
        // A back edge can requeue the block during its own transfer.
        if let Some(set) = &mut self.pending {
            set.remove(&at);
        }
        Some(at)
    }

    pub fn is_empty(&self) -> bool {
        self.queue.is_empty()
    }
}

/// A missing key is unreachable, while a reached block can carry
/// unknown facts. The caller decides how to merge and charge work.
pub struct ForwardFlow<T, M, K = u32> {
    incoming: BTreeMap<K, T>,
    queue: WorkQueue<K>,
    merge: M,
}

impl<K: Copy + Ord, T: Clone, M: Fn(&mut T, &T) -> bool> ForwardFlow<T, M, K> {
    pub fn new(root: K, state: T, merge: M) -> Self {
        Self::start(root, state, merge, WorkQueue::fifo())
    }

    pub fn coalesced(root: K, state: T, merge: M) -> Self {
        Self::start(root, state, merge, WorkQueue::coalesced())
    }

    fn start(root: K, state: T, merge: M, mut queue: WorkQueue<K>) -> Self {
        queue.schedule(root);
        Self {
            incoming: BTreeMap::from([(root, state)]),
            queue,
            merge,
        }
    }

    /// Additional independent roots are seeded before propagation starts.
    pub fn seed(&mut self, at: K, state: T) {
        self.incoming.insert(at, state);
        self.queue.schedule(at);
    }

    pub fn pop(&mut self) -> Option<K> {
        self.queue.pop()
    }
    pub fn into_states(self) -> BTreeMap<K, T> {
        self.incoming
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
    pub fn reached_count(&self) -> usize {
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
        self.queue.schedule(at);
    }
}
