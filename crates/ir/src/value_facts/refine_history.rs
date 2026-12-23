//! Attribute completed loop exits to individual surviving returns and stops.
//! A raw visit may have different predecessors at different counts, so use
//! the projected pairs until after the backward walk.
use super::{BTreeMap, NestedExits, Terminal, ranges};

#[derive(Clone, Copy)]
pub(super) struct ExitEvent {
    pub header: u32,
    pub trips: u8,
    pub parent_trip: Option<u8>,
}

#[derive(Default)]
pub(super) struct Nested(BTreeMap<u32, BTreeMap<u8, u128>>);

impl Nested {
    pub fn record(&mut self, exit: ExitEvent) {
        if let Some(parent) = exit.parent_trip {
            *self
                .0
                .entry(exit.header)
                .or_default()
                .entry(parent)
                .or_default() |= 1u128 << exit.trips;
        }
    }

    pub fn finish(self) -> NestedExits {
        self.0
            .into_iter()
            .map(|(h, rows)| {
                (
                    h,
                    rows.into_iter()
                        .map(|(n, mask)| (n, ranges(mask)))
                        .collect(),
                )
            })
            .collect()
    }
}

#[derive(Default)]
pub(super) struct History {
    incoming: Vec<Vec<(usize, Option<ExitEvent>)>>,
    edges: usize,
}

impl History {
    pub fn node(&mut self) -> usize {
        let id = self.incoming.len();
        self.incoming.push(Vec::new());
        id
    }

    pub fn edge(&mut self, from: usize, to: usize, exit: Option<ExitEvent>) {
        self.incoming[to].push((from, exit));
        self.edges += 1;
    }

    // Reserve for all terminals together. A budget cutoff must not leave
    // a partial range looking like an exhaustive set of possible counts.
    pub fn reserve(&self, terminals: usize, work: &mut usize) -> bool {
        let cost = (self.incoming.len() + self.edges).saturating_mul(terminals);
        if cost > super::WORK - *work {
            return false;
        }
        *work += cost;
        true
    }

    pub fn trace(&self, mut pending: Vec<usize>, terminal: &mut Terminal) {
        let mut seen = vec![false; self.incoming.len()];
        let mut all = BTreeMap::<u32, u128>::new();
        let mut nested = Nested::default();
        while let Some(to) = pending.pop() {
            if std::mem::replace(&mut seen[to], true) {
                continue;
            }
            for &(from, event) in &self.incoming[to] {
                if let Some(exit) = event {
                    *all.entry(exit.header).or_default() |= 1u128 << exit.trips;
                    nested.record(exit);
                }
                pending.push(from);
            }
        }
        terminal.exit_counts = all.into_iter().map(|(h, mask)| (h, ranges(mask))).collect();
        terminal.nested_exits = nested.finish();
    }
}
