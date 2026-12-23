//! Shared transition rules for the forward explorer and the completed
//! graph projection. A bit at n permits an exit after n completed trips.
use super::{BTreeMap, Checked, Control, CounterInputs, ExitEvent, TripRule, ranges};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Shape {
    pub entry: usize,
    pub exit: usize,
    back: usize,
    parent: Option<u32>,
}

pub(super) fn shapes(graph: &Control) -> BTreeMap<u32, Shape> {
    graph
        .loops
        .iter()
        .filter_map(|region| {
            let h = region.header?;
            let ([entry], [exit], [back]) = (
                region.incoming.as_slice(),
                region.exits.as_slice(),
                region.back_edges.as_slice(),
            ) else {
                return None;
            };
            if h == graph.entry
                || graph.edges[*entry].to != h
                || graph.edges[*back].to != h
                || graph.edges[*exit].from != h
            {
                return None;
            }
            Some((
                h,
                Shape {
                    entry: *entry,
                    exit: *exit,
                    back: *back,
                    parent: region.parent.and_then(|p| graph.loops[p].header),
                },
            ))
        })
        .collect()
}

#[derive(Clone, Copy, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::ir::flow::incoming::states) struct Cursor {
    pub done: u8,
    pub required: Option<u8>,
}

#[derive(PartialEq, Eq)]
struct Rule {
    shape: Shape,
    slot: usize,
    allowed: u128,
}

impl Rule {
    fn permits(&self, cursor: Cursor, leaving: bool) -> bool {
        let n = cursor.done;
        if leaving {
            self.allowed & (1u128 << n) != 0 && cursor.required.is_none_or(|k| n == k)
        } else {
            // Passing through a hole is valid if a later exit remains.
            self.allowed >> (n + 1) != 0 && cursor.required.is_none_or(|k| n < k)
        }
    }
}

#[derive(Default, PartialEq, Eq)]
pub(in crate::ir::flow::incoming::states) struct Plan(BTreeMap<u32, Rule>);

pub(super) enum Step {
    Cut(Cursor),
    Follow(Option<ExitEvent>),
}

impl Plan {
    pub(super) fn compile<'a>(
        shapes: &BTreeMap<u32, Shape>,
        rules: impl Iterator<Item = &'a TripRule>,
        guard: u8,
    ) -> Checked<Self> {
        let mut plan = Self::default();
        for r in rules.filter(|r| r.zero_low_image_bits <= guard) {
            let Some(&shape) = shapes.get(&r.header) else {
                continue;
            };
            if shape.entry != r.entry_edge {
                continue;
            }
            let [min, max] = r.bounds;
            if max > 64 || min > max {
                return Err("conflicting_bounds");
            }
            let slot = plan.0.len();
            let rule = plan.0.entry(r.header).or_insert(Rule {
                shape,
                slot,
                allowed: u128::MAX,
            });
            rule.allowed &= (u128::MAX << min) & ((1u128 << (max + 1)) - 1) & !r.excluded;
            if rule.allowed == 0 {
                return Err("conflicting_bounds");
            }
        }
        Ok(plan)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub(super) fn ranges(&self) -> BTreeMap<u32, Vec<[u8; 2]>> {
        self.0
            .iter()
            .map(|(&h, r)| (h, ranges(r.allowed)))
            .collect()
    }

    pub(super) fn describe(
        &self,
        bounds: &mut BTreeMap<u32, [u8; 2]>,
        holes: &mut BTreeMap<u32, Vec<u8>>,
    ) {
        for (&h, r) in &self.0 {
            let min = r.allowed.trailing_zeros() as u8;
            let max = (127 - r.allowed.leading_zeros()) as u8;
            bounds.insert(h, [min, max]);
            let missing: Vec<_> = (min..=max)
                .filter(|n| r.allowed & (1u128 << n) == 0)
                .collect();
            if !missing.is_empty() {
                holes.insert(h, missing);
            }
        }
    }

    /// Attach an exact per-entry requirement only after every entry seed
    /// has been checked on a completed graph. Early pruning has no seeds.
    pub(super) fn step(
        &self,
        graph: &Control,
        edge: usize,
        cursors: &mut [Cursor],
        seeds: Option<(&CounterInputs, usize)>,
    ) -> Checked<Step> {
        let e = graph.edges[edge];
        let mut event = None;
        if let Some(r) = self.0.get(&e.from) {
            let cursor = cursors[r.slot];
            let leaving = edge == r.shape.exit;
            if !r.permits(cursor, leaving) {
                return Ok(Step::Cut(cursor));
            }
            if leaving {
                let parent_trip = r
                    .shape
                    .parent
                    .and_then(|h| self.0.get(&h))
                    .map(|p| cursors[p.slot].done);
                event = Some(ExitEvent {
                    header: e.from,
                    trips: cursor.done,
                    parent_trip,
                });
                cursors[r.slot] = Cursor::default();
            }
        }
        // One edge can leave an inner loop and finish a parent trip.
        if let Some(r) = self.0.get(&e.to) {
            let cursor = &mut cursors[r.slot];
            if edge == r.shape.back {
                cursor.done = cursor
                    .done
                    .checked_add(1)
                    .filter(|&k| k <= 64)
                    .ok_or("count")?;
            } else if edge == r.shape.entry {
                let required = match seeds.and_then(|(map, state)| Some((map.get(&e.to)?, state))) {
                    Some((inputs, state)) => Some(inputs.get(&state).ok_or("missing_seed")?.trips),
                    None => None,
                };
                *cursor = Cursor { done: 0, required };
            } else {
                return Err("entry_mismatch");
            }
        }
        Ok(Step::Follow(event))
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/incoming_refine_trips.rs"]
mod tests;
