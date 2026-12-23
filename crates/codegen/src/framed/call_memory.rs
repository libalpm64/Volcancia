//! Sparse memory SSA for one stack owner and all its checked callees.
//! Each word has an immutable reaching definition. Cloning a path shares
//! predecessors. Queries compute which current bytes have a verified use,
//! never a value or a guess about an unknown target.
use std::{cell::OnceCell, collections::BTreeMap, rc::Rc};

type Link = Rc<Version>;
#[derive(Clone, Default)]
pub(super) struct Memory(BTreeMap<i32, Link>);

enum Effect {
    Store(u64),
    Pointer { offset: i32, origin: i32 },
    Load(u64),
    Phi(Link),
    Return(u64),
}
struct Version {
    prior: Option<Link>,
    effect: Effect,
    depth: u16,
    used: OnceCell<u64>,
}
impl Version {
    fn reads(&self) -> u64 {
        *self.used.get_or_init(|| {
            let before = self.prior.as_deref().map_or(0, Self::reads);
            match &self.effect {
                Effect::Store(mask) => before & !mask,
                Effect::Pointer { offset, .. } => before & !(255u64 << (offset & 63)),
                Effect::Load(mask) => before | mask,
                Effect::Phi(other) => before & other.reads(),
                Effect::Return(live) => before & live,
            }
        })
    }
}
impl Memory {
    fn push(&mut self, word: i32, effect: Effect) {
        if self.0.len() >= 64 && !self.0.contains_key(&word) {
            return;
        }
        let mut prior = self.0.remove(&word);
        let mut depth = prior.as_ref().map_or(0, |p| p.depth);
        if let Effect::Phi(other) = &effect {
            depth = depth.max(other.depth);
        }
        // Bound both recursive queries and destruction. Compact a long
        // chain to its exact byte fact, never to an assumed initialization.
        if depth >= 96 {
            let bits = prior.as_ref().map_or(0, |p| p.reads());
            let bits = match effect {
                Effect::Pointer { .. } => unreachable!("outgoing frame has at most twelve slots"),
                Effect::Load(mask) => bits | mask,
                Effect::Store(mask) => bits & !mask,
                Effect::Return(mask) => bits & mask,
                Effect::Phi(other) => bits & other.reads(),
            };
            if bits != 0 {
                self.push(word, Effect::Load(bits));
            }
            return;
        }
        self.0.insert(
            word,
            Rc::new(Version {
                prior: prior.take(),
                effect,
                depth: depth + 1,
                used: OnceCell::new(),
            }),
        );
    }
    fn range(&mut self, lo: i32, hi: i32, make: fn(u64) -> Effect) {
        if lo >= hi {
            return;
        }
        for word in (lo >> 6)..=((hi - 1) >> 6) {
            let start = if word == lo >> 6 { lo & 63 } else { 0 };
            let end = if word == (hi - 1) >> 6 {
                (hi - 1) & 63
            } else {
                63
            };
            self.push(word, make((u64::MAX << start) & (u64::MAX >> (63 - end))));
        }
    }
    // These versions live in an outgoing frame, separate from the
    // ancestor bytes. scan_slot proves aligned, non-overlapping, unique
    // definitions before insertion. Each call consumes its entire frame.
    pub(super) fn argument(&mut self, offset: i32, origin: i32) {
        self.push(offset >> 6, Effect::Pointer { offset, origin });
    }
    pub(super) fn arguments(&self) -> impl Iterator<Item = (i32, i32)> + '_ {
        self.0
            .values()
            .flat_map(|head| std::iter::successors(Some(head.as_ref()), |v| v.prior.as_deref()))
            .filter_map(|v| match v.effect {
                Effect::Pointer { offset, origin } => Some((offset, origin)),
                _ => None,
            })
    }
    pub(super) fn store(&mut self, lo: i32, hi: i32) {
        self.range(lo, hi, Effect::Store)
    }
    pub(super) fn load(&mut self, lo: i32, hi: i32) {
        self.range(lo, hi, Effect::Load)
    }
    pub(super) fn uses(&self) -> impl Iterator<Item = (i32, u64)> + '_ {
        self.0
            .iter()
            .map(|(&word, v)| (word, v.reads()))
            .filter(|(_, bits)| *bits != 0)
    }
    pub(super) fn meet(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (word, before) in self.clone().uses() {
            match other.0.get(&word) {
                Some(next) if before & next.reads() == before => continue,
                Some(next) => self.push(word, Effect::Phi(next.clone())),
                None => {
                    self.0.remove(&word);
                }
            }
            changed = true;
        }
        changed
    }
    pub(super) fn returned(&self, live: &BTreeMap<i32, u64>) -> Self {
        let mut out = self.clone();
        out.0.retain(|w, _| live.contains_key(w));
        for (&word, &bits) in live {
            if out.0.contains_key(&word) {
                out.push(word, Effect::Return(bits));
            }
        }
        out
    }
}
