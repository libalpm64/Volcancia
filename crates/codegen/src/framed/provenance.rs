//! Shared, owner-relative memory facts. A map belongs to ONE frame or
//! formal argument. Translation to another owner is explicit and checked.
use std::collections::BTreeMap;

pub(super) type Fields<T> = BTreeMap<i32, T>;

/// Possible pointer slots are eight bytes wide. Offset arithmetic is
/// widened so even a range ending past i32::MAX cannot become disjoint.
pub(super) fn overlaps(offset: i32, lo: i32, hi: i32) -> bool {
    lo < hi && offset < hi && i64::from(offset) + 8 > i64::from(lo)
}
pub(super) fn kill<T>(slots: &mut Fields<T>, lo: i32, hi: i32) {
    slots.retain(|&n, _| !overlaps(n, lo, hi));
}
pub(super) fn intersect<T: Eq>(slots: &mut Fields<T>, incoming: &Fields<T>) {
    slots.retain(|n, p| incoming.get(n) == Some(p));
}
// The safety analysis must keep disputed slots as possible aliases.
// The output proof above instead needs an identical reaching pointer.
pub(super) fn join_possible<T: Default + Copy + Eq>(
    slots: &mut Fields<T>,
    incoming: &Fields<T>,
    join: impl Fn(T, T) -> T,
) -> bool {
    let mut changed = false;
    for (key, value) in slots.iter_mut() {
        let next = join(*value, incoming.get(key).copied().unwrap_or_default());
        changed |= *value != next;
        *value = next;
    }
    for (&key, &value) in incoming {
        if let std::collections::btree_map::Entry::Vacant(slot) = slots.entry(key) {
            slot.insert(join(T::default(), value));
            changed = true;
        }
    }
    changed
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) struct ByteEffect {
    pub required: bool,
    pub may_write: bool,
    pub defined: bool,
    pub observed: bool,
}
impl ByteEffect {
    fn then(&mut self, next: Self) {
        self.required |= next.required && !self.defined;
        self.may_write |= next.may_write;
        self.defined |= next.defined;
        self.observed = next.observed || (self.observed && !next.may_write);
    }
    fn meet(&mut self, other: Self) {
        self.required |= other.required;
        self.may_write |= other.may_write;
        self.defined &= other.defined;
        self.observed &= other.observed;
    }
}

/// Presence is a may-touch fact, even for paths that never return.
/// Required inputs and possible writes grow. Guaranteed writes and
/// observations shrink at joins. A missing predecessor is unreachable;
/// a missing byte on a reachable predecessor has no guarantees.
#[derive(Clone, Default)]
pub(super) struct Contract(pub BTreeMap<i32, ByteEffect>);
impl Contract {
    pub fn record(&mut self, start: i32, width: u16, write: bool) -> Option<()> {
        for n in start..start.checked_add(i32::from(width))? {
            self.0.entry(n).or_default().then(ByteEffect {
                required: !write,
                may_write: write,
                defined: write,
                observed: !write,
            });
        }
        (self.0.len() <= 1024).then_some(())
    }
    pub fn compose(&mut self, base: i32, child: &Self) -> Option<()> {
        for (&n, &fact) in &child.0 {
            self.0.entry(base.checked_add(n)?).or_default().then(fact);
        }
        (self.0.len() <= 1024).then_some(())
    }
    // Different formals may denote the same physical byte. Their relative
    // event order is unavailable, so an aliasing write kills read evidence.
    // This is neither CFG intersection nor sequential composition.
    pub fn overlay(&mut self, base: i32, formal: &Self) -> Option<()> {
        for (&delta, &fact) in &formal.0 {
            let at = base.checked_add(delta)?;
            let dst = self.0.entry(at).or_default();
            dst.observed = (dst.observed && !fact.may_write) || (fact.observed && !dst.may_write);
            dst.required |= fact.required;
            dst.defined |= fact.defined;
            dst.may_write |= fact.may_write;
        }
        (self.0.len() <= 1024).then_some(())
    }

    // A missing formal or an overflowing displacement destroys a may bound.
    // Never publish the successfully mapped prefix of a failed projection.
    pub fn project<const N: usize>(
        writes: &std::collections::BTreeSet<(u8, i32)>,
        bindings: &[Option<(u8, i32)>; N],
    ) -> Option<BTreeMap<u8, Self>> {
        let mut owners = BTreeMap::<u8, Self>::new();
        for &(arg, delta) in writes {
            let (owner, base) = (*bindings.get(usize::from(arg))?)?;
            let offset = base.checked_add(delta)?;
            offset.checked_add(1)?;
            owners
                .entry(owner)
                .or_default()
                .0
                .entry(offset)
                .or_default()
                .may_write = true;
        }
        Some(owners)
    }

    pub fn meet(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (key, fact) in &mut self.0 {
            let old = *fact;
            fact.meet(other.0.get(key).copied().unwrap_or_default());
            changed |= *fact != old;
        }
        for (&key, &fact) in &other.0 {
            if let std::collections::btree_map::Entry::Vacant(v) = self.0.entry(key) {
                v.insert(ByteEffect::default()).meet(fact);
                changed = true;
            }
        }
        changed
    }
}
