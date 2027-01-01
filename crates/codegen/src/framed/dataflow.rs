//! Frame-specific joins for shared forward dataflow.
pub(super) use volcanica_core::cfg::ForwardFlow as Worklist;

pub(super) fn intersect<T: Copy + Eq + std::ops::BitAndAssign>(old: &mut T, new: &T) -> bool {
    let before = *old;
    *old &= *new;
    *old != before
}

#[cfg(test)]
include!("../../../../tests/unit/codegen/framed_dataflow.rs");
