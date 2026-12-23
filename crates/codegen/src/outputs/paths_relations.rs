//! Bounded must-equalities for low bytes of copied registers and stack slots.
//! A relation carries no initialization credit. It can only refine a guard.
use super::*;

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Copies(BTreeMap<(Place, Place), u16>);

impl Copies {
    pub(super) fn meet(&mut self, other: &Self) {
        self.0.retain(|pair, bits| {
            let Some(width) = other.0.get(pair) else {
                return false;
            };
            *bits = (*bits).min(*width);
            true
        });
    }

    fn forget(&mut self, dest: Place, bits: u16) {
        self.0.retain(|&(left, right), width| {
            [left, right].into_iter().all(|p| match (p, dest) {
                (Place::Slot(a), Place::Slot(b)) => {
                    i64::from(a) + i64::from(*width / 8) <= i64::from(b)
                        || i64::from(b) + i64::from(bits / 8) <= i64::from(a)
                }
                _ => p != dest,
            })
        });
    }

    fn aliases(&self, place: Place, width: u16) -> impl Iterator<Item = Place> + '_ {
        self.0.iter().filter_map(move |(&(a, b), &w)| {
            if w < width {
                None
            } else if a == place {
                Some(b)
            } else if b == place {
                Some(a)
            } else {
                None
            }
        })
    }
}

impl Path {
    pub(super) fn update_copies(&mut self, i: &Decoded) {
        if self.copies.is_none() {
            return;
        }
        if matches!(i.mnemonic, "cmp" | "test" | "bt" | "nop" | "endbr64") || i.is_prefetch() {
            return;
        }
        let mut copies = self.copies.take().unwrap();
        let dst = i.operands.first().copied();
        let dest = dst.and_then(|o| self.place(o).zip(conditions::operand_bits(o)));
        if i.modifier.is_some()
            || matches!(
                i.mnemonic,
                "mul" | "div" | "idiv" | "cwd" | "cdq" | "cqo" | "cbw" | "cwde" | "cdqe" | "xchg"
            )
            || (i.mnemonic == "imul" && i.operands.len() == 1)
        {
            copies.0.clear();
        } else if let Some((to, bits)) = dest {
            copies.forget(to, bits);
            if matches!(i.mnemonic, "mov" | "movzx" | "movsx" | "movsxd")
                && let [_, src] = i.operands.as_slice()
                && let Some(from) = self.place(*src)
                && let Some(width) = conditions::operand_bits(*src)
                && from != to
                && copies.0.len() < 24
            {
                copies
                    .0
                    .insert((from.min(to), from.max(to)), width.min(bits));
            }
        } else {
            // Includes unknown stores, implicit effects and high-byte writes.
            copies.0.clear();
        }
        self.copies = Some(copies);
    }

    pub(super) fn assume(&mut self, key: Predicate, equal: bool) {
        if self.facts.len() < 16 {
            self.facts.insert(key, equal);
        }
        if let Some(copies) = &self.copies {
            for place in copies.aliases(key.place, key.width) {
                if self.facts.len() >= 16 {
                    break;
                }
                self.facts.insert(Predicate { place, ..key }, equal);
            }
        }
    }

    // Used only by the proof state after accounting for the original
    // source read. Even an untaken CMOV still accesses its memory operand.
    pub(super) fn known_move(&self, i: &Decoded, cond: Option<Condition>) -> Option<Decoded> {
        self.copies.as_ref()?;
        let [dst @ Register { .. }, src] = i.operands.as_slice() else {
            return None;
        };
        let take = match (i.mnemonic, cond?) {
            ("cmove", Condition::Equal(eq)) => eq,
            ("cmovne", Condition::Equal(eq)) => !eq,
            ("cmove" | "cmovne", Condition::Compare(bits, a, b)) => {
                Status::compare(if i.mnemonic == "cmove" { "je" } else { "jne" }, bits, a, b)?
            }
            _ => return None,
        };
        let mut selected = i.clone();
        selected.mnemonic = "mov";
        selected.operands[1] = if take { *src } else { *dst };
        Some(selected)
    }

    pub(super) fn preserves_test(&self, i: &Decoded, cond: Option<Condition>) -> bool {
        let Some(Condition::Unknown(Predicate {
            place: Place::Register(r),
            ..
        })) = cond
        else {
            return false;
        };
        self.copies.is_some()
            && matches!(i.mnemonic, "mov" | "movzx" | "movsx" | "movsxd" | "lea")
            && i.operands
                .first()
                .and_then(|o| reg_num(*o))
                .is_some_and(|d| d != r)
    }

    // CMOVE reg,nonzero after testing reg for zero guarantees a nonzero
    // result on both arms. Retain only the low-word assertion, never a
    // guessed return value or a pointer binding.
    pub(super) fn selected_nonzero(
        &self,
        i: &Decoded,
        cond: Option<Condition>,
    ) -> Option<Predicate> {
        if self.copies.is_none() || i.mnemonic != "cmove" {
            return None;
        }
        let [dst, src] = i.operands.as_slice() else {
            return None;
        };
        let Condition::Unknown(key) = cond? else {
            return None;
        };
        if key.rhs != 0
            || self.place(*dst)? != key.place
            || key.width != conditions::operand_bits(*dst)?
        {
            return None;
        }
        (self.operand(*src)? & (u64::MAX >> (64 - key.width)) != 0).then_some(key)
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/outputs_paths_relations.rs"]
mod tests;

// Normalize overlapping output arguments in the callee's entry-RSP
// coordinate system before intersecting paths. Only add equivalent byte
// names inside a known live caller range. Never use this as a may-write bound.
impl Inputs {
    pub(super) fn name_aliases(&self, writes: &mut Bytes) {
        if writes.is_empty() || writes.len() >= 1024 {
            return;
        }
        let known: Vec<_> = self
            .stack
            .iter()
            .zip(&self.available)
            .enumerate()
            .filter_map(|(arg, (&start, &len))| Some((arg as u8, start?, len?)))
            .collect();
        if known.len() < 2 {
            return;
        }
        let mut extra = Bytes::new();
        for &(base, offset) in writes.iter() {
            let Some(at) = self.stack[base as usize].and_then(|n| n.checked_add(offset)) else {
                continue;
            };
            for &(arg, start, len) in &known {
                if arg != base
                    && let Some(delta) = at.checked_sub(start)
                    && (0..len).contains(&delta)
                {
                    extra.insert((arg, delta));
                    if extra.len() + writes.len() > 1024 {
                        return;
                    }
                }
            }
        }
        writes.extend(extra);
    }
}

#[cfg(test)]
include!("../../../../tests/unit/codegen/outputs_paths_relations_direct.rs");
