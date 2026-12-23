//! Inductive output inference for closed self-recursive routines.
//! A candidate byte is assumed only at a strictly smaller returning call.
//! Intersect that hypothesis with every normal return to a fixed point.
//! No assumptions about termination, the returned value, or other effects.
use super::*;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Value {
    // Only exact unmodified input pointers are useful as destinations.
    arg: Option<u8>,
    // A local address or a pointer received from an ancestor's frame.
    // At a join, even one possible such pointer restricts subsequent uses.
    borrowed: bool,
    local: Option<i32>,
}
impl Value {
    fn meet(&mut self, other: Self) {
        if self.arg != other.arg {
            self.arg = None;
        }
        if self.local != other.local {
            self.local = None;
        }
        self.borrowed |= other.borrowed;
    }
}

#[derive(Clone, Default, PartialEq, Eq)]
struct StateAt {
    regs: [Value; 16],
    slots: BTreeMap<i32, Value>,
    // Only full 64-bit MOV stores are accepted, never partial fields.
    writes: [u8; 4],
}
impl StateAt {
    fn merge(&mut self, other: &Self) {
        for (a, b) in self.regs.iter_mut().zip(other.regs) {
            a.meet(b);
        }
        for (a, b) in self.writes.iter_mut().zip(other.writes) {
            *a &= b;
        }
        self.slots.retain(|k, v| {
            if let Some(other) = other.slots.get(k) {
                v.meet(*other);
                true
            } else {
                false
            }
        });
    }

    fn step(&mut self, frame: &Frame, base: &State, i: &Decoded) -> Option<()> {
        if i.modifier.is_some() {
            return None;
        }
        if matches!(i.mnemonic, "nop" | "endbr64" | "test" | "cmp") {
            return Some(());
        }
        if !matches!(i.mnemonic, "mov" | "lea") {
            return None;
        }
        let &[dst, src] = i.operands.as_slice() else {
            return None;
        };
        let reg = |o| reg_num(o).map(usize::from);
        let frame_reg = |r| r == 4 || (frame.frame_pointer.is_some() && r == 5);
        let mem = |o| match o {
            base_mem!(name, displacement, _) => {
                let r = integer_view(name, 64)?.0;
                (!frame_reg(r)).then_some((self.regs[r], displacement))
            }
            _ => None,
        };
        let (Register { bits: 64, .. } | Memory { bits: 64, .. }) = dst else {
            return None;
        };
        let value = if i.mnemonic == "lea" {
            if let Some((STACK, k)) = base.address(src) {
                if k < 32 - frame.size() || k.checked_add(8)? > frame.private_end() {
                    return None;
                }
                Value {
                    borrowed: true,
                    local: Some(k),
                    arg: None,
                }
            } else {
                if mem(src)?.0.borrowed {
                    return None;
                }
                Value::default()
            }
        } else if let Some(r) = reg(src) {
            if frame_reg(r) {
                return None;
            }
            self.regs[r]
        } else if let Some((STACK, k)) = base.address(src) {
            if k % 8 != 0
                || k < 32 - frame.size()
                || k > 32
                || (k < 8 && k.checked_add(8)? > frame.private_end())
            {
                return None;
            }
            *self.slots.get(&k)?
        } else if matches!(src, Immediate { .. }) {
            Value::default()
        } else {
            if mem(src)?.0.borrowed {
                return None;
            }
            Value::default()
        };
        if let Some(r) = reg(dst) {
            if frame_reg(r) {
                return None;
            }
            self.regs[r] = value;
        } else if let Some((STACK, k)) = base.address(dst) {
            if k % 8 != 0
                || !(k >= 32 - frame.size() && k.checked_add(8)? <= frame.private_end()
                    || (8..=32).contains(&k))
            {
                return None;
            }
            self.slots.insert(k, value);
        } else {
            let (ptr, off) = mem(dst)?;
            // No frame pointer escapes, and a borrowed object can only be
            // written within its eight bytes. Unknown stores elsewhere
            // contribute no initialization evidence.
            if value.borrowed || ptr.borrowed && (ptr.arg.is_none() || off != 0) {
                return None;
            }
            if let Some(arg) = ptr.arg
                && off == 0
            {
                self.writes[arg as usize] = u8::MAX;
            }
        }
        Some(())
    }

    fn recurse(&mut self, slot: usize, hypothesis: [u8; 4], used: [bool; 4]) -> Option<()> {
        for (n, r) in ARG.into_iter().enumerate() {
            if !used[n] {
                continue;
            }
            let v = self.regs[r];
            if v.borrowed && (n != slot || v.arg.is_none() && v.local.is_none()) {
                return None;
            }
            if let Some(k) = v.local {
                if self.slots.get(&k).is_some_and(|v| v.borrowed) {
                    return None;
                }
                // A missing must-write is not a no-write. In either case
                // the previous pointer identity is no longer reliable.
                self.slots.remove(&k);
                if hypothesis[n] != 0 {
                    self.slots.insert(k, Value::default());
                }
            }
            if let Some(a) = v.arg {
                self.writes[a as usize] |= hypothesis[n];
            }
        }
        // Callee has no access to incoming stack arguments in this
        // restricted language. Volatile registers may carry aliases.
        for r in [0, 1, 2, 8, 9, 10, 11] {
            self.regs[r] = Value {
                borrowed: true,
                ..Value::default()
            };
        }
        Some(())
    }
}

fn check(
    g: &cfg::Graph,
    frame: &Frame,
    slot: usize,
    hypothesis: [u8; 4],
    budget: &mut usize,
) -> Option<[u8; 4]> {
    let root = g.range.begin_rva;
    let blocks: BTreeMap<_, _> = g.blocks.iter().map(|b| (b.begin_rva, b)).collect();
    let base = State::entry(frame);
    let used = ARG.map(|r| {
        g.instructions().any(|item| {
            item.instruction.operands.iter().any(|&o| match o {
                Memory { base, index, .. } => [base, index]
                    .into_iter()
                    .flatten()
                    .any(|s| integer_view(s, 64).is_some_and(|(n, _)| n == r)),
                _ => reg_num(o).map(usize::from) == Some(r),
            })
        })
    });
    let mut first = StateAt::default();
    for reg in &mut first.regs {
        reg.borrowed = true;
    }
    for (n, r) in ARG.into_iter().enumerate() {
        first.regs[r] = Value {
            arg: Some(n as u8),
            borrowed: n == slot,
            local: None,
        };
    }
    let mut todo = VecDeque::from([root]);
    let mut at = BTreeMap::from([(root, first)]);
    let mut result = [u8::MAX; 4];
    let mut returned = false;
    while let Some(pc) = todo.pop_front() {
        let b = blocks.get(&pc)?;
        *budget = budget.checked_sub(b.instructions.len() + 1)?;
        let mut state = at.get(&pc)?.clone();
        let code = b
            .instructions
            .iter()
            .map(|i| &i.instruction)
            .collect::<Vec<_>>();
        let start = if pc == root { frame.prologue.len() } else { 0 };
        let ret = code.last()?.flow == Flow::Return;
        let end = if ret {
            frame.epilogue(&code).ok()?
        } else {
            code.len()
        };
        for &i in code.get(start..end)? {
            match i.flow {
                Flow::Next => state.step(frame, &base, i)?,
                Flow::Call
                    if i.direct_target() == Some(i64::from(root))
                        && frame.usable() >= 32
                        && frame.size() % 16 == 8 =>
                {
                    state.recurse(slot, hypothesis, used)?
                }
                Flow::Jump | Flow::Conditional if i.direct_target().is_some() => (),
                _ => return None,
            }
        }
        if ret {
            returned = true;
            for (a, b) in result.iter_mut().zip(state.writes) {
                *a &= b;
            }
            continue;
        }
        let mut n = 0;
        for edge in b.edges.iter().filter(|e| e.kind != EdgeKind::Call) {
            if edge.resolution != Resolution::Block {
                return None;
            }
            let to = u32::try_from(edge.target_rva?).ok()?;
            if to == root {
                return None;
            }
            n += 1;
            if let Some(old) = at.get_mut(&to) {
                let prev = old.clone();
                old.merge(&state);
                if *old == prev {
                    continue;
                }
            } else {
                at.insert(to, state.clone());
            }
            todo.push_back(to);
        }
        if n == 0 {
            return None;
        }
    }
    returned.then_some(result)
}

pub(super) fn infer(image: &Analyzer<'_>, target: u32) -> Option<Bytes> {
    let g = image.at(target).ok()?;
    if g.origin != cfg::Origin::Runtime
        || g.range.begin_rva != target
        || !g.issues.is_empty()
        || g.exception.is_some()
        || !g.instructions().any(|l| {
            l.instruction.flow == Flow::Call
                && l.instruction.direct_target() == Some(i64::from(target))
        })
    {
        return None;
    }
    let u = image.map().lookup(target)?.unwind.as_ref()?;
    let frame = Frame::checked_prefix(g.instructions(), u, None).ok()?;
    let mut budget = 16384;
    for slot in 0..4 {
        let mut candidate = [u8::MAX; 4];
        while let Some(got) = check(&g, &frame, slot, candidate, &mut budget) {
            if got == candidate {
                let mut bytes = Bytes::new();
                for (arg, mask) in got.into_iter().enumerate() {
                    if mask == u8::MAX {
                        bytes.extend((0..8).map(|off| (arg as u8, off)));
                    }
                }
                if !bytes.is_empty() {
                    return Some(bytes);
                }
                break;
            }
            if got.iter().zip(candidate).any(|(new, old)| new & !old != 0) {
                return None;
            }
            candidate = got;
        }
    }
    None
}
