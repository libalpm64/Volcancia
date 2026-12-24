//! A may-alias barrier is removed only if all incoming definitions
//! identify mapped image data or disjoint private frame bytes.
use super::*;
use Operand::Register;

pub(super) fn direct_slot(
    frame: &Frame,
    ops: &[Access],
    pc: u32,
    base: Option<&str>,
    displacement: i32,
    width: u16,
) -> Option<i32> {
    let offset = frame.entry_base(base?)?.checked_add(displacement)?;
    let pos = ops.binary_search_by_key(&pc, |op| op.source_rva).ok()?;
    let op = &ops[pos];
    (op.entry_offset == offset && op.bytes == width && op.read && op.write).then_some(offset)
}

pub(super) struct Aliases<'a> {
    g: &'a cfg::Graph,
    frame: &'a Frame,
    image_size: i64,
    residual: Vec<std::ops::Range<i64>>,
    all_private: bool,
    no_stack_escape: bool,
    relocated: bool,
    budget: usize,
}

fn has_stack_escape(g: &cfg::Graph, frame: &Frame) -> bool {
    let entry = g.range.begin_rva;
    let fp = frame.frame_pointer.is_some();
    let is_sp = |r: &str| {
        matches!(r, "rsp" | "esp" | "sp" | "spl")
            || (fp && matches!(r, "rbp" | "ebp" | "bp" | "bpl"))
    };
    for b in &g.blocks {
        let start = if b.begin_rva == entry {
            frame.body_start(b)
        } else {
            0
        };
        for l in b.instructions.iter().skip(start) {
            let ins = &l.instruction;
            if ins.mnemonic == "lea"
                && ins.operands.iter().skip(1).any(|op| {
                    matches!(op, Operand::Memory { base, index, .. }
                        if base.is_some_and(is_sp) || index.is_some_and(is_sp))
                })
            {
                return true;
            }
            if ins
                .operands
                .iter()
                .skip(1)
                .any(|op| matches!(op, Operand::Register { name, .. } if is_sp(name)))
            {
                return true;
            }
            if matches!(ins.mnemonic, "push" | "xchg")
                && ins
                    .operands
                    .iter()
                    .any(|op| matches!(op, Operand::Register { name, .. } if is_sp(name)))
            {
                return true;
            }
        }
    }
    false
}

impl<'a> Aliases<'a> {
    pub fn new(
        a: &Analyzer<'_>,
        g: &'a cfg::Graph,
        frame: &'a Frame,
        events: &BTreeMap<u32, Vec<Access>>,
        reads: &BTreeSet<u32>,
        relocated: bool,
    ) -> Self {
        let residual: Vec<_> = events
            .values()
            .flatten()
            .filter(|op| op.read && reads.contains(&op.source_rva))
            .map(|op| {
                let start = i64::from(op.entry_offset) + i64::from(frame.size());
                start..start + i64::from(op.bytes)
            })
            .collect();
        let all_private = !residual.is_empty()
            && residual
                .iter()
                .all(|r| r.start >= 0 && r.end <= i64::from(frame.usable()));
        // An external caller can supply a pointer into the future frame.
        // A lack of local escapes cannot establish separation at a public entry.
        let entry = g.range.begin_rva;
        let private_entry = entry != a.map().headers.entry_rva
            && !a.map().exports.contains_key(&entry);
        let all_private = all_private && private_entry;
        let no_stack_escape = relocated && all_private && !has_stack_escape(g, frame);
        Self {
            g,
            frame,
            image_size: i64::from(a.map().headers.image_size),
            residual,
            all_private,
            no_stack_escape,
            relocated,
            budget: 65536,
        }
    }
    pub fn private_slot(&self, offset: i32, width: u16) -> bool {
        let lo = i64::from(offset) + i64::from(self.frame.size());
        let hi = lo + i64::from(width);
        lo >= 0
            && hi <= i64::from(self.frame.usable())
            && self.residual.iter().all(|r| r.end <= lo || hi <= r.start)
    }
    fn image(&self, l: &cfg::Located, d: i64, width: i64) -> bool {
        let lo = i64::from(l.rva) + i64::from(l.instruction.len) + d;
        lo >= 0 && lo + width <= self.image_size
    }
    pub fn disjoint(
        &mut self,
        b: &cfg::Block,
        n: usize,
        base: Option<&str>,
        d: i32,
        width: u16,
    ) -> bool {
        let (d, w) = (i64::from(d), i64::from(width));
        match base {
            Some("rip") => self.image(&b.instructions[n], d, w),
            Some(name) => {
                integer_view(name, 64).is_some_and(|(r, _)| self.prove(b, n, r as u8, d, w, 0))
            }
            None => false,
        }
    }
    fn prove(
        &mut self,
        b: &cfg::Block,
        n: usize,
        mut reg: u8,
        mut d: i64,
        w: i64,
        depth: u8,
    ) -> bool {
        if depth > 8 {
            return false;
        }
        for (i, l) in b.instructions[..n].iter().enumerate().rev() {
            if self.budget == 0 {
                return false;
            }
            self.budget -= 1;
            let ins = &l.instruction;
            if ins.modifier.is_some() {
                if self.relocated && ins.modifier == Some("lock") {
                    if !matches!(ins.mnemonic, "cmpxchg" | "cmpxchg8b" | "cmpxchg16b" | "xadd" | "xchg") {
                        continue;
                    }
                    if matches!(ins.mnemonic, "cmpxchg") && reg != 0 {
                        continue;
                    }
                    if matches!(ins.mnemonic, "xadd" | "xchg")
                        && ins.operands.iter().all(|op| reg_num(*op) != Some(reg))
                    {
                        continue;
                    }
                }
                return false;
            }
            if ins.flow == Flow::Call {
                if self.relocated && self.all_private && d >= 0 {
                    if matches!(reg, 3 | 6 | 7 | 12 | 13 | 14 | 15)
                        || (reg == 5 && self.frame.frame_pointer.is_none())
                    {
                        continue;
                    }
                    if reg == 0 && self.no_stack_escape {
                        return true;
                    }
                }
                return false;
            }
            // Only instructions with a known explicit write set may be skipped.
            if matches!(ins.flow, Flow::Conditional | Flow::Jump)
                || matches!(ins.mnemonic, "nop" | "test" | "cmp" | "ucomiss" | "ucomisd" | "comiss" | "comisd" | "ptest")
            {
                continue;
            }
            if self.relocated
                && ins.operands.first().is_some_and(|op| {
                    matches!(op, Operand::Register { name, .. } if name.starts_with("xmm") || name.starts_with("ymm"))
                        || matches!(op, Operand::Memory { .. })
                })
                && !matches!(ins.mnemonic, "xchg" | "xadd" | "cmpxchg" | "cmpxchg8b" | "cmpxchg16b")
            {
                continue;
            }
            if !matches!(
                ins.mnemonic,
                "mov"
                    | "lea"
                    | "movzx"
                    | "movsx"
                    | "movsxd"
                    | "add"
                    | "sub"
                    | "xor"
                    | "or"
                    | "and"
                    | "inc"
                    | "dec"
                    | "shl"
                    | "shr"
                    | "sar"
                    | "not"
                    | "neg"
            ) && !(self.relocated
                && (ins.mnemonic.starts_with("cmov") || ins.mnemonic.starts_with("set")))
            {
                return false;
            }
            let Some(dst) = ins.operands.first() else {
                return false;
            };
            if reg_num(*dst) != Some(reg) {
                continue;
            }
            match (ins.mnemonic, ins.operands.as_slice()) {
                ("mov", [Register { bits: 64, .. }, src @ Register { bits: 64, .. }]) => {
                    let Some(r) = reg_num(*src) else {
                        return false;
                    };
                    if r == 4 {
                        return false;
                    }
                    reg = r;
                }
                ("mov", [Register { bits: 64, .. }, Operand::Memory { .. }])
                    if self.no_stack_escape && d >= 0 =>
                {
                    return true;
                }
                ("lea", [Register { bits: 64, .. }, base_mem!(name, displacement, _)]) => {
                    d += i64::from(*displacement);
                    match *name {
                        "rip" => return self.image(l, d, w),
                        "rsp" => {
                            if b.begin_rva == self.g.range.begin_rva && i < self.frame.body_start(b)
                            {
                                return false;
                            }
                            return d >= 0
                                && d + w <= i64::from(self.frame.usable())
                                && self.residual.iter().all(|r| r.end <= d || d + w <= r.start);
                        }
                        _ => {
                            let Some((r, 0)) = integer_view(name, 64) else {
                                return false;
                            };
                            reg = r as u8;
                        }
                    }
                }
                _ => return false,
            }
        }
        if b.begin_rva == self.g.range.begin_rva {
            return self.relocated
                && self.all_private
                && d >= 0
                && reg != 4
                && (reg != 5 || self.frame.frame_pointer.is_none());
        }
        let mut found = false;
        for pred in &self.g.blocks {
            if self.budget == 0 {
                return false;
            }
            self.budget -= 1;
            for e in &pred.edges {
                if e.target_rva != Some(b.begin_rva.into()) {
                    continue;
                }
                if e.resolution != Resolution::Block
                    || !matches!(
                        e.kind,
                        EdgeKind::Jump | EdgeKind::Taken | EdgeKind::Fallthrough
                    )
                    || !self.prove(pred, pred.instructions.len(), reg, d, w, depth + 1)
                {
                    return false;
                }
                found = true;
            }
        }
        found
    }
}

// Unknown atomics may affect every outstanding byte. Carry that possibility
// across CFG edges (union at joins) until an exact, unconditional write.
// A store never supplies a value here, and the paired read stays in the IR.
pub(super) fn after_barriers(
    f: &Function,
    events: &BTreeMap<u32, Vec<Access>>,
    reads: &BTreeSet<u32>,
    barriers: &BTreeMap<u32, Vec<u32>>,
    bottom: Option<i32>,
) -> Result<()> {
    if barriers.is_empty() {
        return Ok(());
    }
    let mut budget = 1_000_000usize;
    let mut all = BTreeSet::new();
    for op in events
        .values()
        .flatten()
        .filter(|op| op.read && reads.contains(&op.source_rva))
    {
        budget = budget
            .checked_sub(usize::from(op.bytes))
            .context("atomic byte budget")?;
        all.extend(op.entry_offset..op.entry_offset + i32::from(op.bytes));
    }
    ensure!(!all.is_empty(), "unmapped residual bytes");
    // A paired read only needs the barrier check on paths where a byte
    // still lacks a definition. Never infer the value through an atomic.
    // Keep outgoing homes outstanding even after stores, since a call
    // can revoke initialization. Direct call footprints may be larger.
    let floor = if f
        .blocks
        .values()
        .any(|b| matches!(b.exit, Exit::Call { .. }))
    {
        i32::MAX
    } else {
        bottom.map_or(i32::MAX, |base| base + 32)
    };
    let mut roots = barriers.keys().copied();
    let paths = bottom.is_some();
    let root = if paths {
        f.range.begin_rva
    } else {
        roots.next().context("missing barrier")?
    };
    let initial = if paths { all.clone() } else { BTreeSet::new() };
    let mut flow = Worklist::new(
        root,
        (initial, BTreeSet::<i32>::new()),
        |(old, hit), (new, more)| {
            let before = (old.len(), hit.len());
            old.extend(new);
            hit.extend(more);
            before != (old.len(), hit.len())
        },
    );
    if !paths {
        for at in roots {
            flow.seed(at, (BTreeSet::new(), BTreeSet::new()));
        }
    }
    while let Some(pc) = flow.pop() {
        let block = f.blocks.get(&pc).context("missing atomic successor")?;
        let ops = events.get(&pc).context("missing atomic events")?;
        let (mut outstanding, mut affected) = flow.state(pc);
        let mut barrier = barriers.get(&pc).into_iter().flatten().copied().peekable();
        ensure!(
            ops.windows(2).all(|w| {
                w[0].source_rva < w[1].source_rva
                    || (w[0].source_rva == w[1].source_rva
                        && w.iter()
                            .all(|op| op.write && !op.read && !op.preserves_bytes))
            }),
            "ambiguous atomic event order"
        );
        budget = budget
            .checked_sub(1 + ops.len() + affected.len() + outstanding.len())
            .context("atomic byte budget")?;
        for op in ops {
            while barrier.next_if(|&r| r <= op.source_rva).is_some() {
                budget = budget
                    .checked_sub(if paths { outstanding.len() } else { all.len() })
                    .context("atomic byte budget")?;
                affected.clone_from(if paths { &outstanding } else { &all });
            }
            let bytes = op.entry_offset..op.entry_offset + i32::from(op.bytes);
            if op.read && reads.contains(&op.source_rva) {
                ensure!(
                    affected.range(bytes.clone()).next().is_none(),
                    "atomic fixed memory trace"
                );
            }
            if op.write && !op.read && !op.preserves_bytes {
                budget = budget
                    .checked_sub(usize::from(op.bytes))
                    .context("atomic byte budget")?;
                for byte in bytes {
                    affected.remove(&byte);
                    if byte >= floor {
                        outstanding.remove(&byte);
                    }
                }
            }
        }
        if barrier.next().is_some() {
            budget = budget
                .checked_sub(if paths { outstanding.len() } else { all.len() })
                .context("atomic byte budget")?;
            affected.clone_from(if paths { &outstanding } else { &all });
        }
        if !paths && affected.is_empty() {
            continue;
        }
        let state = (outstanding, affected);
        for e in block.exit.edges(None) {
            budget = budget
                .checked_sub(state.0.len() + state.1.len())
                .context("atomic byte budget")?;
            flow.send(e.rva, &state);
        }
    }
    ensure!(
        !paths || flow.len() == f.blocks.len(),
        "unvisited atomic state"
    );
    Ok(())
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_barriers.rs"]
mod tests;
