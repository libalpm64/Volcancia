//! Replay the proposed slice in program order. Check every dependency against
//! the unmodified SSA, including predecessor arm, frame and memory version.
use super::circuit::{LEAF_PUSH, LEAF_SP, MEM, Node, PUSH, Proof, SP, STOP, key, local};
use super::*;
#[path = "preserve.rs"]
pub(super) mod preserve;

// Check coverage independently of the bounded search. Count paths by
// propagating multiplicities in topological order, including parallel
// edges. Only a checked induction can remove a back edge. Any remaining
// cycle, missing exit family or saturated path count fails closed.
pub(super) fn covers(f: &Function, end: Option<u32>, routes: &[Route]) -> bool {
    covers_with_scan(f, end, routes, None)
}

pub(super) fn covers_with_scan(
    f: &Function,
    end: Option<u32>,
    routes: &[Route],
    scan: Option<scan::Scan>,
) -> bool {
    if let Some(s) = scan
        && (end.is_some()
            || !s.valid(f)
            || routes
                .iter()
                .any(|r| !r.blocks.contains(&s.header) || r.blocks.contains(&s.latch)))
    {
        return false;
    }
    covers_cut(f, end, routes, scan.map(|s| (s.latch, s.header)))
}

pub(super) fn covers_cut(
    f: &Function,
    end: Option<u32>,
    routes: &[Route],
    cut: Option<(u32, u32)>,
) -> bool {
    // Only a prefix to the requested site is being claimed. Independently
    // discard suffixes that cannot reach it, never a path back to the site.
    // Replay uses the full predecessor graph even when enumeration cut a loop.
    let live = match end {
        Some(_) => ancestors(f, end, None),
        None => f.blocks.keys().copied().collect(),
    };
    let mut incoming: BTreeMap<_, usize> = live.iter().map(|&at| (at, 0)).collect();
    for (&at, b) in &f.blocks {
        for e in b.exit.edges(None) {
            if cut == Some((at, e.rva)) || !live.contains(&at) || !live.contains(&e.rva) {
                continue;
            }
            let Some(count) = incoming.get_mut(&e.rva) else {
                return false;
            };
            *count += 1;
        }
    }
    let mut queue: Vec<_> = incoming
        .iter()
        .filter_map(|(&at, &n)| (n == 0).then_some(at))
        .collect();
    let mut counts = BTreeMap::from([(f.range.begin_rva, 1usize)]);
    let mut total = 0usize;
    let mut visited = 0;
    while let Some(at) = queue.pop() {
        visited += 1;
        let b = &f.blocks[&at];
        let n = counts.get(&at).copied().unwrap_or(0);
        if end.map_or(matches!(b.exit, Exit::Return { .. }), |site| {
            site == b.exit_rva
        }) {
            total = total.saturating_add(n);
        }
        for edge in b.exit.edges(None) {
            if cut == Some((at, edge.rva)) || !live.contains(&edge.rva) {
                continue;
            }
            let slot = counts.entry(edge.rva).or_default();
            *slot = slot.saturating_add(n);
            let degree = incoming.get_mut(&edge.rva).unwrap();
            *degree -= 1;
            if *degree == 0 {
                queue.push(edge.rva);
            }
        }
    }
    let unique: BTreeSet<_> = routes.iter().map(|r| (&r.blocks, &r.arms)).collect();
    visited == live.len() && total != 0 && total == routes.len() && unique.len() == total
}

pub(super) struct Checked {
    pub complete: bool,
    pub excluded: Option<u32>,
    pub prefix_excluded: bool,
    pub bits: Bits,
    pub stack: Vec<Json>,
}

#[derive(Clone, Copy)]
struct Fact {
    ty: Type,
    bits: Bits,
    offset: Option<i64>,
}
impl Fact {
    fn input(location: Location) -> Self {
        Self {
            ty: location.ty(),
            bits: Bits::default(),
            offset: (location == Location::Rsp).then_some(0),
        }
    }
}

#[derive(Default)]
struct Machine {
    track_slots: bool,
    facts: HashMap<Value, Fact>,
    // Relative to caller entry RSP. Retain each byte's exact last writer.
    bytes: BTreeMap<i64, (Value, u8, Bits)>,
    stack: Vec<Json>,
}

#[cfg(test)]
include!("../../../../tests/unit/ir/cross_call_replay.rs");

// Resolve a bit through exact copies, extracts and the low part of an
// extension. This is a proof of bit identity, not equality of display text.
fn origin(nodes: &BTreeMap<Value, Node>, mut v: Value, mut bit: u8) -> Option<(Value, u8)> {
    for _ in 0..32 {
        match *nodes.get(&v)? {
            Node::Argument { source, .. } | Node::Bind { source } => v = source,
            Node::Compute {
                op: Op::Extract { source, offset },
                ..
            } => {
                bit = bit.checked_add(offset)?;
                v = source;
            }
            Node::Compute {
                op: Op::Extend { source, signed },
                ..
            } => {
                let Node::Compute { ty, .. } = *nodes.get(&source)? else {
                    return None;
                };
                if bit >= ty.bits() {
                    if !signed {
                        return None;
                    }
                    bit = ty.bits() - 1;
                }
                v = source;
            }
            _ => return Some((v, bit)),
        }
    }
    None
}

impl Machine {
    fn division_defined(&self, op: Op, ty: Type, proof: &Proof) -> Option<()> {
        let Op::Divide {
            signed,
            high,
            low,
            divisor,
            ..
        } = op
        else {
            return Some(());
        };
        let d = self.facts.get(&divisor)?.bits.concrete(ty)?;
        if d == 0 {
            return None;
        }
        if !signed {
            return (self.facts.get(&high)?.bits.concrete(ty)? < d).then_some(());
        }
        // An n-bit signed dividend sign-extended to 2n fits after division
        // by any nonzero n-bit divisor except -1 (MIN / -1).
        if d == ty.mask() {
            return None;
        }
        let sign = origin(&proof.nodes, low, ty.bits() - 1)?;
        (0..ty.bits())
            .all(|bit| origin(&proof.nodes, high, bit) == Some(sign))
            .then_some(())
    }

    fn write(&mut self, addr: Option<i64>, id: Value, ty: Type, bits: Bits) {
        let Some(at) = addr else {
            self.bytes.clear();
            return;
        };
        for i in 0..ty.bits() / 8 {
            self.bytes
                .insert(at.wrapping_add(i.into()), (id, i, bits.byte(i)));
        }
    }

    fn step(&mut self, id: Value, op: Op, d: &Definition) -> Option<Fact> {
        let fact = |v: Value| self.facts.get(&v).copied();
        let mut offset = None;
        let bits = match op {
            Op::Load { address, .. } => {
                let mut bits = Bits::default();
                if let Some(at) = fact(address)?.offset {
                    let mut lanes = vec![];
                    for i in 0..d.ty.bits() / 8 {
                        if let Some(&(writer, byte, data)) =
                            self.bytes.get(&at.wrapping_add(i.into()))
                        {
                            bits.known |= data.known << (8 * i);
                            bits.value |= data.value << (8 * i);
                            lanes.push(json!({"lane":i,"writer":writer,"byte":byte}));
                        }
                    }
                    // Recover a pointer only from the same complete, ordered
                    // eight-byte store. Never assemble one from partial facts.
                    if self.track_slots
                        && d.ty == Type::I64
                        && let Some(&(writer, 0, _)) = self.bytes.get(&at)
                        && (1u8..8).all(|i| {
                            self.bytes
                                .get(&at.wrapping_add(i.into()))
                                .is_some_and(|&(w, j, _)| w == writer && j == i)
                        })
                    {
                        offset = fact(writer).and_then(|x| x.offset);
                    }
                    self.stack
                        .push(json!({"node":id,"site":d.rva,"caller_rsp_offset":at,
                        "bits":d.ty.bits(),"forwarded_bytes":lanes}));
                }
                bits
            }
            Op::Store {
                address, source, ..
            } => {
                let data = fact(source)?;
                if self.track_slots {
                    offset = data.offset;
                }
                self.write(fact(address)?.offset, id, d.ty, data.bits);
                data.bits
            }
            Op::Undefined | Op::KnownPrefix { .. } | Op::LFence => return None,
            _ => {
                if let Op::Binary { kind, lhs, rhs } = op
                    && d.ty == Type::I64
                {
                    let (a, b) = (fact(lhs)?, fact(rhs)?);
                    let shift =
                        |a: Fact, b: Fact| Some((a.offset?, b.bits.concrete(Type::I64)? as i64));
                    offset = match kind {
                        Binary::Add => shift(a, b)
                            .or_else(|| shift(b, a))
                            .map(|(x, y)| x.wrapping_add(y)),
                        Binary::Sub => shift(a, b).map(|(x, y)| x.wrapping_sub(y)),
                        _ => None,
                    };
                }
                let mut temp = op;
                let mut args = vec![];
                let mut ok = true;
                temp.operands(|v| {
                    if let Some(x) = fact(*v) {
                        *v = Value(args.len() as u32);
                        args.push((x.ty, x.bits));
                    } else {
                        ok = false;
                    }
                });
                if !ok {
                    return None;
                }
                eval::eval(&Definition { op: temp, ..*d }, &args)
            }
        };
        Some(Fact {
            ty: d.ty,
            bits,
            offset,
        })
    }
}

pub(super) fn check(q: Query<'_>, before: &Route, after: &Route, p: &Proof) -> Option<Checked> {
    check_at(q, before, after, p, None, false)
}

/// Separate entry point for a theorem quantified over arbitrary block inputs.
/// It can never back an entry-to-return or whole-function certificate.
pub(super) fn check_block(
    q: Query<'_>,
    before: &Route,
    after: &Route,
    p: &Proof,
) -> Option<Checked> {
    let &[at] = before.blocks.as_slice() else {
        return None;
    };
    let b = q.caller.blocks.get(&at)?;
    if q.window.is_some() || q.earlier.is_some() || b.exit_rva != q.site {
        return None;
    }
    match &b.exit {
        Exit::Call { site }
            if site.preferred_base.is_none()
                && site.target_rva == q.callee.range.begin_rva
                && q.site.checked_add(site.instruction_len.into())
                    == Some(site.continuation.rva) => {}
        // A direct displacement can name a leaf outside the runtime table.
        // Verify only the proposed leaf's behavior, never its identity.
        Exit::UnknownTarget { site }
            if q.callee.origin == cfg::Origin::LeafCandidate
                && site.frontier.kind == FrontierKind::InferredEntry
                && site.frontier.transfer == Transfer::DirectCall
                && site.frontier.site_rva == q.site
                && site.condition.is_none()
                && site.otherwise.is_none()
                && matches!(site.frontier.target, TargetExpr::Rva{rva} if rva==q.callee.range.begin_rva)
                && site.frontier.continuation_rva == Some(site.continuation.as_ref()?.rva)
                && q.site.checked_add(site.instruction_len.into())
                    == site.frontier.continuation_rva => {}
        _ => return None,
    }
    check_at(q, before, after, p, Some(at), false)
}

/// This entry point alone admits symbolic outputs of inner calls. Neither
/// entry replay nor the leaf checker can consume such a certificate.
pub(super) fn check_effects(
    q: Query<'_>,
    before: &Route,
    after: &Route,
    p: &Proof,
) -> Option<Checked> {
    let &[at] = before.blocks.as_slice() else {
        return None;
    };
    let b = q.caller.blocks.get(&at)?;
    let Exit::UnknownTarget { site } = &b.exit else {
        return None;
    };
    if q.callee.origin != cfg::Origin::Runtime
        || b.exit_rva != q.site
        || site.frontier.kind != FrontierKind::DepthLimit
        || site.frontier.transfer != Transfer::DirectCall
        || !matches!(site.frontier.target,TargetExpr::Rva{rva} if rva==q.callee.range.begin_rva)
        || effects::continuation(b).is_none()
        || q.earlier.is_some()
        || q.window.is_some()
        || q.scan.is_some()
        || q.search.is_some()
        || q.copy_loop.is_some()
        || q.prior_scan.is_some()
    {
        return None;
    }
    check_at(q, before, after, p, Some(at), true)
}

fn check_at(
    q: Query<'_>,
    before: &Route,
    after: &Route,
    p: &Proof,
    block: Option<u32>,
    effects: bool,
) -> Option<Checked> {
    let origin = block.unwrap_or(q.caller.range.begin_rva);
    if let Some(w) = q.window {
        w.validate(q, before, after)?;
    }
    let mut excluded = None;
    let mut prefix_excluded = false;
    let mut zero_tests = HashMap::new();
    if let Some(rule) = q.copy_loop
        && (q.scan.is_some()
            || q.search.is_some()
            || !rule.valid(q.callee)
            || after.blocks.contains(&rule.latch))
    {
        return None;
    }
    if let Some(rule) = q.prior_scan {
        let (site, r) = q.earlier?;
        if !rule.valid(&site.callee)
            || !r.blocks.contains(&rule.header)
            || r.blocks.contains(&rule.latch)
        {
            return None;
        }
    }
    if let Some(rule) = q.scan
        && (!rule.valid(q.callee)
            || !after.blocks.contains(&rule.header)
            || after.blocks.contains(&rule.latch))
    {
        return None;
    }
    if let Some(rule) = q.search
        && (q.scan.is_some()
            || !rule.valid(q.callee)
            || !after.blocks.contains(&rule.header)
            || after.blocks.contains(&rule.latch))
    {
        return None;
    }
    if let Some((site, _)) = q.earlier {
        let first = &q.caller.blocks[&q.caller.range.begin_rva];
        if !matches!(&first.exit,Exit::Call{site:original} if std::ptr::eq(site,&**original))
            || site.preferred_base.is_some()
            || before.arms.first() != Some(&0)
            || before.blocks.get(1) != Some(&site.continuation.rva)
            || first.exit_rva.checked_add(site.instruction_len.into())? != site.continuation.rva
            || site.target_rva != site.callee.range.begin_rva
        {
            return None;
        }
    }
    let mut m = Machine {
        track_slots: q.prior_scan.is_some(),
        ..Machine::default()
    };
    let mut memory = MEM;
    let mut checked = 0;
    let mut guards = vec![];
    let mut complete = true;
    if let Some(n) = p.nodes.get(&MEM) {
        if n != &Node::Memory {
            return None;
        }
        checked += 1;
    }
    let mut args = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for (frame, f, r, steps) in q.segments(before, after) {
        let start = if frame == 0 {
            origin
        } else {
            f.range.begin_rva
        };
        if r.blocks.first() != Some(&start) || r.arms.len() + 1 != r.blocks.len() {
            return None;
        }
        for i in steps {
            let at = *r.blocks.get(i)?;
            let enter_leaf = frame == 0 && i == 0 && q.earlier.is_some();
            if !seen.insert((frame, at)) {
                return None;
            }
            let b = f.blocks.get(&at)?;
            for (&loc, &v) in &b.params {
                let id = key(frame, v);
                let Some(n) = p.nodes.get(&id) else {
                    continue;
                };
                if frame == 1
                    && let Some(s) = q.search
                    && at == s.header
                    && !s.permits(loc, f)
                {
                    return None;
                }
                if frame == 1
                    && let Some(s) = q.copy_loop
                    && at == s.header
                    && !s.permits(loc, f)
                {
                    return None;
                }
                let state = if effects
                    && frame == 1
                    && i > 0
                    && matches!(
                        f.blocks[&r.blocks[i - 1]].exit,
                        Exit::Call { .. } | Exit::UnknownTarget { .. }
                    ) {
                    let prev = r.blocks[i - 1];
                    let site = f.blocks[&prev].exit_rva;
                    if let Some((target, src)) = effects::identity(q.callee, prev, loc) {
                        let source = key(frame, src);
                        if n != &(Node::Transfer {
                            site,
                            target,
                            location: loc,
                            source,
                        }) {
                            return None;
                        }
                        *m.facts.get(&source)?
                    } else {
                        if n != &(Node::PostRegister {
                            site,
                            location: loc,
                        }) {
                            return None;
                        }
                        // Even RSP has no caller-relative offset after an opaque call.
                        Fact {
                            ty: loc.ty(),
                            bits: Bits::default(),
                            offset: None,
                        }
                    }
                } else if frame == 0 && i == q.window.map_or(0, |w| w.start) {
                    if n != &(Node::Input { location: loc }) {
                        return None;
                    }
                    Fact::input(loc)
                } else {
                    let src = *args.get(&loc)?;
                    let expected = if i == 0 {
                        Node::Argument {
                            location: loc,
                            source: src,
                        }
                    } else {
                        Node::Bind { source: src }
                    };
                    if n != &expected {
                        return None;
                    }
                    *m.facts.get(&src)?
                };
                if state.ty != loc.ty() {
                    return None;
                }
                m.facts.insert(id, state);
                checked += 1;
            }
            if frame == 1
                && let Some(rule) = q.search.filter(|s| s.header == at)
            {
                let base = key(frame, *b.params.get(&rule.base)?);
                if m.facts.get(&base)?.ty != Type::I64
                    || !p.nodes.contains_key(&memory)
                    || p.nodes.get(&scan::MEMORY)? != &(Node::SearchMemory { memory, base, rule })
                {
                    return None;
                }
                m.bytes.clear();
                memory = scan::MEMORY;
                checked += 1;
            }
            if frame == 1
                && let Some(rule) = q.copy_loop.filter(|s| s.header == at)
            {
                let base = key(frame, *b.params.get(&rule.base)?);
                if m.facts.get(&base)?.ty != Type::I64
                    || !p.nodes.contains_key(&memory)
                    || p.nodes.get(&scan::MEMORY)? != &(Node::CopyMemory { memory, base, rule })
                {
                    return None;
                }
                m.bytes.clear();
                memory = scan::MEMORY;
                checked += 1;
            }
            let scan_rule = match frame {
                1 => q.scan,
                2 => q.prior_scan,
                _ => None,
            };
            if let Some(rule) = scan_rule.filter(|s| s.header == at) {
                let slot = if frame == 2 {
                    circuit::PRIOR_MEMORY
                } else {
                    scan::MEMORY
                };
                let base = key(frame, *b.params.get(&rule.base)?);
                if m.facts.get(&base)?.ty != Type::I64
                    || !p.nodes.contains_key(&memory)
                    || p.nodes.get(&slot)? != &(Node::ScanMemory { memory, base, rule })
                {
                    return None;
                }
                // A verified scan changes only its two cells. Preserve
                // disjoint bytes for the return-address and pointer checks.
                if frame == 2
                    && let Some(at) = m.facts.get(&base)?.offset
                {
                    for n in [rule.count_offset, rule.cursor_offset] {
                        for i in 0..8 {
                            m.bytes.remove(&at.wrapping_add(n).wrapping_add(i));
                        }
                    }
                } else {
                    m.bytes.clear();
                }
                memory = slot;
                checked += 1;
            }
            for d in &b.definitions {
                let id = key(frame, d.value);
                let prior = memory;
                match d.op {
                    Op::LFence | atomic_access!() => {
                        complete = false;
                        memory = STOP;
                        m.bytes.clear();
                        if p.nodes.contains_key(&id) {
                            return None;
                        }
                        continue;
                    }
                    Op::Store { .. } => {
                        memory = id;
                        if !p.nodes.contains_key(&id) {
                            m.bytes.clear();
                        }
                    }
                    _ => {}
                }
                let Some(n) = p.nodes.get(&id) else {
                    continue;
                };
                let Node::Compute {
                    site,
                    ty,
                    op,
                    memory: prev,
                } = *n
                else {
                    return None;
                };
                if d.rva != site || d.ty != ty || prev != d.op.is_memory_effect().then_some(prior) {
                    return None;
                }
                // Map certificate operands back into their original local
                // namespace. An operand cannot cross a frame via a raw ID.
                let mut original = op;
                let mut ok = true;
                original.operands(|v| {
                    if let Some(original) = local(frame, *v).filter(|_| m.facts.contains_key(v)) {
                        *v = original;
                    } else {
                        ok = false;
                    }
                });
                let mut expected = if effects && effects::zero_idiom(b, d) {
                    Op::Constant { bits: 0 }
                } else {
                    d.op
                };
                if let Op::Load { forwarded_from, .. } = &mut expected {
                    *forwarded_from = None;
                }
                if !ok || original != expected {
                    return None;
                }
                if let Some(prev) = prev
                    && !p.nodes.contains_key(&prev)
                {
                    return None;
                }
                m.division_defined(op, d.ty, p)?;
                let value = m.step(id, op, d)?;
                m.facts.insert(id, value);
                checked += 1;
            }
            args.clear();
            let inner_call = frame == 0 && q.window.is_some_and(|w| w.call == i);
            if let Some(&arm) = r.arms.get(i).filter(|_| !enter_leaf && !inner_call) {
                let next = match &b.exit {
                    Exit::Jump { target } if arm == 0 => Some(target),
                    Exit::Branch {
                        condition,
                        taken,
                        otherwise,
                    } if arm < 2 => {
                        let test = key(frame, *condition);
                        guards.push((b.exit_rva, test, arm == 0));
                        if let Some(v) = m.facts.get(&test) {
                            // Opposite answers to the same full-width stack
                            // zero test are impossible in one memory version.
                            let conflict = q.prior_scan.is_some()
                                && frame == 2
                                && [false, true].into_iter().any(|negated| {
                                    let Some(load) = scan::tested(b, *condition, negated) else {
                                        return false;
                                    };
                                    let Some(Node::Compute {
                                        ty,
                                        op: Op::Load { address, .. },
                                        memory: Some(version),
                                        ..
                                    }) = p.nodes.get(&key(frame, load))
                                    else {
                                        return false;
                                    };
                                    let Some(at) = m.facts.get(address).and_then(|x| x.offset)
                                    else {
                                        return false;
                                    };
                                    let zero = (arm == 0) != negated;
                                    zero_tests
                                        .insert((*version, at, *ty), zero)
                                        .is_some_and(|prev| prev != zero)
                                });
                            if conflict
                                || v.bits
                                    .concrete(Type::I1)
                                    .is_some_and(|bit| (bit != 0) != (arm == 0))
                            {
                                if q.scan.is_none() && q.search.is_none() && q.copy_loop.is_none() {
                                    return None;
                                }
                                excluded.get_or_insert(b.exit_rva);
                                prefix_excluded |= frame != 1;
                            }
                        } else {
                            complete = false;
                        }
                        Some(if arm == 0 { taken } else { otherwise })
                    }
                    Exit::Call { .. } | Exit::UnknownTarget { .. }
                        if effects && frame == 1 && arm == 0 =>
                    {
                        let next = effects::continuation(b)?;
                        if next.rva != r.blocks[i + 1] {
                            return None;
                        }
                        m.bytes.clear();
                        memory = effects::post_memory(i);
                        if let Some(n) = p.nodes.get(&memory) {
                            if n != &(Node::PostMemory { site: b.exit_rva }) {
                                return None;
                            }
                            checked += 1;
                        }
                        None
                    }
                    Exit::Call { site } if arm == 0 && site.preferred_base.is_none() => {
                        // This uses another call's summary. Even if an exact
                        // identity is available, it is outside this two-frame
                        // replay and does not grant closure or a memory copy.
                        complete = false;
                        memory = STOP;
                        m.bytes.clear();
                        for (&location, &v) in &site.outputs {
                            let id = key(frame, v);
                            let Some(n) = p.nodes.get(&id) else {
                                continue;
                            };
                            let root = if frame == 0 { q.caller } else { q.callee };
                            let s = root.calls.get(&at)?;
                            if !s.summarized()
                                || s.site != b.exit_rva
                                || s.target != site.target_rva
                            {
                                return None;
                            }
                            let source = key(frame, s.results.get(&location)?.from_input?);
                            if n != &(Node::Transfer {
                                site: b.exit_rva,
                                target: site.target_rva,
                                location,
                                source,
                            }) {
                                return None;
                            }
                            let state = *m.facts.get(&source)?;
                            if state.ty != location.ty() {
                                return None;
                            }
                            m.facts.insert(id, state);
                            checked += 1;
                        }
                        Some(&site.continuation)
                    }
                    Exit::Call { .. } | Exit::UnknownTarget { .. } if arm == 0 => {
                        complete = false;
                        memory = STOP;
                        m.bytes.clear();
                        if b.exit.edges(None).next()?.rva != r.blocks[i + 1] {
                            return None;
                        }
                        None
                    }
                    _ => return None,
                };
                if let Some(target) = next {
                    if target.rva != r.blocks[i + 1] {
                        return None;
                    }
                    args.extend(
                        target
                            .arguments
                            .iter()
                            .map(|(&loc, &v)| (loc, key(frame, v))),
                    );
                }
            } else if frame == 1
                && let Some(w) = q.window
            {
                let Exit::Return { outputs } = &b.exit else {
                    return None;
                };
                let Exit::UnknownTarget { site } = &q.caller.blocks[&before.blocks[w.call]].exit
                else {
                    return None;
                };
                let at = m.facts.get(&SP)?.offset?;
                if m.facts.get(&key(1, *outputs.get(&Location::Rsp)?))?.offset != Some(at)
                    || !p.nodes.contains_key(&memory)
                    || !(0u8..8).all(|i| {
                        m.bytes
                            .get(&at.wrapping_add(i.into()))
                            .is_some_and(|&(writer, byte, _)| writer == PUSH && byte == i)
                    })
                {
                    return None;
                }
                args.extend(outputs.iter().map(|(&loc, &v)| (loc, key(1, v))));
                args.insert(Location::Rsp, key(0, *site.inputs.get(&Location::Rsp)?));
            } else if frame == 0 && (q.window.is_none() || inner_call) {
                if !enter_leaf && b.exit_rva != q.site {
                    return None;
                }
                let (sp_id, push_id, target) = if enter_leaf {
                    (LEAF_SP, LEAF_PUSH, q.earlier?.0.target_rva)
                } else {
                    (SP, PUSH, q.callee.range.begin_rva)
                };
                let (inputs, continuation) = match &b.exit {
                    Exit::Call { site }
                        if site.target_rva == target && site.preferred_base.is_none() =>
                    {
                        (
                            &site.inputs,
                            b.exit_rva.checked_add(site.instruction_len.into())?,
                        )
                    }
                    Exit::UnknownTarget { site }
                        if site.frontier.transfer == Transfer::DirectCall
                            && matches!(site.frontier.target,TargetExpr::Rva{rva} if rva==q.callee.range.begin_rva) =>
                    {
                        // In a conditional window the exact nested edge and
                        // ordinary return are checked separately. No claim
                        // about entry-to-window coverage follows from that.
                        // Only check_block can supply a separately validated
                        // inferred leaf. Entry replay still rejects this edge.
                        if !inner_call && block.is_none() {
                            complete = false;
                        }
                        (&site.inputs, site.continuation.as_ref()?.rva)
                    }
                    _ => return None,
                };
                args.extend(inputs.iter().map(|(&loc, &v)| (loc, key(0, v))));
                if let Some(n) = p.nodes.get(&sp_id) {
                    let caller_sp = *args.get(&Location::Rsp)?;
                    if n != &(Node::Stack { caller_sp }) {
                        return None;
                    }
                    let offset = m.facts.get(&caller_sp)?.offset.map(|x| x.wrapping_sub(8));
                    m.facts.insert(
                        sp_id,
                        Fact {
                            ty: Type::I64,
                            bits: Bits::default(),
                            offset,
                        },
                    );
                    checked += 1;
                }
                if let Some(n) = p.nodes.get(&push_id) {
                    let image_base = *args.get(&Location::ImageBase)?;
                    if !m.facts.contains_key(&image_base)
                        || !p.nodes.contains_key(&memory)
                        || n != &(Node::Push {
                            memory,
                            at: sp_id,
                            image_base,
                            continuation,
                        })
                    {
                        return None;
                    }
                    m.write(
                        m.facts.get(&sp_id)?.offset,
                        push_id,
                        Type::I64,
                        Bits::default(),
                    );
                    checked += 1;
                }
                args.insert(Location::Rsp, sp_id);
                memory = push_id;
            } else if frame == 2 {
                let (site, _) = q.earlier?;
                let Exit::Return { outputs } = &b.exit else {
                    return None;
                };
                let at = m.facts.get(&LEAF_SP)?.offset?;
                let returned_sp = match outputs.get(&Location::Rsp) {
                    Some(&v) => key(2, v),
                    None if !site.outputs.contains_key(&Location::Rsp)
                        && site.callee.blocks.values().all(|b| !matches!(
                            &b.exit, Exit::Return { outputs } if outputs.contains_key(&Location::Rsp)
                        )) => LEAF_SP,
                    None => return None,
                };
                if m.facts.get(&returned_sp)?.offset != Some(at)
                    || !p.nodes.contains_key(&memory)
                    || !(0u8..8).all(|i| {
                        m.bytes
                            .get(&at.wrapping_add(i.into()))
                            .is_some_and(|&(writer, byte, _)| writer == LEAF_PUSH && byte == i)
                    })
                {
                    return None;
                }
                for (&loc, &v) in &site.outputs {
                    let dest = key(0, v);
                    let Some(n) = p.nodes.get(&dest) else {
                        continue;
                    };
                    let source = if loc == Location::Rsp {
                        key(0, *site.inputs.get(&loc)?)
                    } else {
                        key(2, *outputs.get(&loc)?)
                    };
                    if n != &(Node::Bind { source }) || m.facts.get(&source)?.ty != loc.ty() {
                        return None;
                    }
                    m.facts.insert(dest, m.facts[&source]);
                    checked += 1;
                }
                args.extend(
                    site.continuation
                        .arguments
                        .iter()
                        .map(|(&loc, &v)| (loc, key(0, v))),
                );
            } else {
                let Exit::Return { outputs } = &b.exit else {
                    return None;
                };
                if p.result != key(frame, *outputs.get(&q.read.location)?) {
                    return None;
                }
            }
        }
    }
    let result = m.facts.get(&p.result)?;
    if checked != p.nodes.len() || guards != p.guards || result.ty != q.read.location.ty() {
        return None;
    }
    let known = result.bits.known & q.read.mask;
    Some(Checked {
        complete,
        excluded,
        prefix_excluded,
        bits: Bits {
            known,
            value: result.bits.value & known,
        },
        stack: m.stack,
    })
}
