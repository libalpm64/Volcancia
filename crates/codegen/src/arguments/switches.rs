//! Reconstruct bounded relative dispatches. Only the compiler and caller
//! index use this graph. The ordinary analyzer keeps its indirect frontier.
use super::*;
use Operand::*;

fn register(op: Operand, bits: u16) -> Option<u8> {
    if !matches!(op, Register{bits:w,..} if w==bits) {
        return None;
    }
    reg_num(op)
}

/// GCC can hoist a table address out of a loop. Walk back to the
/// same LEA on every path. Calls preserve only Win64 nonvolatile registers.
fn reaching_lea(g: &cfg::Graph, at: u32, reg: u8, scheduled: bool) -> Option<&cfg::Located> {
    if reg == 4 {
        return None;
    }
    let mut incoming = BTreeMap::<u32, Vec<u32>>::new();
    for b in &g.blocks {
        for edge in &b.edges {
            if edge.resolution == Resolution::Block && edge.kind != EdgeKind::Call {
                incoming
                    .entry(u32::try_from(edge.target_rva?).ok()?)
                    .or_default()
                    .push(b.begin_rva);
            }
        }
    }
    let mut found: Option<&cfg::Located> = None;
    let mut visited = BTreeSet::new();
    let mut pending = vec![at];
    'path: while let Some(pc) = pending.pop() {
        if !visited.insert(pc) {
            continue;
        }
        if visited.len() > 512 {
            return None;
        }
        let b = &g.blocks[g.blocks.binary_search_by_key(&pc, |b| b.begin_rva).ok()?];
        for loc in b.instructions.iter().rev() {
            let i = &loc.instruction;
            if i.modifier.is_some() {
                return None;
            }
            if scheduled && cfg::bounds::vector_only(i) || i.flow == Flow::Call && nonvolatile(reg)
            {
                continue;
            }
            if matches!(i.flow, Flow::Conditional | Flow::Jump)
                || matches!(i.mnemonic, "cmp" | "test" | "bt" | "nop" | "push")
            {
                continue;
            }
            if !((ops::basic_integer(i.mnemonic)
                || matches!(
                    i.mnemonic,
                    "pop"
                        | "movdqu"
                        | "movups"
                        | "movaps"
                        | "movdqa"
                        | "movsd"
                        | "movss"
                        | "bswap"
                        | "adc"
                        | "sbb"
                        | "shlx"
                        | "shrx"
                        | "sarx"
                        | "rorx"
                ))
                || i.mnemonic.starts_with("cmov")
                || i.mnemonic.starts_with("set")
                || (i.mnemonic == "imul" && i.operands.len() > 1))
            {
                return None;
            }
            if reg_num(*i.operands.first()?) == Some(reg) {
                if i.mnemonic != "lea" || found.is_some_and(|p| p.rva != loc.rva) {
                    return None;
                }
                found = Some(loc);
                continue 'path;
            }
        }
        if pc == g.range.begin_rva {
            return None;
        }
        pending.extend(incoming.get(&pc)?);
    }
    found
}

// A narrow CMP only bounds the full index when a reaching write
// cleared every upper bit. Follow a single predecessor, never a join or
// an implicit clobber. A repeated memory read is not proof of equality.
fn bounded_index(
    g: &cfg::Graph,
    guard: &cfg::Block,
    prior: &[cfg::Located],
    key: Operand,
    idx: u8,
    scheduled: bool,
) -> Option<()> {
    let Register { name, bits } = key else {
        return None;
    };
    let (k, offset) = integer_view(name, bits)?;
    let k = k as u8;
    if offset != 0 || idx == 4 || k == 4 {
        return None;
    }
    let mut pc = guard.begin_rva;
    let mut items = prior;
    for _ in 0..8 {
        for loc in items.iter().rev() {
            let i = &loc.instruction;
            if i.modifier.is_some() {
                return None;
            }
            if scheduled && cfg::bounds::vector_only(i)
                || matches!(i.flow, Flow::Jump | Flow::Conditional)
                || matches!(i.mnemonic, "test" | "cmp" | "nop" | "bt")
            {
                continue;
            }
            if !matches!(
                i.mnemonic,
                "mov" | "movzx" | "lea" | "add" | "sub" | "and" | "or" | "xor" | "movsx" | "movsxd"
            ) {
                return None;
            }
            let [to, from] = i.operands.as_slice() else {
                return None;
            };
            let Some(reg) = reg_num(*to) else { continue };
            if reg == idx {
                if register(*to, 32) != Some(idx) {
                    return None;
                }
                let copy =
                    from == &key && matches!((i.mnemonic, bits), ("mov", 32) | ("movzx", 8 | 16));
                let narrow = i.mnemonic == "movzx"
                    && matches!(from,Register{bits:w,..}|Memory{bits:w,..} if *w<=bits);
                return (copy || (idx == k && (bits == 32 || narrow))).then_some(());
            }
            if reg == k {
                return None;
            }
        }
        if pc == g.range.begin_rva {
            return None;
        }
        let mut preds = g.blocks.iter().filter(|b| {
            b.edges.iter().any(|e| {
                e.target_rva == Some(i64::from(pc))
                    && e.resolution == Resolution::Block
                    && e.kind != EdgeKind::Call
            })
        });
        let pred = preds.next()?;
        if preds.next().is_some() {
            return None;
        }
        pc = pred.begin_rva;
        items = &pred.instructions;
    }
    None
}

fn guard_for<'a>(g: &'a cfg::Graph, dispatch: &cfg::Block) -> Option<&'a cfg::Block> {
    let j = &dispatch.instructions.last()?.instruction;
    if j.flow != Flow::Jump
        || j.direct_target().is_some()
        || dispatch.begin_rva == g.range.begin_rva
    {
        return None;
    }
    let mut incoming = g
        .blocks
        .iter()
        .flat_map(|b| b.edges.iter().map(move |e| (b, e)))
        .filter(|(_, e)| e.target_rva == Some(i64::from(dispatch.begin_rva)));
    let (guard, edge) = incoming.next()?;
    let last = guard.instructions.last()?;
    if incoming.next().is_some()
        || edge.from_rva != last.rva
        || edge.resolution != Resolution::Block
        || last.instruction.flow != Flow::Conditional
    {
        return None;
    }
    match (last.instruction.mnemonic, edge.kind) {
        ("ja", EdgeKind::Fallthrough) if guard.end_rva == dispatch.begin_rva => Some(guard),
        ("jbe", EdgeKind::Taken) => Some(guard),
        _ => None,
    }
}

// Optimizers often repeat a narrow comparison after a dominating
// full-width range check. Prove the actual address index independently
// of the narrower key, even if it is a different register.
fn guarded_index(
    g: &cfg::Graph,
    guard: &cfg::Block,
    prior: &[cfg::Located],
    idx: u8,
    limit: u64,
) -> Option<()> {
    if idx == 4 {
        return None;
    }
    let mut pc = guard.begin_rva;
    let mut code = prior;
    for _ in 0..12 {
        for loc in code {
            let i = &loc.instruction;
            if i.modifier.is_some() || !matches!(i.flow, Flow::Next) {
                return None;
            }
            if matches!(i.mnemonic, "cmp" | "test" | "nop" | "bt") {
                continue;
            }
            if !matches!(
                i.mnemonic,
                "mov"
                    | "lea"
                    | "movzx"
                    | "movsx"
                    | "movsxd"
                    | "and"
                    | "or"
                    | "xor"
                    | "add"
                    | "sub"
                    | "shl"
                    | "shr"
            ) || reg_num(*i.operands.first()?) == Some(idx)
            {
                return None;
            }
        }
        if pc == g.range.begin_rva {
            return None;
        }
        let mut incoming = g
            .blocks
            .iter()
            .flat_map(|b| b.edges.iter().map(move |e| (b, e)))
            .filter(|(_, e)| e.target_rva == Some(i64::from(pc)));
        let (pred, e) = incoming.next()?;
        if incoming.next().is_some() || e.resolution != Resolution::Block {
            return None;
        }
        let (last, rest) = pred.instructions.split_last()?;
        if last.rva != e.from_rva || last.instruction.flow != Flow::Conditional {
            return None;
        }
        if matches!(
            (last.instruction.mnemonic, e.kind),
            ("jbe", EdgeKind::Taken) | ("ja", EdgeKind::Fallthrough)
        ) && let Some(cmp) = rest.last()
            && cmp.instruction.mnemonic == "cmp"
            && let [
                reg,
                Immediate {
                    raw,
                    encoded_bits,
                    sign_extended,
                },
            ] = cmp.instruction.operands.as_slice()
            && register(*reg, 64) == Some(idx)
            && *raw <= limit
            && !(*sign_extended && *encoded_bits == 8 && *raw >= 128)
        {
            return Some(());
        }
        pc = pred.begin_rva;
        code = rest;
    }
    None
}

fn pattern(g: &cfg::Graph, dispatch: &cfg::Block) -> Option<(u32, usize)> {
    slice(g, dispatch, true)
}
fn slice(g: &cfg::Graph, dispatch: &cfg::Block, scheduled: bool) -> Option<(u32, usize)> {
    let guard = guard_for(g, dispatch)?;
    let [prior @ .., cmp, _] = guard.instructions.as_slice() else {
        return None;
    };
    if cmp.instruction.mnemonic != "cmp" || cmp.instruction.modifier.is_some() {
        return None;
    }
    let [
        key @ Register { bits, .. },
        Immediate {
            raw,
            encoded_bits,
            sign_extended,
        },
    ] = cmp.instruction.operands.as_slice()
    else {
        return None;
    };
    if !matches!(bits, 8 | 16 | 32 | 64)
        || *raw >= 512
        || (*sign_extended && *encoded_bits == 8 && *raw >= 128)
    {
        return None;
    }
    // GCC schedules fixed stack stores among the table operations. They
    // cannot change a register or the read-only table. Keep them in the
    // actual block for the ordinary memory and frame checks.
    let filtered: Vec<_> = dispatch
        .instructions
        .iter()
        .filter(|item| {
            let i = &item.instruction;
            !(scheduled && cfg::bounds::vector_only(i)
                || i.mnemonic == "mov"
                    && matches!(i.operands.first(), Some(base_mem!("rsp", _, _))))
        })
        .collect();
    let [setup @ .., load, add, jump] = filtered.as_slice() else {
        return None;
    };
    if load.instruction.mnemonic != "movsxd"
        || add.instruction.mnemonic != "add"
        || jump.instruction.mnemonic != "jmp"
        || dispatch
            .instructions
            .iter()
            .any(|i| i.instruction.modifier.is_some())
    {
        return None;
    }
    let [
        out,
        Memory {
            base: Some(base),
            index: Some(index),
            scale: 4,
            displacement: 0,
            address_bits: 64,
            bits: 32,
            segment: None,
        },
    ] = load.instruction.operands.as_slice()
    else {
        return None;
    };
    let base_reg = Register {
        name: base,
        bits: 64,
    };
    let idx = reg_num(Register {
        name: index,
        bits: 64,
    })?;
    let base_num = reg_num(base_reg)?;
    if idx == base_num
        || register(*out, 64)? == base_num
        || !((add.instruction.operands == [*out, base_reg] && jump.instruction.operands == [*out])
            || (add.instruction.operands == [base_reg, *out]
                && jump.instruction.operands == [base_reg]))
    {
        return None;
    }
    // Slice the live base and selector together. Unrelated scheduled
    // definitions stay in the block for the SSA and memory verifiers.
    let mut relevant = Vec::new();
    let (lea, rest) = if scheduled {
        let mut producer = None;
        for &item in setup {
            let i = &item.instruction;
            if i.flow != Flow::Next {
                return None;
            }
            if matches!(i.mnemonic, "cmp" | "test" | "nop") {
                continue;
            }
            let dst = reg_num(*i.operands.first()?)?;
            if dst == base_num {
                if i.mnemonic != "lea" || producer.replace(item).is_some() {
                    return None;
                }
            } else if dst == idx {
                if producer.is_some() && reg_num(*key) == Some(base_num) {
                    return None;
                }
                relevant.push(item);
            } else if dst == 4
                || reg_num(*key) == Some(dst)
                || !matches!(
                    i.mnemonic,
                    "mov"
                        | "movzx"
                        | "movsx"
                        | "movsxd"
                        | "lea"
                        | "add"
                        | "sub"
                        | "and"
                        | "or"
                        | "xor"
                        | "shl"
                        | "shr"
                        | "dec"
                        | "inc"
                )
            {
                return None;
            }
        }
        (
            producer.or_else(|| reaching_lea(g, guard.begin_rva, base_num, true))?,
            relevant.as_slice(),
        )
    } else {
        match setup {
            [lea, rest @ ..] if lea.instruction.mnemonic == "lea" => (*lea, rest),
            [extend, lea] if lea.instruction.mnemonic == "lea" => {
                (*lea, std::slice::from_ref(extend))
            }
            _ => (reaching_lea(g, guard.begin_rva, base_num, false)?, setup),
        }
    };
    if lea.instruction.mnemonic != "lea" {
        return None;
    }
    let [dst, base_mem!("rip", displacement, _)] = lea.instruction.operands.as_slice() else {
        return None;
    };
    if *dst != base_reg {
        return None;
    }
    // An independent fetch may be scheduled between the table LEA
    // and dispatch. It cannot change the base or the bounded index.
    if *bits == 64
        && reg_num(*key) == Some(idx)
        && idx != 4
        && rest.iter().all(|item| {
            let i = &item.instruction;
            matches!(i.mnemonic, "mov" | "movzx" | "movsx" | "movsxd")
                && i.operands
                    .first()
                    .and_then(|&o| reg_num(o))
                    .is_some_and(|r| r != idx && r != base_num && r != 4)
        })
    {
        // The full-width unsigned comparison bounds the address index.
    } else {
        match rest {
            [extend] if reg_num(*key)? != base_num => {
                let [to, from] = extend.instruction.operands.as_slice() else {
                    return None;
                };
                if *from != *key
                    || (!scheduled && register(*to, 32)? != idx)
                    || !matches!(
                        (extend.instruction.mnemonic, *bits, to),
                        ("movzx", 8 | 16, Register { bits: 32 | 64, .. })
                            | ("mov", 32, Register { bits: 32, .. })
                            | ("movsxd", 32, Register { bits: 64, .. })
                    )
                {
                    return None;
                }
            }
            [] => bounded_index(g, guard, prior, *key, idx, scheduled)
                .or_else(|| guarded_index(g, guard, prior, idx, *raw))?,
            _ => return None,
        }
    }
    let rva = lea
        .rva
        .checked_add(u32::from(lea.instruction.len))?
        .checked_add_signed(*displacement)?;
    Some((rva, *raw as usize + 1))
}

pub(crate) fn table(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    dispatch: &cfg::Block,
) -> Option<BTreeSet<u32>> {
    let (rva, count) = pattern(g, dispatch)?;
    let guard = guard_for(g, dispatch)?;
    let targets = a.relative_table(rva, count)?;
    if targets.iter().any(|&dest| {
        dest <= g.range.begin_rva
            || dest >= g.range.end_rva
            || (guard.begin_rva + 1..guard.end_rva).contains(&dest)
            || (dispatch.begin_rva..dispatch.end_rva).contains(&dest)
    }) {
        return None;
    }
    Some(targets)
}

// A scheduled dispatch is evidence for the caller graph and fixed-slot
// SSA. Keep it out of compact layout selection, which moves table arms.
pub(in crate::framed) fn extend_compact(a: &Analyzer<'_>, g: cfg::Graph) -> Result<cfg::Graph> {
    let root = g.range.begin_rva;
    let expanded = extend(a, g);
    if expanded.blocks.iter().any(|b| {
        b.instructions.last().is_some_and(|l| {
            l.instruction.flow == Flow::Jump && l.instruction.direct_target().is_none()
        }) && b
            .edges
            .first()
            .is_some_and(|e| e.resolution == Resolution::Block)
            && slice(&expanded, b, false).is_none()
    }) {
        return a.at(root);
    }
    Ok(expanded)
}

pub(in crate::framed) fn extend(a: &Analyzer<'_>, g: cfg::Graph) -> cfg::Graph {
    extend_from(a, g, &BTreeSet::new())
}

pub(super) fn extend_from(a: &Analyzer<'_>, g: cfg::Graph, extra: &BTreeSet<u32>) -> cfg::Graph {
    if g.origin != cfg::Origin::Runtime || g.unvisited.is_empty() || !g.issues.is_empty() {
        return g;
    }
    let mut current = g;
    // Every iteration rebuilds from the original bytes and rechecks
    // every previously discovered table with the newly visible edges.
    for _ in 0..8 {
        let before = current.blocks.len();
        current = expand_once(a, current, extra);
        if current.blocks.len() <= before || current.unvisited.is_empty() {
            break;
        }
    }
    current
}

fn expand_once(a: &Analyzer<'_>, g: cfg::Graph, extra: &BTreeSet<u32>) -> cfg::Graph {
    let mut tables = BTreeMap::new();
    for pair in g.blocks.windows(2) {
        if let Some(targets) = table(a, &g, &pair[1]) {
            tables.insert(pair[1].begin_rva, targets);
        }
    }
    if tables.is_empty() || tables.len() > 64 {
        return g;
    }
    let targets = tables
        .values()
        .flatten()
        .chain(extra)
        .copied()
        .collect::<BTreeSet<_>>();
    let Ok(mut expanded) = a.at_with_local_targets(g.range.begin_rva, &targets) else {
        return g;
    };
    if !expanded.issues.is_empty()
        || targets.iter().any(|dest| {
            expanded
                .blocks
                .binary_search_by_key(dest, |b| b.begin_rva)
                .is_err()
        })
    {
        return g;
    }
    for (&at, targets) in &tables {
        let Ok(index) = expanded.blocks.binary_search_by_key(&at, |b| b.begin_rva) else {
            return g;
        };
        // Recheck after restoring all case edges. Before that, newly decoded
        // arms lack predecessors and cannot prove a hoisted table base.
        if index == 0 {
            return g;
        }
        let b = &mut expanded.blocks[index];
        let [edge] = b.edges.as_slice() else { return g };
        if edge.kind != EdgeKind::Jump || edge.resolution != Resolution::Indirect {
            return g;
        }
        let from_rva = edge.from_rva;
        b.edges = targets
            .iter()
            .map(|&dest| cfg::Edge {
                from_rva,
                kind: EdgeKind::Jump,
                target_rva: Some(i64::from(dest)),
                resolution: Resolution::Block,
                target_owner_rva: None,
                slot_rva: None,
            })
            .collect();
    }
    // Newly exposed case edges must not bypass the bounds check,
    // including via the dispatch block of another table.
    for pair in expanded.blocks.windows(2) {
        if let Some(want) = tables.get(&pair[1].begin_rva)
            && table(a, &expanded, &pair[1]).as_ref() != Some(want)
        {
            return g;
        }
    }
    expanded
}

/// Link obligations for a read-only table. Each signed dword is relative
/// to the table base, not the address of its own slot.
#[derive(Debug, Serialize)]
pub struct SwitchTable {
    pub site_rva: u32,
    pub table_rva: u32,
    pub targets: Vec<u32>,
    pub block_offsets: Vec<u32>,
}

impl SwitchTable {
    pub fn encode(&self, code_rva: u32, table_rva: u32) -> Result<Vec<u8>> {
        let mut words = Vec::with_capacity(self.block_offsets.len() * 4);
        for &offset in &self.block_offsets {
            let dest = code_rva
                .checked_add(offset)
                .context("switch target overflow")?;
            words.extend(i32::try_from(i64::from(dest) - i64::from(table_rva))?.to_le_bytes());
        }
        Ok(words)
    }
}

pub(in crate::framed) fn validate(
    a: &Analyzer<'_>,
    old: &cfg::Graph,
    new: &mut cfg::Graph,
    f: &Fragment,
) -> Result<Vec<SwitchTable>> {
    let mut result = vec![];
    let mut dispatches = vec![];
    for (index, src) in old.blocks.iter().enumerate() {
        let jump = src.instructions.last().context("empty source block")?;
        if jump.instruction.flow != Flow::Jump
            || jump.instruction.direct_target().is_some()
            || src
                .edges
                .first()
                .is_none_or(|e| e.resolution != Resolution::Block)
        {
            continue;
        }
        ensure!(index > 0, "unguarded dispatch");
        let (table_rva, count) = pattern(old, src).context("lost switch guard")?;
        let targets = a
            .relative_slots(table_rva, count)
            .context("lost switch table")?;
        let block_offsets = targets
            .iter()
            .map(|at| f.blocks.get(at).copied().context("unmapped switch arm"))
            .collect::<Result<Vec<_>>>()?;
        let record = SwitchTable {
            site_rva: jump.rva,
            table_rva,
            targets,
            block_offsets,
        };
        let bytes = record.encode(f.entry_rva, table_rva)?;
        let dst = &mut new.blocks[index];
        let out = dst.instructions.last().context("empty emitted dispatch")?;
        ensure!(
            out.instruction.flow == Flow::Jump
                && out.instruction.operands == jump.instruction.operands
                && out.instruction.modifier.is_none(),
            "changed dispatch jump"
        );
        let mut leaders = BTreeSet::new();
        for (word, at) in bytes.as_chunks::<4>().0.iter().zip(&record.targets) {
            let pc = table_rva
                .checked_add_signed(i32::from_le_bytes(*word))
                .context("invalid switch delta")?;
            ensure!(
                pc == f.entry_rva + f.blocks[at],
                "changed switch destination"
            );
            leaders.insert(pc);
        }
        dst.edges = leaders
            .into_iter()
            .map(|pc| cfg::Edge {
                from_rva: out.rva,
                kind: EdgeKind::Jump,
                target_rva: Some(i64::from(pc)),
                resolution: Resolution::Block,
                target_owner_rva: None,
                slot_rva: None,
            })
            .collect();
        dispatches.push(index);
        result.push(record);
    }
    for (index, t) in dispatches.into_iter().zip(&result) {
        ensure!(
            pattern(new, &new.blocks[index]) == Some((t.table_rva, t.targets.len())),
            "changed switch proof"
        );
    }
    Ok(result)
}
