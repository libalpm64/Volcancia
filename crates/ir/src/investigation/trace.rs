//! Instruction-point queries separate value dependencies from the conditions
//! for reaching the instruction. Keep addresses and reaching writers as
//! evidence even when a byte has no bearing on the requested bits.
use super::*;

#[derive(Default, Clone, Copy)]
pub(super) struct Need {
    pub value: u64,
    pub guard: u64,
}

impl Need {
    pub fn relevant(self, item: &Item<'_>) -> Self {
        if item.bytes.is_empty() {
            return self;
        }
        // The diagnostic on a partially resolved load concerns the missing
        // bytes only. Writers of the other bytes have their own diagnostics.
        let missing = item.bytes.iter().enumerate().fold(0, |acc, (i, lane)| {
            if lane.is_none() {
                acc | (0xffu64 << (8 * i))
            } else {
                acc
            }
        });
        Self {
            value: self.value & missing,
            guard: self.guard & missing,
        }
    }
}

fn mask(bits: u8) -> u64 {
    u64::MAX >> (64 - bits)
}

/// The items are in definition order for one acyclic occurrence, even if
/// their function-wide SSA numbers or instruction addresses run backwards.
pub(super) fn demand(
    root: Root,
    guards: &[Value],
    items: &mut [Item<'_>],
    ids: &HashMap<Value, usize>,
    facts: &mut flow::PathFacts,
) -> Vec<Need> {
    let mut needed = vec![Need::default(); items.len()];
    needed[ids[&root.value]].value = mask(root.bits) << root.offset;
    for g in guards {
        let i = ids[g];
        needed[i].guard = mask(items[i].bits);
    }
    for i in (0..items.len()).rev() {
        let need = needed[i];
        if need.value | need.guard == 0 {
            continue;
        }
        let item = &mut items[i];
        // A partial register write can hide a very large producer of the
        // untouched bits. Drop a side only when neither the value nor any
        // guard needs it. The original IR and all memory effects remain.
        if let Source::Def(d) = item.source
            && let Op::Insert { base, part, offset } = d.op
        {
            let inserted = facts.operand(part).0.mask() << offset;
            let requested = need.value | need.guard;
            if requested & inserted == 0 {
                item.deps = vec![base];
            } else if requested & !inserted == 0 {
                item.deps = vec![part];
            }
        }
        if let Source::Def(d) = item.source
            && let Op::Select { condition, yes, no } = d.op
            && let Some(bit) = facts.choice(d.value, condition)
        {
            item.deps = vec![condition, if bit { yes } else { no }];
        }
        for (selected, control) in [(need.value, false), (need.guard, true)] {
            if selected == 0 {
                continue;
            }
            let mut visit = |v: Value, bits: u64| {
                let Some(&j) = ids.get(&v) else { return };
                debug_assert!(j < i);
                let bits = bits & facts.operand(v).0.mask();
                if control {
                    needed[j].guard |= bits;
                } else {
                    needed[j].value |= bits;
                }
            };
            match item.source {
                Source::Param(_, Some(v)) => visit(v, selected),
                Source::Param(_, None) => {}
                Source::Call(loc, s) => {
                    if let Some(v) = s.results[&loc].from_input {
                        visit(v, selected);
                    } else {
                        for &v in &item.deps {
                            visit(v, u64::MAX);
                        }
                    }
                }
                Source::Def(d) => match d.op {
                    Op::Load { address, .. } => {
                        for (byte, writer) in item.bytes.iter().enumerate() {
                            let part = (selected >> (byte * 8)) & 255;
                            if part == 0 {
                                continue;
                            }
                            if let Some((v, offset)) = writer {
                                visit(*v, part << (offset * 8));
                            } else {
                                visit(address, u64::MAX);
                            }
                        }
                    }
                    Op::Select { condition, .. } if item.deps.len() == 2 => {
                        visit(condition, 1);
                        visit(item.deps[1], selected);
                    }
                    _ => flow::demand::inputs(
                        d.op,
                        selected,
                        |v| facts.operand(v),
                        |v, m| {
                            if item.deps.contains(&v) {
                                visit(v, m);
                            }
                        },
                    ),
                },
            }
        }
    }
    needed
}

// Follow only proven copies of the complete requested view. Mixed segments
// stop here but retain all of their individual byte sources in the graph.
pub(super) fn producer(root: Root, items: &[Item<'_>], ids: &HashMap<Value, usize>) -> (Value, u8) {
    let (mut v, mut first) = (root.value, root.offset);
    loop {
        let item = &items[ids[&v]];
        let end = first + root.bits;
        let width = |id| items[ids[&id]].bits;
        let next = match item.source {
            Source::Param(_, parent) => parent.map(|p| (p, first)),
            Source::Call(loc, s) => s.results[&loc]
                .from_input
                .filter(|p| ids.contains_key(p))
                .map(|p| (p, first)),
            Source::Def(d) => match d.op {
                Op::Store { source, .. } => Some((source, first)),
                Op::Load { .. } => {
                    let bytes = &item.bytes[usize::from(first / 8)..usize::from(end.div_ceil(8))];
                    memory_flow::contiguous(bytes)
                        .map(|(store, offset)| (store, offset + first % 8))
                }
                Op::Insert { base, part, offset } => {
                    let top = offset + width(part);
                    if first >= offset && end <= top {
                        Some((part, first - offset))
                    } else if end <= offset || first >= top {
                        Some((base, first))
                    } else {
                        None
                    }
                }
                Op::Extend { source, .. } if end <= width(source) => Some((source, first)),
                Op::Extract { source, offset } => Some((source, first + offset)),
                Op::Select { .. } if item.deps.len() == 2 => Some((item.deps[1], first)),
                _ => None,
            },
        };
        let Some((parent, offset)) = next else { break };
        debug_assert!(ids[&parent] < ids[&v]);
        v = parent;
        first = offset;
    }
    (v, first)
}

#[derive(Serialize)]
pub(super) struct Lineage {
    pub producer: String,
    pub producer_rva: Option<String>,
    pub producer_offset: u8,
    pub value_nodes: usize,
    pub guard_nodes: usize,
    pub value_blockers: Vec<String>,
    pub guard_blockers: Vec<String>,
    pub inputs: Vec<Json>,
    pub transfers: Vec<Json>,
}

pub(super) fn lineage(
    origin: (&Item<'_>, u8),
    items: &[Item<'_>],
    ids: &HashMap<Value, usize>,
    needed: &[Need],
    positions: &HashMap<u32, usize>,
    ev: &Evidence,
) -> Lineage {
    let (source, offset) = origin;
    let mut out = Lineage {
        producer: source.id.clone(),
        producer_rva: (!matches!(source.source, Source::Param(_, None))).then(|| addr(source.at)),
        producer_offset: offset,
        value_nodes: 0,
        guard_nodes: 0,
        value_blockers: vec![],
        guard_blockers: vec![],
        inputs: vec![],
        transfers: vec![],
    };
    for (item, need) in items.iter().zip(needed) {
        out.guard_nodes += usize::from(need.guard != 0);
        if need.value == 0 {
            continue;
        }
        out.value_nodes += 1;
        if let Source::Param(location, None) = item.source {
            out.inputs.push(
                json!({"id":item.id,"location":location,"bits":format!("{:#x}",need.value),
                "kind":if item.barrier.is_some(){"boundary"}else{"entry"}}),
            );
        }
        if item.bytes.is_empty() {
            continue;
        }
        let mut sources = BTreeMap::<Value, u64>::new();
        for (i, lane) in item.bytes.iter().enumerate() {
            let bits = need.value & (255 << (8 * i));
            if bits != 0
                && let Some((v, _)) = lane
            {
                *sources.entry(*v).or_default() |= bits;
            }
        }
        for (v, bits) in sources {
            let prior = &items[ids[&v]];
            let gap = positions[&item.at].saturating_sub(positions[&prior.at] + 1);
            out.transfers.push(json!({"store":prior.id,"load":item.id,
                "store_rva":addr(prior.at),"load_rva":addr(item.at),"load_bits":format!("{bits:#x}"),
                "store_entry_rsp_offset":ev.slots.get(&v),"instructions_between":gap}));
        }
    }
    out.transfers
        .sort_by_key(|x| std::cmp::Reverse(x["instructions_between"].as_u64()));
    out
}
