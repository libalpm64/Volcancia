//! Explicit, bit-sensitive uses of post-call state along the next straight
//! line. Never infer argument use from a calling convention or follow a
//! dynamic target. A use is structural and need not determine the outcome.
use super::*;
use crate::x64::{Decoded, Flow, Operand, integer_view};

#[derive(Debug, Serialize)]
pub(super) struct Read {
    pub location: Location,
    pub mask: u64,
    pub at: u32,
    pub instruction: String,
    pub role: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub branch: Option<Branch>,
}

#[derive(Debug, Serialize)]
pub(super) struct Branch {
    pub target: i64,
    pub fallthrough: u32,
    pub taken_if_set: bool,
}

#[derive(Debug, Serialize)]
pub(super) struct Call {
    pub site: u32,
    pub continuation: u32,
    #[serde(skip)]
    pub predicate: Option<predicates::Predicate>,
    #[serde(skip)]
    pub selections: Vec<predicates::Selection>,
    pub entry: Option<u32>,
    pub resolution: cfg::Resolution,
    pub import: Option<String>,
    pub reads: Vec<Read>,
    pub stop: String,
}

const WINDOW: usize = 48;

#[derive(Default)]
struct Window {
    // Bits still from this call, before the next instruction.
    live: BTreeMap<Location, u64>,
    reads: BTreeMap<Location, Read>,
    selections: Vec<predicates::Selection>,
}

impl Window {
    fn instruction(&mut self, at: u32, ins: &Decoded) -> Result<()> {
        let p = lift::pattern(at, ins, false)?;
        if ins.mnemonic.starts_with("cmov")
            && let Some(s) = predicates::Selection::capture(at, ins, &p, &self.live)
        {
            self.selections.push(s);
        }
        let mut record = |loc: Location, mask: u64, role| {
            if loc == Location::Rsp
                || !(Location::GPRS.contains(&loc) || Location::FLAGS.contains(&loc))
            {
                return;
            }
            let mask = mask & self.live.get(&loc).copied().unwrap_or(loc.ty().mask());
            if mask != 0 {
                self.reads
                    .entry(loc)
                    .and_modify(|r| {
                        if r.at == at {
                            r.mask |= mask;
                        }
                    })
                    .or_insert_with(|| {
                        // Require a single flag, optionally inverted. For compound
                        // predicates the individual reads are necessary evidence only.
                        let branch = (|| {
                            let condition = p.predicate?;
                            let param = *p.params.get(&loc)?;
                            let direct = condition == param;
                            if !direct
                                && !p.definitions.iter().any(|d| {
                                    d.value == condition && d.op == Op::Not { source: param }
                                })
                            {
                                return None;
                            }
                            Some(Branch {
                                target: ins.direct_target()?,
                                fallthrough: at.checked_add(ins.len.into())?,
                                taken_if_set: direct,
                            })
                        })();
                        Read {
                            location: loc,
                            mask,
                            at,
                            instruction: ins.to_string(),
                            role,
                            branch,
                        }
                    });
            }
        };
        if matches!(ins.flow, Flow::Call | Flow::Jump)
            && let [Operand::Register { name, bits }] = ins.operands.as_slice()
            && let Some((i, _)) = integer_view(name, *bits)
        {
            record(Location::GPRS[i], u64::MAX, "transfer_target");
        }
        // Project only the written lanes of partial-register updates.
        // The untouched high lanes in Insert are not reads of the operand.
        let mut info = HashMap::new();
        for (&loc, &v) in &p.params {
            info.insert(v, (loc.ty(), Bits::default()));
        }
        let mut defs = HashMap::new();
        for d in &p.definitions {
            let bits = if let Op::Constant { bits } = d.op {
                Bits {
                    known: d.ty.mask(),
                    value: bits,
                }
            } else {
                Bits::default()
            };
            info.insert(d.value, (d.ty, bits));
            defs.insert(d.value, d.op);
        }
        let mut project = |v: Value, mask, role| {
            let mut queue = vec![(v, mask)];
            let mut seen = HashMap::<Value, u64>::new();
            while let Some((v, m)) = queue.pop() {
                let was = seen.entry(v).or_default();
                let fresh = m & !*was;
                if fresh == 0 {
                    continue;
                }
                *was |= fresh;
                if let Some(&op) = defs.get(&v) {
                    flow::demand::inputs(op, fresh, |id| info[&id], |id, b| queue.push((id, b)));
                } else if let Some((&loc, _)) = p.params.iter().find(|&(_, id)| *id == v) {
                    record(loc, fresh, role);
                }
            }
        };
        if let Some(v) = p.predicate {
            project(v, 1, "branch");
        }
        if let Some(v) = p.address {
            project(v, u64::MAX, "transfer_address");
        }
        for d in &p.definitions {
            if let Op::Load { address, .. } | Op::Store { address, .. } = d.op {
                project(address, u64::MAX, "memory_address");
            }
            if let Op::Store { source, .. } = d.op {
                project(source, d.ty.mask(), "store");
            }
        }
        let mut written = Vec::new();
        for (&loc, &v) in &p.results {
            let mask = match defs.get(&v) {
                Some(&Op::Insert { base, part, offset }) if p.params.get(&loc) == Some(&base) => {
                    info[&part].0.mask() << offset
                }
                _ => loc.ty().mask(),
            };
            project(v, mask, "data");
            written.push((loc, mask));
        }
        for (loc, mask) in written {
            *self.live.entry(loc).or_insert(loc.ty().mask()) &= !mask;
        }
        Ok(())
    }
}

pub(super) fn calls(a: &Analyzer<'_>, g: &Graph) -> Vec<Call> {
    let instructions: HashMap<_, _> = g.instructions().map(|i| (i.rva, &i.instruction)).collect();
    g.edges()
        .filter(|e| e.kind == cfg::EdgeKind::Call)
        .map(|e| {
            let mut window = Window::default();
            let continuation = e.from_rva + u32::from(instructions[&e.from_rva].len);
            let mut at = continuation;
            let mut stop = "window_limit".to_string();
            let mut extra = None;
            let mut end = g.range.end_rva;
            let mut sequence = Vec::new();
            let mut predicate = None;
            for _ in 0..WINDOW {
                // Chained runtime ranges can split a straight line multiple
                // times. Require an actual decoded boundary at each byte.
                if at == end && !instructions.contains_key(&at) {
                    extra = a.at(at).ok().filter(|n| n.range.begin_rva == at);
                    if let Some(next) = &extra {
                        end = next.range.end_rva;
                    }
                }
                let lookup = |at| {
                    instructions.get(&at).copied().or_else(|| {
                        extra
                            .as_ref()?
                            .instructions()
                            .find(|i| i.rva == at)
                            .map(|i| &i.instruction)
                    })
                };
                let Some(ins) = lookup(at) else {
                    stop = "no_decoded_continuation".into();
                    break;
                };
                if let Err(err) = window.instruction(at, ins) {
                    stop = format!("unsupported at {at:#x} ({err})");
                    break;
                }
                if ins.flow != Flow::Next {
                    if ins.flow == Flow::Conditional {
                        predicate = predicates::build(&sequence, at, ins, None);
                    } else if ins.flow == Flow::Call
                        && !sequence.is_empty()
                        && sequence.len() + 2 <= WINDOW
                        && let Some(next) = at.checked_add(ins.len.into())
                        && let Some(branch) = lookup(next).filter(|i| i.flow == Flow::Conditional)
                        && let Some(ret) = predicates::bare_return(a, ins)
                    {
                        predicate = predicates::build(&sequence, next, branch, Some((at, ret)));
                    }
                    stop = format!("{} at {at:#x}", ins.mnemonic);
                    break;
                }
                sequence.push((at, ins.clone()));
                let Some(next) = at.checked_add(u32::from(ins.len)) else {
                    stop = "address_limit".into();
                    break;
                };
                at = next;
            }
            let mut reads: Vec<_> = window.reads.into_values().collect();
            reads.sort_by_key(|r| (r.at, r.location));
            Call {
                site: e.from_rva,
                continuation,
                predicate,
                selections: window.selections,
                entry: e.target_rva.and_then(|t| u32::try_from(t).ok()),
                resolution: e.resolution,
                import: e.slot_rva.and_then(|slot| a.imports().get(&slot).cloned()),
                reads,
                stop,
            }
        })
        .collect()
}
