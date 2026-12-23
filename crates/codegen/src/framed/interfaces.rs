//! Indirect Win64 call evidence. A register write is not a parameter declaration.
//! These facts cannot authorize stack preservation or resolve a runtime target.
use super::*;
use Operand::{Memory, Register};

const ARGS: [usize; 4] = [1, 2, 8, 9];
const NAMES: [&str; 4] = ["rcx", "rdx", "r8", "r9"];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Origin {
    Entry(u8),
    Definition(u32),
    BlockInput { block: u32, register: u8 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Load {
    pub site: u32,
    pub base: Origin,
    pub offset: i32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Setup {
    pub site: u32,
    pub register: &'static str,
    pub bits: u16,
    pub immediate: Option<u64>,
}

#[derive(Debug, Serialize)]
pub struct Argument {
    pub location: &'static str,
    pub setup: Option<Setup>,
    pub alternatives: Vec<Setup>,
    pub origin: Option<Origin>,
    pub load: Option<Load>,
    pub same_table_offset: Option<i32>,
}

#[derive(Debug, Serialize)]
pub struct Signature {
    pub site: u32,
    pub operand: String,
    pub table_load: Option<Load>,
    pub slot: Option<Load>,
    pub receiver: Option<&'static str>,
    pub arguments: [Argument; 4],
    /// No maximum can be inferred from missing outgoing stores.
    pub stack_argument_bound: Option<u32>,
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Fact {
    origin: Option<Origin>,
    load: Option<Load>,
    parent: Option<Load>,
    writes: [Option<Setup>; 4],
}
type State = [Fact; 16];

fn join(old: &mut State, other: &State) -> bool {
    let before = *old;
    for (a, b) in old.iter_mut().zip(other) {
        if a.origin != b.origin {
            a.origin = None
        }
        if a.load != b.load {
            a.load = None;
            a.parent = None
        }
        if a.parent != b.parent {
            a.parent = None
        }
        if a.writes != b.writes {
            // Retain a bounded union only when every path supplied a write.
            if a.writes[0].is_none() || b.writes[0].is_none() {
                a.writes = [None; 4];
                continue;
            }
            for w in b.writes.into_iter().flatten() {
                if a.writes.contains(&Some(w)) {
                    continue;
                }
                let Some(slot) = a.writes.iter_mut().find(|s| s.is_none()) else {
                    a.writes = [None; 4];
                    break;
                };
                *slot = Some(w)
            }
            a.writes
                .sort_by_key(|w| w.map_or(u64::MAX, |s| u64::from(s.site)));
        }
    }
    before != *old
}

fn field(state: &State, pc: u32, op: Operand) -> Option<(Load, Option<Load>)> {
    let Memory {
        base: Some(base),
        index: None,
        address_bits: 64,
        segment: None,
        bits: 64,
        displacement,
        ..
    } = op
    else {
        return None;
    };
    let (r, _) = integer_view(base, 64)?;
    let v = state[r];
    Some((
        Load {
            base: v.origin?,
            offset: displacement,
            site: pc,
        },
        v.load,
    ))
}

fn describe(state: &State, loc: &cfg::Located) -> Signature {
    let slot_info = match loc.instruction.operands.as_slice() {
        [op @ Register { bits: 64, .. }] => reg_num(*op).and_then(|r| {
            let t = state[r as usize];
            Some((t.load?, t.parent))
        }),
        [op] => field(state, loc.rva, *op),
        _ => None,
    };
    let (slot, table_load) = slot_info.map_or((None, None), |(s, t)| (Some(s), t));
    let arguments = std::array::from_fn(|n| {
        let v = state[ARGS[n]];
        let multiple = v.writes[1].is_some();
        Argument {
            location: NAMES[n],
            setup: if multiple { None } else { v.writes[0] },
            alternatives: if multiple {
                v.writes.into_iter().flatten().collect()
            } else {
                vec![]
            },
            origin: v.origin,
            load: v.load,
            same_table_offset: v
                .load
                .zip(slot)
                .filter(|(l, s)| l.base == s.base)
                .map(|(l, _)| l.offset),
        }
    });
    let receiver = table_load.and_then(|table| {
        let mut aliases = arguments.iter().filter(|a| a.origin == Some(table.base));
        let first = aliases.next()?;
        aliases.next().is_none().then_some(first.location)
    });
    Signature {
        site: loc.rva,
        operand: loc.instruction.to_string(),
        table_load,
        slot,
        receiver,
        arguments,
        stack_argument_bound: None,
    }
}

fn transfer(state: &mut State, loc: &cfg::Located) {
    let i = &loc.instruction;
    if i.flow == Flow::Call {
        for r in [0, 1, 2, 8, 9, 10, 11] {
            state[r] = Fact::default()
        }
        return;
    }
    if matches!(i.flow, Flow::Jump | Flow::Return)
        || (i.flow == Flow::Conditional && i.mnemonic.starts_with('j'))
    {
        return;
    }
    if matches!(
        i.mnemonic,
        "cmp" | "test" | "bt" | "nop" | "endbr64" | "push"
    ) || slots::identity_barrier(i)
    {
        if i.mnemonic == "push" {
            state[4] = Fact::default()
        }
        return;
    }
    if i.modifier.is_none()
        && (matches!(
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
                | "inc"
                | "dec"
                | "neg"
                | "not"
                | "shr"
                | "sar"
                | "shl"
                | "rol"
                | "ror"
        ) || i.mnemonic.starts_with("set"))
    {
        let Some(&dst @ Register { name, bits }) = i.operands.first() else {
            return;
        };
        let Some(r) = reg_num(dst) else { return };
        let src = i.operands.get(1).copied();
        let mut v = Fact {
            origin: Some(Origin::Definition(loc.rva)),
            ..Fact::default()
        };
        if i.mnemonic == "mov"
            && bits == 64
            && let Some(op) = src
        {
            if let Some(n) = reg_num(op) {
                v = state[n as usize]
            } else if let Some((load, parent)) = field(state, loc.rva, op) {
                v.load = Some(load);
                v.parent = parent;
            }
        }
        v.writes = [None; 4];
        v.writes[0] = Some(Setup {
            site: loc.rva,
            register: name,
            bits,
            immediate: match src {
                Some(Operand::Immediate { raw, .. }) if i.mnemonic == "mov" => Some(raw),
                _ => None,
            },
        });
        state[r as usize] = v;
        return;
    }
    // Use SSA dependencies for instructions with implicit outputs. Unsupported
    // operations end provenance, including potentially partial register writes.
    if let Ok(p) = ir::lowering::pattern(loc.rva, i, false) {
        for (r, l) in ir::Location::GPRS.iter().enumerate() {
            if p.results.contains_key(l) {
                state[r] = Fact::default()
            }
        }
    } else {
        *state = State::default()
    }
}

fn block_input(state: &mut State, pc: u32) {
    for (r, v) in state.iter_mut().enumerate() {
        if v.origin.is_none() {
            v.origin = Some(Origin::BlockInput {
                block: pc,
                register: r as u8,
            });
        }
    }
}

/// Recover observed integer call setup for reachable indirect calls.
/// Report only after convergence so earlier predecessor guesses cannot leak.
pub fn recover(graph: &cfg::Graph) -> Result<Vec<Signature>> {
    ensure!(graph.issues.is_empty(), "incomplete graph");
    let mut initial = State::default();
    for (r, v) in initial.iter_mut().enumerate() {
        v.origin = Some(Origin::Entry(r as u8))
    }
    let mut work = Worklist::new(graph.range.begin_rva, initial, join).coalesced();
    let mut budget = cfg::MAX_INSTRUCTIONS.saturating_mul(4);
    let mut calls = BTreeMap::new();
    while let Some(pc) = work.pop() {
        let b = &graph.blocks[graph
            .blocks
            .binary_search_by_key(&pc, |b| b.begin_rva)
            .ok()
            .context("unknown interface block")?];
        budget = budget
            .checked_sub(1 + b.instructions.len())
            .context("interface analysis limit")?;
        let mut state = work.state(pc);
        block_input(&mut state, pc);
        for loc in &b.instructions {
            if loc.instruction.flow == Flow::Call && loc.instruction.direct_target().is_none() {
                calls.insert(loc.rva, describe(&state, loc));
            }
            transfer(&mut state, loc);
        }
        for e in &b.edges {
            if e.kind == cfg::EdgeKind::Call || e.resolution != cfg::Resolution::Block {
                continue;
            }
            let next = u32::try_from(e.target_rva.context("missing successor")?)?;
            // Static PCs may execute again. Never use a previous iteration's
            // definition as an identity for the next dynamic value.
            let mut incoming = state;
            if next <= pc {
                for v in &mut incoming {
                    if !matches!(v.origin, Some(Origin::Entry(_))) {
                        // A PC is still a possible setup site, never an equality proof.
                        *v = Fact {
                            writes: v.writes,
                            ..Fact::default()
                        }
                    }
                }
            }
            work.send(next, &incoming);
        }
    }
    Ok(calls.into_values().collect())
}
#[cfg(test)]
include!("../../../../tests/unit/codegen/framed_interfaces.rs");
