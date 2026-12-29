use super::*;
use Operand::*;
use anyhow::bail;
use volcanica_core::cfg;
use volcanica_ir::{Bindings, Block, Definition, Value};

pub(super) struct Tile {
    pub code: Selected,
    pub inputs: Bindings,
    pub outputs: Bindings,
}

struct Match {
    reads: Bindings,
    writes: Bindings,
    predicate: Option<Value>,
    address: Option<Value>,
}

// A folded literal no longer contains the zero-extension node. Bind only
// complete, effect-free groups, including every output flag of XOR.
fn folded(at: u32, i: &Decoded, defs: &[Definition]) -> Option<Match> {
    use Location::*;
    use volcanica_ir::Type::{I1, I64};
    let [Register { name, bits: 32 }, src] = i.operands.as_slice() else {
        return None;
    };
    if i.modifier.is_some() || defs.iter().any(|d| d.rva != at) {
        return None;
    }
    let dst = Location::GPRS[volcanica_x64::integer_view(name, 32)?.0];
    let find = |ty, op| {
        defs.iter()
            .find(|d| d.ty == ty && d.op == op)
            .map(|d| d.value)
    };
    let writes = match (i.mnemonic, src, defs.len()) {
        (
            "mov",
            Immediate {
                raw,
                encoded_bits: 32,
                ..
            },
            1,
        ) => Bindings::from([(dst, find(I64, Op::Constant { bits: *raw })?)]),
        ("xor", rhs, 4) if *rhs == i.operands[0] => {
            let one = find(I1, Op::Constant { bits: 1 })?;
            let zero = find(I1, Op::Constant { bits: 0 })?;
            Bindings::from([
                (dst, find(I64, Op::Constant { bits: 0 })?),
                (Cf, zero),
                (Pf, one),
                (Af, find(I1, Op::Undefined)?),
                (Zf, one),
                (Sf, zero),
                (Of, zero),
            ])
        }
        _ => return None,
    };
    Some(Match {
        reads: Bindings::new(),
        writes,
        predicate: None,
        address: None,
    })
}

// A folded POP reuses the previous 8 literal. Keep the physical load,
// and accept a forwarded output only for an exact stack save with no
// intervening write to that slot. Only positive constant displacements
// from the same base prove disjointness here.
fn saved_frame(prior: &[Definition], sp: Value) -> Option<Value> {
    use volcanica_ir::{Binary, Type};
    for d in prior.iter().rev() {
        match d.op {
            Op::Store {
                range: volcanica_ir::RangeTag::Atomic(_),
                ..
            }
            | Op::Load {
                range: volcanica_ir::RangeTag::Atomic(_),
                ..
            } => return None,
            Op::Store {
                address,
                source,
                range: volcanica_ir::RangeTag::ProgramVisible,
                ..
            } if address == sp && d.ty == Type::I64 => return Some(source),
            Op::Store { address, .. } => {
                let Op::Binary {
                    kind: Binary::Add,
                    lhs,
                    rhs,
                } = prior.iter().find(|d| d.value == address)?.op
                else {
                    return None;
                };
                let offset = if lhs == sp {
                    rhs
                } else if rhs == sp {
                    lhs
                } else {
                    return None;
                };
                let Op::Constant {
                    bits: 8..=0x7fff_ffff,
                } = prior
                    .iter()
                    .find(|d| d.value == offset && d.ty == Type::I64)?
                    .op
                else {
                    return None;
                };
            }
            Op::LFence => return None,
            _ => {}
        }
    }
    None
}

fn frame_pop(
    at: u32,
    i: &Decoded,
    defs: &[Definition],
    prior: &[Definition],
    state: &Bindings,
    exit: &Exit,
) -> Option<Match> {
    use volcanica_ir::{Binary, Type};
    let [
        Register {
            name: "rbp",
            bits: 64,
        },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    let outputs = match exit {
        Exit::Return { outputs } => outputs,
        Exit::UnknownTarget { site }
            if matches!(
                site.frontier.transfer,
                volcanica_ir::Transfer::DirectJump | volcanica_ir::Transfer::IndirectJump
            ) =>
        {
            &site.inputs
        }
        _ => return None,
    };
    let [load, add] = defs else { return None };
    if i.mnemonic != "pop"
        || i.modifier.is_some()
        || defs.iter().any(|d| d.ty != Type::I64 || d.rva != at)
    {
        return None;
    }
    let sp = *state.get(&Location::Rsp)?;
    let Op::Load {
        address,
        alignment: 1,
        forwarded_from: None,
        range: volcanica_ir::RangeTag::ProgramVisible,
    } = load.op
    else {
        return None;
    };
    if address != sp {
        return None;
    }
    let Op::Binary {
        kind: Binary::Add,
        lhs,
        rhs,
    } = add.op
    else {
        return None;
    };
    let lit = if lhs == sp {
        rhs
    } else if rhs == sp {
        lhs
    } else {
        return None;
    };
    if !prior
        .iter()
        .any(|d| d.value == lit && d.ty == Type::I64 && d.op == Op::Constant { bits: 8 })
    {
        return None;
    }
    let rbp = *outputs.get(&Location::Rbp)?;
    if rbp != load.value && Some(rbp) != saved_frame(prior, sp) {
        return None;
    }
    Some(Match {
        reads: Bindings::from([(Location::Rsp, sp)]),
        writes: Bindings::from([(Location::Rbp, rbp), (Location::Rsp, add.value)]),
        predicate: None,
        address: None,
    })
}

// Bind a multi-result hardware pattern against the actual SSA DAG. This
// includes flag formulas, partial-register merges and ordered effects. Values
// local to the pattern have no live range at a machine boundary.
fn unify(
    at: u32,
    i: &Decoded,
    defs: &[Definition],
    state: &Bindings,
    inverse: bool,
    demand: Option<lowering::FlagDemand>,
) -> Result<Match> {
    if let Some(m) = folded(at, i, defs) {
        return Ok(m);
    }
    let pat = lowering::pattern_with_flags(at, i, inverse, demand)?;
    ensure!(
        pat.definitions.len() == defs.len(),
        "instruction does not cover the definition group"
    );
    let mut ids = vec![None; pat.params.len() + defs.len()];
    let mut reads = Bindings::new();
    for (&loc, &p) in &pat.params {
        let id = *state
            .get(&loc)
            .with_context(|| format!("unbound input {loc}"))?;
        ids[p.0 as usize] = Some(id);
        reads.insert(loc, id);
    }
    for (d, want) in pat.definitions.iter().zip(defs) {
        let mut op = d.op;
        op.operands(|id| *id = ids[id.0 as usize].expect("pattern definitions are ordered"));
        ensure!(
            d.ty == want.ty && op == want.op && at == want.rva,
            "uncovered SSA {} at {at:#x}: {op:?} vs {:?}",
            want.value,
            want.op
        );
        ids[d.value.0 as usize] = Some(want.value);
    }
    let rename = |id: Value| ids[id.0 as usize].unwrap();
    let writes = pat
        .results
        .iter()
        .map(|(&loc, &v)| (loc, rename(v)))
        .collect();
    Ok(Match {
        reads,
        writes,
        predicate: pat.predicate.map(rename),
        address: pat.address.map(rename),
    })
}

fn data_form(i: &Decoded, defs: &[Definition]) -> Result<Decoded> {
    use volcanica_ir::{Binary, Count};
    let mut op = i.clone();
    // Select the machine operation from the value-producing node. The
    // operand views constrain which addressing and implicit-result forms fit.
    match (i.mnemonic, i.operands.as_slice()) {
        (
            "mov",
            [
                Register { .. },
                Immediate {
                    encoded_bits,
                    sign_extended,
                    ..
                },
            ],
        ) => {
            let Some(Op::Constant { bits }) = defs.first().map(|d| d.op) else {
                bail!("expected a literal")
            };
            op.operands[1] = Immediate {
                encoded_bits: *encoded_bits,
                sign_extended: *sign_extended,
                raw: bits & (u64::MAX >> (64 - *encoded_bits)),
            };
        }
        ("add" | "sub" | "or" | "and" | "xor" | "cmp" | "test", _) => {
            let kind = defs.iter().find_map(|d| match d.op {
                Op::FlagBundle { result: lhs, .. }
                | Op::Binary {
                    kind: Binary::Eq,
                    lhs,
                    ..
                } => defs.iter().find_map(|v| match v.op {
                    Op::Binary { kind, .. } if v.value == lhs => Some(kind),
                    _ => None,
                }),
                _ => None,
            });
            let flags_only = matches!(i.mnemonic, "cmp" | "test");
            if let Some(kind) = kind {
                op.mnemonic = match (kind, flags_only) {
                    (Binary::Add, false) => "add",
                    (Binary::Sub, false) => "sub",
                    (Binary::And, false) => "and",
                    (Binary::Or, false) => "or",
                    (Binary::Xor, false) => "xor",
                    (Binary::Sub, true) => "cmp",
                    (Binary::And, true) => "test",
                    _ => bail!("unsupported ALU result"),
                };
            }
        }
        ("bsf" | "bsr" | "tzcnt" | "lzcnt" | "popcnt", _) => {
            let scan = defs.iter().any(|d| matches!(d.op, Op::Select { .. }));
            let kind = defs
                .iter()
                .find_map(|d| match d.op {
                    Op::Count { kind, .. } => Some(kind),
                    _ => None,
                })
                .context("missing count node")?;
            op.mnemonic = match (kind, scan) {
                (Count::Ones, _) => "popcnt",
                (Count::LeadingZeros, true) => "bsr",
                (Count::LeadingZeros, false) => "lzcnt",
                (Count::TrailingZeros, true) => "bsf",
                (Count::TrailingZeros, false) => "tzcnt",
            };
        }
        ("div" | "idiv", _) => {
            let signed = defs
                .iter()
                .find_map(|d| match d.op {
                    Op::Divide { signed, .. } => Some(signed),
                    _ => None,
                })
                .context("missing divide node")?;
            op.mnemonic = if signed { "idiv" } else { "div" };
        }
        ("mul" | "imul", _) => {
            op.mnemonic = if defs.iter().any(|d| {
                matches!(
                    d.op,
                    Op::Binary {
                        kind: Binary::SMulHigh,
                        ..
                    }
                )
            }) {
                "imul"
            } else {
                "mul"
            };
        }
        _ => {}
    }
    Ok(op)
}

fn data_reference(a: &Analyzer<'_>, rva: u32, i: &Decoded) -> Option<Reference> {
    i.operands.iter().find_map(|op| {
        let Memory {
            base: Some("rip" | "eip"),
            displacement,
            ..
        } = op
        else {
            return None;
        };
        let rva = i64::from(rva) + i64::from(i.len) + i64::from(*displacement);
        if let Ok(slot_rva) = u32::try_from(rva)
            && let Some(symbol) = a.imports().get(&slot_rva)
        {
            Some(Reference::Import {
                slot_rva,
                symbol: symbol.clone(),
            })
        } else {
            Some(Reference::Image { rva })
        }
    })
}

fn branch(at: u32, name: &'static str, flow: Flow, target: Reference) -> Selected {
    let mut s = Selected::new(
        at,
        instruction(
            name,
            flow,
            vec![relative(
                if flow == Flow::Call || matches!(target, Reference::Image { .. }) {
                    32
                } else {
                    8
                },
            )],
        ),
    );
    s.reference = Some(target);
    s
}

fn check_state(state: &Bindings, expected: &Bindings) -> Result<()> {
    for (loc, id) in expected {
        ensure!(
            state.get(loc) == Some(id),
            "unmatched {loc} at exit, expected {id}"
        );
    }
    Ok(())
}

pub(super) fn cover(
    a: &Analyzer<'_>,
    b: &Block,
    source: &cfg::Block,
) -> Result<(Vec<Tile>, Option<Selected>)> {
    cover_mode(a, b, source, false)
}

pub(super) fn cover_mode(
    a: &Analyzer<'_>,
    b: &Block,
    source: &cfg::Block,
    independent: bool,
) -> Result<(Vec<Tile>, Option<Selected>)> {
    cover_bound(a, b, source, independent, None)
}

// A conditional at the end of a pinned runtime row can leave the row
// on both paths. Require both destinations to inherit the same primary.
// Neither edge is a new entry or a relocation witness.
fn fh3_boundary(
    a: &Analyzer<'_>,
    id: &cfg::Fh3SourceIdentity<'_>,
    source: &cfg::Block,
    pc: u32,
    to: u32,
) -> bool {
    let end = source.end_rva;
    if end != id.row().end_rva || to == end || source.edges.len() != 2 {
        return false;
    }
    let edge = |kind, target| {
        source
            .edges
            .iter()
            .find(|e| e.kind == kind && e.from_rva == pc && e.target_rva == Some(i64::from(target)))
    };
    let same = |addr: u32, exact: bool| {
        a.map()
            .lookup(addr)
            .filter(|f| !exact || addr == f.range.begin_rva)
            .and_then(|f| a.fh3_source_identity(f.range).ok())
            .is_some_and(|dest| dest.root() == id.root() && dest.info_rva() == id.info_rva())
    };
    edge(cfg::EdgeKind::Fallthrough, end).is_some_and(|e| e.resolution == cfg::Resolution::RangeEnd)
        && edge(cfg::EdgeKind::Taken, to).is_some_and(|e| {
            match e.resolution {
                cfg::Resolution::OtherRange
                | cfg::Resolution::OtherInstruction
                | cfg::Resolution::Block => true,
                // Discovery can miss a child block after an unconditional exit.
                // Demand a separately witnessed, fully decoded target in that
                // child. Never infer an entry from a byte offset alone.
                cfg::Resolution::UnvisitedTarget => a
                    .map()
                    .lookup(to)
                    .filter(|f| f.range != id.row())
                    .and_then(|f| a.fh3_source_graph(f.range).ok())
                    .is_some_and(|(dest, graph)| {
                        dest.leaders().contains(&to)
                            && graph.issues.is_empty()
                            && graph.unvisited.is_empty()
                            && graph.blocks.iter().any(|b| b.begin_rva == to)
                    }),
                _ => false,
            }
        })
        && same(end, true)
        && same(to, false)
}

pub(super) fn cover_bound(
    a: &Analyzer<'_>,
    b: &Block,
    source: &cfg::Block,
    independent: bool,
    pinned: Option<&cfg::Fh3SourceIdentity<'_>>,
) -> Result<(Vec<Tile>, Option<Selected>)> {
    cover_layout(a, b, source, independent, pinned, None)
}

pub(super) fn cover_layout(
    a: &Analyzer<'_>,
    b: &Block,
    source: &cfg::Block,
    independent: bool,
    pinned: Option<&cfg::Fh3SourceIdentity<'_>>,
    terminal: Option<u32>,
) -> Result<(Vec<Tile>, Option<Selected>)> {
    let mut state = b.params.clone();
    let mut tiles = Vec::new();
    let mut defs = b.definitions.as_slice();
    let mut predicate = None;
    let mut address = None;
    let at = b.exit_rva;
    let last = &source
        .instructions
        .last()
        .context("empty source block")?
        .instruction;
    let plan = independent.then(|| lowering::flag_plan(source));
    for (index, loc) in source.instructions.iter().enumerate() {
        let n = defs.iter().take_while(|d| d.rva == loc.rva).count();
        let prior = &b.definitions[..b.definitions.len() - defs.len()];
        let (group, remaining) = defs.split_at(n);
        defs = remaining;
        let i = data_form(&loc.instruction, group)?;
        let inverse = matches!(&b.exit,Exit::UnknownTarget{site} if site.condition.is_some() && site.continuation.as_ref().is_some_and(|t|Some(i64::from(t.rva))==i.direct_target()));
        let m = match frame_pop(loc.rva, &i, group, prior, &state, &b.exit) {
            Some(m) => m,
            None => unify(
                loc.rva,
                &i,
                group,
                &state,
                inverse,
                plan.as_ref().map(|p| p[index]),
            )
            .with_context(|| format!("matching {i} at {:#x}", loc.rva))?,
        };
        if i.flow == Flow::Next {
            state.extend(&m.writes);
            let mut code = Selected::new(loc.rva, i);
            code.reference = data_reference(a, loc.rva, &code.inst);
            tiles.push(Tile {
                code,
                inputs: m.reads,
                outputs: m.writes,
            });
        } else {
            predicate = m.predicate;
            address = m.address;
        }
    }
    ensure!(defs.is_empty(), "incomplete SSA cover");
    let exit = match &b.exit {
        Exit::Return { outputs } => {
            check_state(&state, outputs)?;
            Some(Selected::new(at, instruction("ret", Flow::Return, vec![])))
        }
        Exit::Finding { site } => {
            check_state(&state, &site.inputs)?;
            let f = &site.finding;
            ensure!(f.kind == FindingKind::Trap, "unsupported finding");
            let args = if f.mnemonic == "int" {
                vec![Immediate {
                    raw: f.vector.context("INT vector")?.into(),
                    encoded_bits: 8,
                    sign_extended: false,
                }]
            } else if f.mnemonic == "ud1" {
                ensure!(
                    last.flow == Flow::Trap
                        && last.mnemonic == "ud1"
                        && f.instruction_len == last.len
                        && f.site_rva == at,
                    "mismatched invalid-opcode site"
                );
                last.operands.clone()
            } else {
                vec![]
            };
            let mut s = Selected::new(at, instruction(f.mnemonic, Flow::Trap, args));
            s.boundary = Some(Boundary::Trap {
                mnemonic: f.mnemonic,
                vector: f.vector,
            });
            Some(s)
        }
        Exit::UnknownTarget { site } => {
            check_state(&state, &site.inputs)?;
            if independent && last.flow == Flow::Conditional {
                let TargetExpr::Rva { rva } = site.frontier.target else {
                    bail!("missing conditional target")
                };
                // The lifter inverts the predicate if only the taken
                // path stays local. Match that exact shape, then bind
                // the original conditional instruction to its local edge.
                if let Some(id) = pinned
                    && let Some(local) = &site.continuation
                    && rva == source.end_rva
                    && last.direct_target() == Some(i64::from(local.rva))
                    && source.edges.iter().any(|e| {
                        e.kind == cfg::EdgeKind::Taken && e.resolution == cfg::Resolution::Block
                    })
                {
                    ensure!(
                        site.condition.is_some()
                            && site.condition == predicate
                            && site.frontier.transfer == volcanica_ir::Transfer::DirectJump
                            && site.frontier.kind == volcanica_ir::FrontierKind::Gap
                            && site.otherwise.is_none()
                            && fh3_boundary(a, id, source, at, local.rva),
                        "unbound local FH3 continuation"
                    );
                    check_state(&state, &local.arguments)?;
                    return Ok((
                        tiles,
                        Some(branch(
                            at,
                            last.mnemonic,
                            Flow::Conditional,
                            Reference::Local {
                                block_rva: local.rva,
                            },
                        )),
                    ));
                }
                ensure!(
                    site.frontier.transfer == volcanica_ir::Transfer::DirectJump
                        && site.condition.is_some()
                        && site.condition == predicate
                        && last.direct_target() == Some(i64::from(rva)),
                    "changed conditional tail"
                );
                if let Some(fall) = &site.continuation {
                    ensure!(fall.rva == source.end_rva, "wrong conditional continuation");
                    check_state(&state, &fall.arguments)?;
                } else {
                    ensure!(
                        pinned.is_some_and(|id| fh3_boundary(a, id, source, at, rva))
                            && site
                                .otherwise
                                .as_ref()
                                .is_some_and(|edge| edge.site_rva == at
                                    && edge.kind == volcanica_ir::FrontierKind::Gap
                                    && edge.transfer == volcanica_ir::Transfer::DirectJump
                                    && edge.target
                                        == (TargetExpr::Rva {
                                            rva: source.end_rva
                                        })),
                        "no conditional fallthrough"
                    );
                }
                return Ok((
                    tiles,
                    Some(branch(
                        at,
                        last.mnemonic,
                        Flow::Conditional,
                        Reference::Image {
                            rva: i64::from(rva),
                        },
                    )),
                ));
            }
            if independent && last.flow == Flow::Next && last.mnemonic == "nop" {
                if let Some(id) = pinned
                    && source.end_rva == id.row().end_rva
                    && site.frontier.kind == volcanica_ir::FrontierKind::Gap
                    && site.frontier.target
                        == (TargetExpr::Rva {
                            rva: source.end_rva,
                        })
                    && site.condition.is_none()
                    && site.continuation.is_none()
                    && source.edges.iter().any(|e| {
                        e.from_rva == at
                            && e.kind == cfg::EdgeKind::Fallthrough
                            && e.resolution == cfg::Resolution::RangeEnd
                    })
                {
                    // Source identity keeps the selected NOP at the original
                    // address. Only a moved block needs a synthesized jump.
                    return Ok((tiles, None));
                }
                // A fixed-layout terminal proof binds this exact fallthrough.
                // Keep the matched NOP tiles, including their original widths.
                if terminal == Some(at)
                    && pinned.is_none()
                    && site.frontier.kind == volcanica_ir::FrontierKind::Gap
                    && site.frontier.target
                        == (TargetExpr::Rva {
                            rva: source.end_rva,
                        })
                    && site.condition.is_none()
                    && site.continuation.is_none()
                    && (source.instructions.len() > 1 || last.len != 1)
                    && source.instructions.iter().all(|l| {
                        l.instruction.mnemonic == "nop" && l.instruction.flow == Flow::Next
                    })
                    && source.edges.iter().any(|e| {
                        e.from_rva == at
                            && e.kind == cfg::EdgeKind::Fallthrough
                            && e.resolution == cfg::Resolution::RangeEnd
                    })
                {
                    return Ok((tiles, None));
                }
                ensure!(
                    source.instructions.len() == 1
                        && site.frontier.kind == volcanica_ir::FrontierKind::Gap
                        && site.frontier.target
                            == (TargetExpr::Rva {
                                rva: source.end_rva
                            })
                        && site.condition.is_none(),
                    "wrong terminal nop"
                );
                // A relocated final NOP must still resume at the original next byte.
                return Ok((
                    vec![],
                    Some(branch(
                        at,
                        "jmp",
                        Flow::Jump,
                        Reference::Image {
                            rva: i64::from(source.end_rva),
                        },
                    )),
                ));
            }
            ensure!(
                site.condition == predicate && site.condition.is_none(),
                "conditional frontier outside v1 subset"
            );
            if let TargetExpr::Memory { address: id }
            | TargetExpr::ImportTarget { address: id, .. } = site.frontier.target
            {
                ensure!(Some(id) == address, "slot expression changed");
            }
            if independent && last.flow == Flow::Jump && last.direct_target().is_some() {
                let TargetExpr::Rva { rva } = site.frontier.target else {
                    bail!("indirect tail")
                };
                ensure!(
                    site.frontier.transfer == volcanica_ir::Transfer::DirectJump
                        && site.continuation.is_none()
                        && last.direct_target() == Some(i64::from(rva)),
                    "wrong tail operand"
                );
                // Always leave room for a linker displacement, even for a source rel8.
                let mut jump =
                    Selected::new(at, instruction("jmp", Flow::Jump, vec![relative(32)]));
                jump.reference = Some(Reference::Image {
                    rva: i64::from(rva),
                });
                return Ok((tiles, Some(jump)));
            }
            if independent && matches!(last.flow, Flow::Call | Flow::Jump) {
                let mut call = Selected::new(at, last.clone());
                call.reference = match (&site.frontier.target, last.operands.as_slice()) {
                    (
                        TargetExpr::Rva { rva },
                        [
                            Relative {
                                encoded_bits: 32, ..
                            },
                        ],
                    ) if last.direct_target() == Some(i64::from(*rva)) => Some(Reference::Image {
                        rva: i64::from(*rva),
                    }),
                    (TargetExpr::Register { value }, [Register { name, bits: 64 }]) => {
                        let reg = volcanica_x64::integer_view(name, 64)
                            .context("call register")?
                            .0;
                        ensure!(
                            state.get(&Location::GPRS[reg]) == Some(value),
                            "changed call register"
                        );
                        None
                    }
                    (
                        TargetExpr::Memory { .. },
                        [
                            Memory {
                                bits: 64,
                                address_bits: 64,
                                segment: None,
                                ..
                            },
                        ],
                    ) => data_reference(a, at, last),
                    _ => bail!("unsupported external call operand"),
                };
                return Ok((tiles, Some(call)));
            }
            if last.flow == Flow::Next && last.mnemonic != "nop" {
                ensure!(
                    site.frontier.kind == volcanica_ir::FrontierKind::Gap
                        && site.continuation.is_none(),
                    "unexpected fallthrough"
                );
                return Ok((tiles, None));
            }
            let mut s = Selected::new(at, instruction("int3", Flow::Trap, vec![]));
            s.boundary = Some(Boundary::Frontier { site: site.clone() });
            Some(s)
        }
        Exit::Call { site } => {
            check_state(&state, &site.inputs)?;
            state.extend(&site.outputs);
            Some(branch(
                at,
                "call",
                Flow::Call,
                Reference::Image {
                    rva: site.target_rva.into(),
                },
            ))
        }
        Exit::Branch {
            condition,
            taken,
            otherwise,
        } => {
            ensure!(
                Some(*condition) == predicate && source.end_rva == otherwise.rva,
                "branch predicate or fallthrough changed"
            );
            Some(branch(
                at,
                last.mnemonic,
                Flow::Conditional,
                Reference::Local {
                    block_rva: taken.rva,
                },
            ))
        }
        Exit::Jump { target } | Exit::DirectJump { target, .. } => {
            if source.end_rva == target.rva {
                None
            } else {
                Some(branch(
                    at,
                    "jmp",
                    Flow::Jump,
                    Reference::Local {
                        block_rva: target.rva,
                    },
                ))
            }
        }
    };
    for edge in b.exit.edges(None) {
        check_state(&state, &edge.arguments)?;
    }
    Ok((tiles, exit))
}

#[cfg(test)]
#[path = "../../../tests/unit/codegen/select.rs"]
mod tests;
