//! Two diagnostic snapshots of an incoming return PC. Validate the
//! observations independently of the caller pin and memory obligations.
mod static_fill;
use super::*;
use Operand::Register;

fn local_store(frame: &Frame, i: &Decoded) -> Option<i32> {
    let [
        base_mem!(base, d, 64),
        Register {
            name: "rax",
            bits: 64,
        },
    ] = i.operands.as_slice()
    else {
        return None;
    };
    let at = frame.entry_base(base)?.checked_add(*d)?;
    (i.flow == Flow::Next
        && i.mnemonic == "mov"
        && i.modifier.is_none()
        && at % 8 == 0
        && at.checked_add(frame.size())? >= 32
        && frame.owns_local(at, at.checked_add(8)?))
    .then_some(at)
}

fn plain(i: &Decoded, name: &str) -> bool {
    i.mnemonic == name && i.modifier.is_none() && i.flow == Flow::Next
}

// The address of the return slot itself must die before a transfer or
// store. A context record may contain the following stack address. This
// grants no permission to access that address or pass it through a call.
fn advanced_address(frame: &Frame, rest: &[cfg::Located]) -> Option<i32> {
    let (mut next, mut tail) = rest.split_first()?;
    if plain(&next.instruction, "mov")
        && matches!(
            next.instruction.operands.as_slice(),
            [
                Register {
                    name: "r8d",
                    bits: 32
                },
                Operand::Immediate { .. }
            ]
        )
    {
        (next, tail) = tail.split_first()?;
    }
    let add = &next.instruction;
    if !plain(add, "add")
        || !matches!(
            add.operands.as_slice(),
            [
                Register {
                    name: "rax",
                    bits: 64
                },
                Operand::Immediate { raw: 8, .. }
            ]
        )
    {
        return None;
    }
    local_store(frame, &tail.first()?.instruction)
}

pub(super) fn reads(graph: &cfg::Graph, ssa: &ir::Function, frame: &Frame) -> Option<Vec<u32>> {
    let (base_reg, bias) = match frame.frame_pointer {
        Some(offset) if frame.saved.contains(&5) => ("rbp", offset),
        None if frame.saved.as_slice() == [7] => ("rsp", -frame.size()),
        _ => return None,
    };
    if bias >= 0 || !frame.valid_call_frame() {
        return None;
    }
    let mut sites = Vec::new();
    let mut destinations = BTreeSet::new();
    let mut advanced = false;
    for block in &graph.blocks {
        let skip = if block.begin_rva == graph.range.begin_rva {
            frame.body_start(block)
        } else {
            0
        };
        let code = block.instructions.get(skip..)?;
        for (pos, loc) in code.iter().enumerate() {
            let i = &loc.instruction;
            let rest = &code[pos + 1..];
            if i.mnemonic == "lea"
                && i.operands.iter().any(|op| {
                    matches!(
                        op,
                        Operand::Memory {
                            base: Some("rsp" | "rbp" | "esp" | "ebp"),
                            ..
                        }
                    )
                })
            {
                let [dst, base_mem!(base, d, 0)] = i.operands.as_slice() else {
                    return None;
                };
                let at = frame.entry_base(base)?.checked_add(*d)?;
                if !plain(i, "lea") {
                    return None;
                }
                if at == 0 {
                    if advanced
                        || !matches!(
                            dst,
                            Register {
                                name: "rax",
                                bits: 64
                            }
                        )
                        || !destinations.insert(advanced_address(frame, rest)?)
                    {
                        return None;
                    }
                    advanced = true;
                } else if !frame.owns_local(at, at.checked_add(1)?)
                    && !equivalence::paired_home(frame, at, at.checked_add(1)?)
                {
                    return None;
                }
            }
            if !plain(i, "mov")
                || !matches!(
                    i.operands.as_slice(),
                    [Register { name: "rax", bits: 64 }, base_mem!(base, d, 64)]
                        if *base == base_reg && bias.checked_add(*d) == Some(0)
                )
            {
                continue;
            }
            // A destination address may be prepared in RCX between
            // the observation and its copy into the private record.
            let (next, tail) = rest.split_first()?;
            let store = if plain(&next.instruction, "lea")
                && matches!(
                    next.instruction.operands.as_slice(),
                    [Register { name: "rcx", bits: 64 }, base_mem!("rsp", d, 0)]
                        if d.checked_sub(frame.size()).is_some_and(|at| frame.owns_local(at, at + 1))
                ) {
                tail.first()?
            } else {
                next
            };
            if !destinations.insert(local_store(frame, &store.instruction)?) {
                return None;
            }
            let mut loads = ssa
                .blocks
                .get(&block.begin_rva)?
                .definitions
                .iter()
                .filter(|d| d.rva == loc.rva && matches!(d.op, ir::Op::Load { .. }));
            let load = loads.next()?;
            if load.ty != ir::Type::I64
                || !matches!(
                    load.op,
                    ir::Op::Load {
                        forwarded_from: None,
                        ..
                    }
                )
                || loads.next().is_some()
                || sites.len() >= 2
            {
                return None;
            }
            sites.push(loc.rva);
        }
    }
    (advanced && sites.len() == 2).then_some(sites)
}

// Win64 CONTEXT.Rsp is the *value* of RSP after the return. It can
// designate a saved home, so it cannot be treated as a usable pointer.
// Only recognize the paired CONTEXT and EXCEPTION_RECORD construction
// around a disjoint clear. No initialization facts are inferred.
#[derive(Clone, Copy)]
pub(in crate::framed) struct Snapshot {
    pub call: u32,
    pub slot: i32,
    pub record: i32,
}

pub(in crate::framed) fn snapshot(
    a: &Analyzer<'_>,
    g: &cfg::Graph,
    frame: &Frame,
    pin: &PinnedReturn,
) -> Option<Snapshot> {
    let &[first, second] = pin.read_rvas() else {
        return None;
    };
    let block = g.blocks.iter().find(|b| {
        b.instructions
            .last()
            .is_some_and(|i| i.rva.checked_add(u32::from(i.instruction.len)) == Some(second))
    })?;
    let start = block.instructions.iter().position(|l| l.rva == first)?;
    let [_, addr, rip, zero, ptr, size, _, save, call] = &block.instructions[start..] else {
        return None;
    };
    let [
        Register {
            name: "rcx",
            bits: 64,
        },
        base_mem!("rsp", d, 0),
    ] = addr.instruction.operands.as_slice()
    else {
        return None;
    };
    let record = d.checked_sub(frame.size())?;
    let slot = local_store(frame, &save.instruction)?;
    let context = slot.checked_sub(0x98)?;
    let target = u32::try_from(call.instruction.direct_target()?).ok()?;
    if !plain(&addr.instruction, "lea")
        || !plain(&zero.instruction, "xor")
        || !matches!(
            zero.instruction.operands.as_slice(),
            [Register { name: "edx", .. }, Register { name: "edx", .. }]
        )
        || !plain(&ptr.instruction, "lea")
        || !matches!(ptr.instruction.operands.as_slice(),
            [Register { name: "rax", bits: 64 }, base_mem!(base, disp, 0)]
                if frame.entry_base(base).and_then(|at| at.checked_add(*disp)) == Some(0))
        || advanced_address(frame, &block.instructions[start + 5..])? != slot
        || !plain(&size.instruction, "mov")
        || !matches!(
            size.instruction.operands.as_slice(),
            [
                Register { name: "r8d", .. },
                Operand::Immediate { raw: 0x98, .. }
            ]
        )
        || *d < 32
        || record.checked_add(0x98)? > context
        || !frame.owns_local(record, record.checked_add(0x98)?)
        || !frame.owns_local(context, context.checked_add(0x4d0)?)
        || local_store(frame, &rip.instruction)? != context.checked_add(0xf8)?
        || call.instruction.flow != Flow::Call
    {
        return None;
    }
    if !memory_import(a, target).is_some_and(|i| i.routine == ir::MemoryRoutine::Memset) {
        // Win64 call alignment and the private record give the static
        // footprint proof its exact starting alignment and extent.
        if *d % 16 != 0 || !frame.valid_call_frame() {
            return None;
        }
        static_fill::proves(a, target, addr.rva, second)?;
    }
    let next = g.blocks.iter().find(|b| b.begin_rva == second)?;
    if local_store(frame, &next.instructions.get(1)?.instruction)? != record + 0x10 {
        return None;
    }
    // No local consumer may reload the saved address after the barrier.
    // Require forward control flow and direct frame references throughout
    // the suffix. Opaque calls retain their normal paired obligations.
    for b in g.blocks.iter().filter(|b| b.begin_rva >= second) {
        if b.edges.iter().any(|e| {
            e.resolution == cfg::Resolution::Block
                && e.target_rva.is_none_or(|t| t <= i64::from(b.begin_rva))
        }) {
            return None;
        }
        for l in &b.instructions {
            if l.instruction.repeat_width().is_some() {
                return None;
            }
            for op in &l.instruction.operands {
                match op {
                    base_mem!("rip", _, _) => (),
                    base_mem!(base, _, 0)
                        if !matches!(*base, "rsp" | "rbp") && plain(&l.instruction, "lea") =>
                    {
                        ()
                    }
                    base_mem!(base, disp, bits) => {
                        let at = frame.entry_base(base)?.checked_add(*disp)?;
                        let end = at.checked_add(i32::from(bits.div_ceil(8).max(1)))?;
                        if at < slot + 8 && end > slot {
                            return None;
                        }
                    }
                    Operand::Memory { .. } => return None,
                    _ => (),
                }
            }
        }
    }
    Some(Snapshot {
        call: call.rva,
        slot,
        record,
    })
}
