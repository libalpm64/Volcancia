//! Reconstruct block boundaries and direct edges from the final bytes.
use super::*;
use crate::cfg::{self, EdgeKind, Resolution};
use ir::{Location, Type};
use std::collections::BTreeSet;

// Validate the final decoded stream, including edges after optimization.
// No other transfer can enter between a bounds check and its access.
fn verify_arrays(layout: &Layout, code: &[cfg::Located]) -> Result<()> {
    for a in &layout.arrays {
        ensure!(
            a.stride as usize == a.array.stride()
                && if let Some(buf) = a.array.buffer {
                    buf.pointer < layout.slots.len()
                        && buf.length < layout.slots.len()
                        && a.array.length == 0
                        && a.array.ty == lang::Type::U8
                } else {
                    (1..=128).contains(&a.array.length)
                }
                && a.offset <= layout.frame_bytes
                && layout.frame_bytes <= 4096,
            "malformed array layout"
        );
    }
    let mut targets = BTreeMap::new();
    for item in code {
        if let Some(target) = item.instruction.direct_target() {
            *targets.entry(target).or_insert(0usize) += 1;
        }
    }
    let mut guards = 0;
    for (i, item) in code.iter().enumerate() {
        for &arg in &item.instruction.operands {
            let Operand::Memory {
                displacement,
                index,
                ..
            } = arg
            else {
                continue;
            };
            if index.is_none() {
                let offset = u32::try_from(displacement)?;
                if let Some(a) = layout.arrays.iter().find(|a| {
                    offset >= a.offset && offset < a.offset + a.array.storage_bytes() as u32
                }) {
                    let element = (offset - a.offset) / a.stride;
                    ensure!(
                        (element < a.array.length as u32
                            && a.memory(Some(element as usize)) == arg)
                            || (element + 16 / a.stride <= a.array.length as u32
                                && a.packed(element as usize) == arg),
                        "invalid fixed array access"
                    );
                } else {
                    let local = layout
                        .slots
                        .iter()
                        .enumerate()
                        .any(|(i, _)| layout.slot(i) == arg);
                    let spill = offset >= layout.spill_offset
                        && (offset - layout.spill_offset).is_multiple_of(8)
                        && ((offset - layout.spill_offset) / 8)
                            < u32::try_from(layout.spills.slots)?
                        && matches!(
                            arg,
                            Operand::Memory {
                                address_bits: 64,
                                base: Some("rsp"),
                                segment: None,
                                scale: 1,
                                bits: 64,
                                ..
                            }
                        );
                    ensure!(local || spill, "unrecognized frame access at {}", item.rva);
                }
                continue;
            }
            if let Operand::Memory {
                base: Some("r11"), ..
            } = arg
            {
                ensure!(i >= 5, "missing buffer guard");
                let window = &code[i - 5..i];
                let (base, idx, cmp, jump, trap) = (
                    &window[0].instruction,
                    &window[1].instruction,
                    &window[2].instruction,
                    &window[3].instruction,
                    &window[4].instruction,
                );
                let at = i64::from(item.rva);
                let valid = layout.arrays.iter().any(|a| {
                    a.array.buffer.is_some_and(|b| {
                        arg == a.memory(None)
                            && base.operands == [reg("r11"), layout.slot(b.pointer)]
                            && cmp.operands == [reg("r10"), layout.slot(b.length)]
                            && ((item.instruction.mnemonic == "movzx"
                                && item.instruction.operands == [low("eax"), arg])
                                || (item.instruction.mnemonic == "mov"
                                    && item.instruction.operands == [arg, a.accumulator()]))
                    })
                });
                ensure!(
                    valid
                        && base.mnemonic == "mov"
                        && idx.mnemonic == "mov"
                        && idx.operands.first() == Some(&reg("r10"))
                        && cmp.mnemonic == "cmp"
                        && jump.mnemonic == "jb"
                        && jump.direct_target() == Some(at)
                        && trap.mnemonic == "ud2"
                        && targets.get(&at) == Some(&1)
                        && window[1..]
                            .iter()
                            .all(|l| !targets.contains_key(&i64::from(l.rva))),
                    "invalid byte buffer guard at {at}"
                );
                guards += 1;
                continue;
            }
            let a = layout
                .arrays
                .iter()
                .find(|a| a.array.buffer.is_none() && a.memory(None) == arg)
                .context("invalid indexed address")?;
            ensure!(i >= 3, "unguarded array access");
            let (cmp, jump, trap) = (&code[i - 3], &code[i - 2], &code[i - 1]);
            let at = i64::from(item.rva);
            ensure!(
                cmp.instruction.mnemonic == "cmp"
                    && cmp.instruction.operands == [reg("r10"), a.limit()]
                    && jump.instruction.mnemonic == "jb"
                    && jump.instruction.direct_target() == Some(at)
                    && trap.instruction.mnemonic == "ud2"
                    && targets.get(&at) == Some(&1)
                    && !targets.contains_key(&i64::from(jump.rva))
                    && !targets.contains_key(&i64::from(trap.rva)),
                "invalid bounds guard for {} at {}",
                a.array.name,
                item.rva
            );
            guards += 1;
        }
    }
    let mut explicit = BTreeSet::new();
    for &index in &layout.trap_statements {
        let pc = *layout
            .statements
            .get(index)
            .context("missing trap statement")?;
        ensure!(
            explicit.insert(pc)
                && code
                    .iter()
                    .any(|i| i.rva == pc && i.instruction.mnemonic == "ud2"),
            "invalid source trap"
        );
    }
    ensure!(
        guards + explicit.len()
            == code
                .iter()
                .filter(|x| x.instruction.flow == Flow::Trap)
                .count(),
        "unpaired bounds trap"
    );
    Ok(())
}

fn graph(bytes: &[u8], layout: &Layout, entries: &BTreeSet<u32>) -> Result<cfg::Graph> {
    let (start, end) = (layout.start, layout.end);
    ensure!(
        start < end && end as usize <= bytes.len(),
        "bad function range"
    );
    let mut pc = start;
    let mut leaders = BTreeSet::from([start]);
    // Keep statement boundaries even when a block has a single successor.
    // They let us compare execution counts independently for each source site.
    leaders.extend(layout.statements.iter().copied());
    let mut code = Vec::new();
    while pc < end {
        let inst = x64::decode_typed(&bytes[pc as usize..end as usize], pc)?;
        let next = pc.checked_add(inst.len.into()).context("offset overflow")?;
        ensure!(next > pc && next <= end, "truncated instruction");
        if matches!(inst.flow, Flow::Jump | Flow::Conditional | Flow::Call) {
            let dest = u32::try_from(inst.direct_target().context("indirect transfer")?)?;
            if inst.flow == Flow::Call {
                ensure!(
                    entries.contains(&dest) && dest < start,
                    "unbound local call"
                );
            } else {
                ensure!((start..end).contains(&dest), "branch outside procedure");
                leaders.insert(dest);
            }
        }
        if inst.flow != Flow::Next && next < end {
            leaders.insert(next);
        }
        code.push(cfg::Located {
            rva: pc,
            instruction: inst,
        });
        pc = next;
    }
    verify_arrays(layout, &code)?;
    let mut blocks = Vec::new();
    let mut begin = start;
    let mut instructions = vec![];
    for item in code {
        let from = item.rva;
        let next = from + u32::from(item.instruction.len);
        let dest = item.instruction.direct_target();
        let flow = item.instruction.flow;
        instructions.push(item);
        if next != end && !leaders.contains(&next) {
            continue;
        }
        let edge = |kind, target| cfg::Edge {
            kind,
            from_rva: from,
            target_rva: target,
            resolution: if kind == EdgeKind::Call {
                Resolution::OtherRange
            } else {
                Resolution::Block
            },
            target_owner_rva: None,
            slot_rva: None,
        };
        let fall = Some(i64::from(next));
        let edges = match flow {
            Flow::Next => vec![edge(EdgeKind::Fallthrough, fall)],
            Flow::Jump => vec![edge(EdgeKind::Jump, dest)],
            Flow::Conditional => vec![
                edge(EdgeKind::Taken, dest),
                edge(EdgeKind::Fallthrough, fall),
            ],
            Flow::Call => vec![
                edge(EdgeKind::Call, dest),
                edge(EdgeKind::Continuation, fall),
            ],
            Flow::Trap => vec![],
            Flow::Return if next == end => vec![],
            _ => anyhow::bail!("unexpected exit at {from}"),
        };
        blocks.push(cfg::Block {
            begin_rva: begin,
            end_rva: next,
            instructions: std::mem::take(&mut instructions),
            edges,
        });
        begin = next;
    }
    ensure!(blocks.len() == leaders.len(), "target inside instruction");
    Ok(cfg::Graph {
        range: cfg::CodeRange {
            begin_rva: start,
            end_rva: end,
            unwind_rva: None,
        },
        origin: cfg::Origin::Runtime,
        blocks,
        exception: None,
        issues: vec![],
        unvisited: vec![],
    })
}

pub struct Checked<'a> {
    program: &'a Program,
    function: ir::Function,
    layout: &'a Layout,
    functions: &'a [Layout],
    branch_blocks: BTreeSet<u32>,
    guard_blocks: BTreeSet<u32>,
    block_sizes: BTreeMap<u32, u64>,
    memory: ir::Snapshot,
}

#[derive(Debug, Serialize)]
pub struct Trial {
    pub model_steps: u64,
    pub ir_steps: u64,
    pub buffer_bytes: usize,
    pub result: u64,
    pub calls: usize,
    pub branches: usize,
    #[serde(skip_serializing_if = "zero")]
    pub inlined_calls: usize,
    #[serde(skip_serializing_if = "zero")]
    pub folded_branches: usize,
    #[serde(skip_serializing_if = "zero")]
    pub unrolled_iterations: usize,
    pub local_checks: usize,
    #[serde(skip_serializing_if = "zero")]
    pub array_checks: usize,
    #[serde(skip_serializing_if = "zero")]
    pub bounds_checks: usize,
    #[serde(skip)]
    pub instructions: u64,
    pub loads: u64,
    pub stores: u64,
}

fn zero(n: &usize) -> bool {
    *n == 0
}

const SP: u64 = 0x20008;
const SAVED: [Location; 8] = [
    Location::Rbx,
    Location::Rbp,
    Location::Rsi,
    Location::Rdi,
    Location::R12,
    Location::R13,
    Location::R14,
    Location::R15,
];

impl Body {
    pub fn relift(&self) -> Result<BTreeMap<u32, cfg::Graph>> {
        let entries = self
            .functions
            .iter()
            .map(|f| f.start)
            .collect::<BTreeSet<_>>();
        let mut graphs = BTreeMap::new();
        let mut at = 0;
        let mut records = self.instructions.iter();
        for f in &self.functions {
            ensure!(f.start == at, "invalid function layout");
            let g = graph(&self.bytes, f, &entries)?;
            for item in g.instructions() {
                let record = records.next().context("missing instruction record")?;
                ensure!(
                    record.offset == item.rva && record.decoded == item.instruction,
                    "instruction drift at {}",
                    item.rva
                );
            }
            graphs.insert(f.start, g);
            at = f.end;
        }
        ensure!(
            at as usize == self.bytes.len() && records.next().is_none(),
            "unconsumed instructions"
        );
        Ok(graphs)
    }

    pub fn check<'a>(&'a self, program: &'a Program) -> Result<Checked<'a>> {
        let graphs = self.relift()?;
        let layout = self.functions.last().context("empty module")?;
        ensure!(
            program.functions().len() == self.functions.len()
                && layout.slots.len() == program.entry().slots.len(),
            "program layout mismatch"
        );
        for (index, (f, shape)) in program.functions().iter().zip(&self.functions).enumerate() {
            ensure!(
                shape.trap_statements.iter().copied().eq(f
                    .statements
                    .iter()
                    .enumerate()
                    .filter_map(|(i, s)| matches!(s, Statement::Trap { .. }).then_some(i))),
                "source trap layout mismatch"
            );
            inline::verify(program, index, &shape.inline_sites)?;
            let inlined = |i| {
                shape
                    .inline_sites
                    .iter()
                    .any(|s| s.statement == i && matches!(s.decision, Decision::Inlined(_)))
            };
            let calls: Vec<_> = f
                .statements
                .iter()
                .enumerate()
                .filter_map(|(i, s)| match s {
                    Statement::Set {
                        value: Rhs::Call { function, .. },
                        ..
                    }
                    | Statement::Return(Rhs::Call { function, .. })
                        if !inlined(i) =>
                    {
                        Some(i64::from(self.functions[*function].start))
                    }
                    _ => None,
                })
                .collect();
            let emitted = graphs[&shape.start]
                .instructions()
                .filter(|x| x.instruction.flow == Flow::Call)
                .filter_map(|x| x.instruction.direct_target());
            ensure!(
                calls.len() == shape.call_sites && emitted.eq(calls),
                "incorrect call layout in {}",
                f.name
            );
            let mut offset = shape.shadow_bytes + 8 * f.slots.len() as u32;
            ensure!(shape.arrays.len() == f.arrays.len(), "array count mismatch");
            for (a, info) in f.arrays.iter().zip(&shape.arrays) {
                ensure!(
                    *a == info.array && info.offset == offset && info.stride == a.stride() as u32,
                    "incorrect array layout in {}",
                    f.name
                );
                offset += a.storage_bytes() as u32;
            }
            ensure!(
                offset == shape.spill_offset
                    && offset + 8 * shape.spills.slots as u32 <= shape.frame_bytes,
                "frame area mismatch"
            );
            ensure!(
                f.name == shape.name
                    && f.statements.len() == shape.statements.len()
                    && shape.statements.windows(2).enumerate().all(|(i, p)| {
                        p[0] < p[1]
                            || (p[0] == p[1]
                                && shape.optimization.is_some()
                                && (inlined(i)
                                    || matches!(
                                        f.statements[i],
                                        Statement::Set {
                                            value: Rhs::Expression { .. },
                                            ..
                                        }
                                    ))
                                && !f.statements.iter().any(|s| match s {
                                    Statement::Jump(j) | Statement::Branch { otherwise: j, .. } => {
                                        *j == i + 1
                                    }
                                    _ => false,
                                }))
                    }),
                "incorrect statement layout in {}",
                f.name
            );
        }
        let function = ir::lift_module(&graphs, layout.start)?;
        let mut branch_blocks = BTreeSet::new();
        let mut guard_blocks = BTreeSet::new();
        let mut block_sizes = BTreeMap::new();
        for g in graphs.values() {
            let layout = &self
                .functions
                .iter()
                .find(|f| f.start == g.range.begin_rva)
                .context("missing layout")?;
            for (i, b) in g.blocks.iter().enumerate() {
                block_sizes.insert(b.begin_rva, b.instructions.len() as u64);
                if b.instructions
                    .last()
                    .is_some_and(|i| i.instruction.flow == Flow::Conditional)
                {
                    if g.blocks.get(i + 1).is_some_and(|next| {
                        next.instructions[0].instruction.flow == Flow::Trap
                            && !layout.statements.contains(&next.begin_rva)
                    }) {
                        guard_blocks.insert(b.begin_rva);
                    } else {
                        branch_blocks.insert(b.begin_rva);
                    }
                }
            }
        }
        let mut memory = ir::Snapshot::default();
        memory.scratch(SP - 4096, 4096)?;
        Ok(Checked {
            program,
            functions: &self.functions,
            function,
            layout,
            branch_blocks,
            guard_blocks,
            block_sizes,
            memory,
        })
    }
}

impl Checked<'_> {
    pub fn function(&self) -> &ir::Function {
        &self.function
    }

    /// Execute only the source model and decoded IR, with bounded guest memory.
    pub fn compare(&self, inputs: &[u64], limit: usize) -> Result<Trial> {
        self.compare_with_budget(
            inputs,
            lang::program::VerificationBudget {
                model_steps: limit,
                ir_steps: 4_000_000,
                ..Default::default()
            },
        )
    }

    pub fn compare_with_budget(
        &self,
        inputs: &[u64],
        limits: lang::program::VerificationBudget,
    ) -> Result<Trial> {
        let expected = self.program.run_with_budget(inputs, limits)?;
        let mut regs = BTreeMap::from([
            (Location::Rsp, SP),
            (Location::ImageBase, 0x140000000),
            (Location::Df, 0),
        ]);
        for (i, loc) in SAVED.into_iter().enumerate() {
            regs.insert(loc, 0x55550000 + i as u64);
        }
        for (i, (&value, slot)) in inputs.iter().zip(&self.program.entry().slots).enumerate() {
            let raw = if slot.ty.word_bits() == lang::Type::U32 {
                value | 0xfedcba9800000000
            } else {
                value
            };
            regs.insert(ir::DirectCall::ABI_INPUTS[i], raw);
        }
        let mut guest = ir::Snapshot::with_sparse_budget(limits.memory_bytes);
        let memory = if self.layout.arrays.iter().any(|a| a.array.buffer.is_some()) {
            guest.scratch(SP - 4096, 4096)?;
            for a in &self.layout.arrays {
                if let Some(buf) = a.array.buffer {
                    if inputs[buf.length] != 0 {
                        guest.map_pattern(
                            inputs[buf.pointer],
                            inputs[buf.length],
                            buf.pattern(),
                        )?;
                    }
                }
            }
            &guest
        } else {
            &self.memory
        };
        let end = self
            .function
            .run_with_memory(&regs, memory, limits.ir_steps)?;
        ensure!(end.return_rva.is_some(), "incomplete generated return");
        for loc in SAVED.into_iter().chain([Location::Rsp, Location::Df]) {
            ensure!(
                end.outputs.get(&loc).and_then(|b| b.concrete(loc.ty())) == Some(regs[&loc]),
                "ABI mismatch for {loc}"
            );
        }
        let result = end.outputs[&Location::Rax]
            .concrete(Type::I64)
            .context("unknown result")?;
        ensure!(
            result == expected.result,
            "return mismatch: {result} versus {}",
            expected.result
        );
        let calls = end.calls.values().sum::<u64>() as usize;
        let branches = self
            .branch_blocks
            .iter()
            .filter_map(|at| end.visits.get(at))
            .sum::<u64>() as usize;
        // Count a specialized path once per physical visit to the
        // caller statement. Each trace already includes all nested calls.
        let mut visits: Vec<Vec<u64>> = self
            .functions
            .iter()
            .map(|layout| {
                layout
                    .statements
                    .iter()
                    .map(|offset| end.visits.get(offset).copied().unwrap_or(0))
                    .collect()
            })
            .collect();
        let (mut inlined_calls, mut folded_branches, mut unrolled_iterations) = (0, 0, 0);
        for layout in self.functions {
            for site in &layout.inline_sites {
                if let Decision::Inlined(trace) = &site.decision {
                    let n = end
                        .visits
                        .get(&layout.statements[site.statement])
                        .copied()
                        .unwrap_or(0);
                    for v in &trace.visits {
                        visits[v.function][v.statement] += n;
                    }
                    inlined_calls += n as usize * trace.calls;
                    folded_branches += n as usize * trace.folded_branches;
                    unrolled_iterations += n as usize * trace.loop_iterations;
                }
            }
        }
        ensure!(
            (calls + inlined_calls, branches + folded_branches)
                == (expected.calls, expected.branches),
            "control-flow counts changed"
        );
        for ((layout, counts), observed) in self.functions.iter().zip(&expected.visits).zip(visits)
        {
            for (i, (&count, n)) in counts.iter().zip(observed).enumerate() {
                ensure!(
                    n == count,
                    "statement visits changed in {} at {i}",
                    layout.name
                );
            }
        }
        let bounds_checks = self
            .guard_blocks
            .iter()
            .filter_map(|at| end.visits.get(at))
            .sum::<u64>() as usize;
        ensure!(
            bounds_checks == expected.bounds_checks,
            "bounds check count changed"
        );
        let mut local_checks = 0;
        let base = SP
            .checked_sub(self.layout.frame_bytes.into())
            .context("invalid frame")?;
        for (slot, value) in self.layout.slots.iter().zip(expected.locals) {
            let Some(n) = value else { continue };
            for (i, byte) in n.to_le_bytes().into_iter().enumerate() {
                let addr = base + u64::from(slot.offset) + i as u64;
                ensure!(
                    end.written.get(&addr).and_then(|b| b.concrete(Type::I8))
                        == Some(u64::from(byte)),
                    "wrong final slot {}",
                    slot.name
                );
            }
            local_checks += 1;
        }
        let mut array_checks = 0;
        for (id, (a, values)) in self.layout.arrays.iter().zip(expected.arrays).enumerate() {
            if let Some(buf) = a.array.buffer {
                let begin = inputs[buf.pointer];
                let limit = begin
                    .checked_add(inputs[buf.length])
                    .context("buffer address wraps")?;
                let model = &expected.buffers[id];
                // Both engines start from the same pattern. Compare the union of
                // model touches and IR writes, including any unexpected store.
                for (&i, &value) in model {
                    let actual = match end.written.get(&(begin + i)) {
                        Some(bits) => bits.concrete(Type::I8).context("unknown buffer output")?,
                        None => u64::from(buf.pattern().at(i)),
                    };
                    ensure!(
                        actual == u64::from(value),
                        "wrong buffer byte {}[{i}]",
                        a.array.name
                    );
                    array_checks += 1;
                }
                for (&addr, bits) in end.written.range(begin..limit) {
                    let i = addr - begin;
                    if !model.contains_key(&i) {
                        ensure!(
                            bits.concrete(Type::I8) == Some(u64::from(buf.pattern().at(i))),
                            "unexpected buffer change {}[{i}]",
                            a.array.name
                        );
                        array_checks += 1;
                    }
                }
                continue;
            }
            for (i, n) in values.into_iter().enumerate() {
                let addr = base + u64::from(a.offset) + i as u64 * u64::from(a.stride);
                for (j, byte) in n
                    .to_le_bytes()
                    .into_iter()
                    .take(a.stride as usize)
                    .enumerate()
                {
                    ensure!(
                        end.written
                            .get(&(addr + j as u64))
                            .and_then(|b| b.concrete(Type::I8))
                            == Some(u64::from(byte)),
                        "wrong final array element {}[{i}]",
                        a.array.name
                    );
                }
                array_checks += 1;
            }
        }
        Ok(Trial {
            model_steps: expected.visits.iter().flatten().sum(),
            ir_steps: end.steps,
            buffer_bytes: expected.buffers.iter().map(BTreeMap::len).sum(),
            inlined_calls,
            folded_branches,
            unrolled_iterations,
            array_checks,
            bounds_checks,
            result,
            calls,
            branches,
            local_checks,
            instructions: end
                .visits
                .iter()
                .map(|(at, n)| self.block_sizes[at] * n)
                .sum(),
            loads: end.loads,
            stores: end.stores,
        })
    }
}
