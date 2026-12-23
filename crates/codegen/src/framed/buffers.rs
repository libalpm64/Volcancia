//! Infer conditional argument-memory contracts. Only full-width copies and
//! exact stack reloads propagate pointer identity. Every incoming path must
//! agree on both the argument and the displacement.
use super::*;
use Operand::*;

const ARG_REGS: [u8; 4] = [1, 2, 8, 9];
const MAX_BYTES: u32 = 4096;

#[derive(Debug, Default, Serialize)]
pub struct Buffer {
    pub bytes: u32,
    pub writable: bool,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
struct Pointer {
    argument: u8,
    offset: i32,
}

impl Pointer {
    fn shifted(self, displacement: i32) -> Option<Self> {
        Some(Self {
            offset: self.offset.checked_add(displacement)?,
            ..self
        })
    }

    fn require(self, needs: &mut BTreeMap<u8, Buffer>, size: u32, write: bool) -> Result<()> {
        let end = u32::try_from(self.offset)
            .ok()
            .and_then(|n| n.checked_add(size))
            .filter(|&n| n <= MAX_BYTES)
            .context("argument buffer outside bounds")?;
        let buf = needs.entry(self.argument).or_default();
        buf.bytes = buf.bytes.max(end);
        buf.writable |= write;
        Ok(())
    }
}

#[derive(Clone, Default)]
struct State {
    regs: [Option<Pointer>; 16],
    spills: BTreeMap<i32, Pointer>,
}

impl State {
    fn meet(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (reg, incoming) in self.regs.iter_mut().zip(other.regs) {
            if reg.is_some() && *reg != incoming {
                *reg = None;
                changed = true;
            }
        }
        let before = self.spills.len();
        self.spills.retain(|k, v| other.spills.get(k) == Some(v));
        changed || self.spills.len() != before
    }

    fn transfer(
        &mut self,
        i: &Decoded,
        slot: Option<&Access>,
        needs: &mut BTreeMap<u8, Buffer>,
    ) -> Result<()> {
        if i.flow != Flow::Next || i.mnemonic == "nop" || i.is_prefetch() {
            return Ok(());
        }
        let ops = i.operands.as_slice();
        let compare = matches!(i.mnemonic, "cmp" | "test");
        let implicit = i.mnemonic == "imul" && ops.len() == 1;
        if slot.is_none()
            && let Some(mem) = slots::memory_operand(i)
        {
            let base_mem!(base, displacement, bits) = mem else {
                bail!("unsupported buffer address")
            };
            let (n, _) = integer_view(base, 64).context("image or special address")?;
            let ptr = self.regs[n].context("unproven pointer base")?;
            ptr.shifted(displacement)
                .context("buffer offset overflow")?
                .require(
                    needs,
                    u32::from(bits / 8),
                    ops.first() == Some(&mem) && !compare && !implicit,
                )?;
        }
        let copy = match (i.mnemonic, ops) {
            (
                "add" | "sub",
                [
                    dst @ Register { bits: 64, .. },
                    Immediate {
                        raw, encoded_bits, ..
                    },
                ],
            ) => {
                let delta = match encoded_bits {
                    8 => Some(i32::from(*raw as i8)),
                    32 => Some(*raw as i32),
                    _ => None,
                };
                let offset = delta.and_then(|d| {
                    if i.mnemonic == "sub" {
                        d.checked_neg()
                    } else {
                        Some(d)
                    }
                });
                reg_num(*dst)
                    .and_then(|n| self.regs[n as usize])
                    .and_then(|p| p.shifted(offset?))
            }
            ("mov", [_, src @ Register { bits: 64, .. }]) => {
                reg_num(*src).and_then(|n| self.regs[n as usize])
            }
            ("mov", [_, Memory { bits: 64, .. }]) => {
                slot.and_then(|s| self.spills.get(&s.entry_offset).copied())
            }
            (
                "lea",
                [
                    Register { bits: 64, .. },
                    Memory {
                        base: Some(base),
                        index: None,
                        address_bits: 64,
                        displacement,
                        ..
                    },
                ],
            ) => integer_view(base, 64)
                .and_then(|(n, _)| self.regs[n])
                .and_then(|p| p.shifted(*displacement)),
            _ => None,
        };
        if let Some(s) = slot
            && s.write
        {
            let end = s.entry_offset + i32::from(s.bytes);
            self.spills
                .retain(|&k, _| k + 8 <= s.entry_offset || k >= end);
            if s.bytes == 8
                && let Some(p) = copy
            {
                self.spills.insert(s.entry_offset, p);
            }
        }
        if implicit {
            self.regs[0] = None;
            self.regs[2] = None;
        } else if i.mnemonic == "cdqe" {
            self.regs[0] = None;
        } else if !compare && let Some(dst) = ops.first().and_then(|op| reg_num(*op)) {
            self.regs[dst as usize] = copy;
        }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct Requirements {
    pub buffers: BTreeMap<u8, Buffer>,
    pub length_limits: BTreeMap<u8, u32>,
}

const DYNAMIC_LIMIT: u32 = 256;

impl Body {
    /// Validate numeric input requirements before a conditional replay.
    /// Memory mapping, permissions and disjointness from stack storage are
    /// separate obligations of the caller.
    pub fn check_arguments(&self, inputs: &BTreeMap<Location, u64>) -> Result<()> {
        let argument = |arg: u8| -> Result<u64> {
            let &reg = ARG_REGS
                .get(arg as usize)
                .context("invalid argument index")?;
            inputs
                .get(&Location::GPRS[reg as usize])
                .copied()
                .context("missing argument")
        };
        for (&arg, &limit) in &self.length_limits {
            ensure!(
                argument(arg)? <= u64::from(limit),
                "memory count exceeds contract"
            );
        }
        let mut spans = Vec::new();
        for (&arg, buf) in &self.buffers {
            let start = argument(arg)?;
            let end = start
                .checked_add(u64::from(buf.bytes))
                .context("buffer wraps")?;
            if self.disjoint_buffers {
                ensure!(
                    spans.iter().all(|&(lo, hi)| end <= lo || start >= hi),
                    "overlapping copy arguments"
                );
                spans.push((start, end));
            }
        }
        Ok(())
    }
}

fn limit(limits: &mut BTreeMap<u8, u32>, source: Option<Pointer>, bound: u32) -> Result<()> {
    let arg = source
        .filter(|p| p.offset == 0)
        .context("unproven import length")?
        .argument;
    limits
        .entry(arg)
        .and_modify(|v| *v = (*v).min(bound))
        .or_insert(bound);
    Ok(())
}

pub(super) fn infer(
    f: &Function,
    frame: &Frame,
    args: &BTreeMap<u32, u8>,
    done: &BTreeMap<u32, Body>,
    events: &BTreeMap<u32, Vec<Access>>,
    code: &BTreeMap<u32, &[cfg::Located]>,
    imports: &BTreeMap<u32, MemoryCall>,
) -> Result<Requirements> {
    let root = f.range.begin_rva;
    let mut entry = State::default();
    for (arg, &reg) in ARG_REGS.iter().take(args[&root] as usize).enumerate() {
        entry.regs[reg as usize] = Some(Pointer {
            argument: arg as u8,
            offset: 0,
        });
    }
    let slots = events
        .values()
        .flatten()
        .map(|s| (s.source_rva, s))
        .collect::<BTreeMap<_, _>>();
    let mut flow = Worklist::new(root, entry, State::meet);
    let mut needs = BTreeMap::new();
    let mut length_limits = BTreeMap::new();
    let mut budget = 131072usize;
    while let Some(at) = flow.pop() {
        budget = budget
            .checked_sub(1 + code[&at].len())
            .context("buffer dataflow limit")?;
        let mut state = flow.state(at);
        for loc in code[&at] {
            state.transfer(&loc.instruction, slots.get(&loc.rva).copied(), &mut needs)?;
        }
        let exit = &f.blocks[&at].exit;
        if let Exit::Call { site } = exit {
            let mut returned = None;
            if let Some(call) = imports.get(&f.blocks[&at].exit_rva) {
                returned = state.regs[1];
                let bytes = match call.bytes {
                    Some(n) => n,
                    None => {
                        limit(&mut length_limits, state.regs[8], DYNAMIC_LIMIT)?;
                        DYNAMIC_LIMIT
                    }
                };
                if bytes != 0 {
                    let dst = returned.context("unproven import destination")?;
                    dst.require(&mut needs, bytes, true)?;
                    if call.import.routine == ir::MemoryRoutine::Memcpy {
                        let src = state.regs[2].context("unproven import source")?;
                        src.require(&mut needs, bytes, false)?;
                        ensure!(
                            src.argument != dst.argument
                                || src.offset.abs_diff(dst.offset) >= bytes,
                            "overlapping memcpy ranges"
                        );
                    }
                }
            } else {
                let callee = &done[&site.target_rva];
                for (&arg, &bound) in &callee.length_limits {
                    limit(
                        &mut length_limits,
                        state.regs[ARG_REGS[arg as usize] as usize],
                        bound,
                    )?;
                }
                let mut used = BTreeSet::new();
                for (&argument, buf) in &callee.buffers {
                    let reg = ARG_REGS[argument as usize];
                    let ptr = state.regs[reg as usize].context("unproven callee buffer")?;
                    ensure!(
                        !callee.disjoint_buffers || used.insert(ptr.argument),
                        "callee copy buffers may alias"
                    );
                    ptr.require(&mut needs, buf.bytes, buf.writable)?;
                }
            }
            for n in [0, 1, 2, 8, 9, 10, 11] {
                state.regs[n] = None;
            }
            state.regs[0] = returned;
            let end = -frame.size() + 8 * i32::from(args[&site.target_rva].max(4));
            state.spills.retain(|&k, _| k >= end);
        }
        for edge in exit.edges(None) {
            flow.send(edge.rva, &state);
        }
    }
    ensure!(
        length_limits.keys().all(|arg| !needs.contains_key(arg)),
        "length aliases pointer argument"
    );
    Ok(Requirements {
        buffers: needs,
        length_limits,
    })
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_buffers.rs"]
mod tests;
