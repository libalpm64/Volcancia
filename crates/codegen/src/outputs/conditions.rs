//! Return-sensitive write sets. A missing return value overlaps every test.
//! Only observations on the selected CFG edge can make a conditional write usable.
use super::*;
use std::sync::Arc;

pub(super) type Cases = BTreeMap<Option<u64>, Bytes>;

fn mask(bits: u16) -> u64 {
    u64::MAX >> (64 - bits)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Word {
    Constant(u64),
    Result(u16),
}
impl Word {
    fn truncate(self, bits: u16) -> Self {
        match self {
            Self::Constant(x) => Self::Constant(x & mask(bits)),
            Self::Result(n) => Self::Result(n.min(bits)),
        }
    }
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Guard {
    pub branch_rva: u32,
    pub successor_rva: u32,
    pub taken: bool,
    pub condition: &'static str,
    pub compare_bits: u16,
    pub result_bits: u16,
    pub rhs: u64,
    pub compatible_returns: Vec<Option<u64>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Test {
    width: u16,
    result: u16,
    rhs: u64,
}

impl Test {
    fn taken(self, op: &str, x: u64) -> Option<bool> {
        let a = x & mask(self.result);
        let b = self.rhs & mask(self.width);
        let sign = 1u64 << (self.width - 1);
        let (sa, sb) = (a ^ sign, b ^ sign);
        Some(match op {
            "je" => a == b,
            "jne" => a != b,
            "ja" => a > b,
            "jae" => a >= b,
            "jb" => a < b,
            "jbe" => a <= b,
            "jg" => sa > sb,
            "jge" => sa >= sb,
            "jl" => sa < sb,
            "jle" => sa <= sb,
            "js" => a.wrapping_sub(b) & sign != 0,
            "jns" => a.wrapping_sub(b) & sign == 0,
            _ => return None,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Pending {
    site: u32,
    target: u32,
    cases: Cases,
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Status {
    regs: [Option<Word>; 16],
    spills: BTreeMap<i32, (u16, Word)>,
    test: Option<Test>,
    pending: Option<Arc<Pending>>,
}

pub(super) fn operand_bits(op: Operand) -> Option<u16> {
    match op {
        Operand::Register {
            bits: bits @ (8 | 16 | 32 | 64),
            ..
        }
        | Operand::Memory {
            bits: bits @ (8 | 16 | 32 | 64),
            ..
        } => Some(bits),
        _ => None,
    }
}

impl Status {
    pub(super) fn bind(&mut self, index: usize, value: Option<u64>) {
        self.regs[index] = value.map(Word::Constant);
    }

    pub(super) fn restore_disjoint(&mut self, old: &Self, at: i32, size: i32) {
        for (&k, &(bits, value)) in &old.spills {
            if k.saturating_add(i32::from(bits / 8)) <= at || k >= at.saturating_add(size) {
                self.spills.insert(k, (bits, value));
            }
        }
    }

    /// Copy only whole constant spills outside the outgoing area and
    /// disjoint from every possible byte written by the callee.
    pub(super) fn preserve_spills(&mut self, old: &Self, floor: i32, changes: &BTreeSet<i32>) {
        for (&at, &(bits, val)) in &old.spills {
            let Some(end) = at.checked_add(i32::from(bits / 8)) else {
                continue;
            };
            if at >= floor
                && end <= 40
                && matches!(val, Word::Constant(_))
                && changes.range(at..end).next().is_none()
            {
                self.spills.insert(at, (bits, val));
            }
        }
    }

    pub(super) fn preserve_homes(&mut self, old: &Self) {
        for (&at, &(bits, val)) in &old.spills {
            if at >= 8 && at <= 40 - i32::from(bits / 8) && matches!(val, Word::Constant(_)) {
                self.spills.insert(at, (bits, val));
            }
        }
    }

    pub(super) fn number(&self, op: Operand, addr: Option<Pointer>) -> Option<u64> {
        match self.read(op, addr)? {
            Word::Constant(n) => Some(n),
            _ => None,
        }
    }

    pub(super) fn compare(op: &str, width: u16, a: u64, rhs: u64) -> Option<bool> {
        Test {
            width,
            result: width,
            rhs,
        }
        .taken(op, a)
    }

    pub(super) fn constant(&self, index: usize) -> Option<u64> {
        if let Some(Word::Constant(n)) = self.regs[index] {
            Some(n)
        } else {
            None
        }
    }

    pub(super) fn key(&self) -> Option<Word> {
        self.regs[0]
    }
    pub(super) fn meet(&mut self, other: &Self) {
        if self.pending != other.pending {
            self.pending = None;
        }
        if self.test != other.test {
            self.test = None;
        }
        for (a, b) in self.regs.iter_mut().zip(other.regs) {
            if *a != b {
                *a = None;
            }
        }
        self.spills.retain(|k, v| other.spills.get(k) == Some(v));
    }

    fn read(&self, op: Operand, addr: Option<Pointer>) -> Option<Word> {
        match op {
            Operand::Immediate {
                raw,
                encoded_bits,
                sign_extended,
            } => {
                let shift = 64 - encoded_bits;
                Some(Word::Constant(if sign_extended {
                    (((raw << shift) as i64) >> shift) as u64
                } else {
                    raw
                }))
            }
            Operand::Register { name, bits } => {
                let (r, offset) = integer_view(name, bits)?;
                if offset != 0 {
                    return None;
                }
                Some(self.regs[r]?.truncate(bits))
            }
            Operand::Memory { .. } => {
                let (STACK, at) = addr? else { return None };
                let (bits, value) = self.spills.get(&at)?;
                let n = operand_bits(op)?;
                (*bits >= n).then(|| value.truncate(n))
            }
            _ => None,
        }
    }

    pub(super) fn step(&mut self, i: &Decoded, dst_ptr: Option<Pointer>, src_ptr: Option<Pointer>) {
        self.transfer(i, dst_ptr, src_ptr, None);
    }

    pub(super) fn transfer(
        &mut self,
        i: &Decoded,
        dst_ptr: Option<Pointer>,
        src_ptr: Option<Pointer>,
        computed: Option<u64>,
    ) {
        use Operand::*;
        let op = i.mnemonic;
        if i.is_prefetch() || matches!(op, "nop" | "endbr64" | "vzeroupper") {
            return;
        }
        if !matches!(op, "mov" | "movzx" | "movsx" | "movsxd" | "lea") {
            self.test = None
        }
        if matches!(op, "cdqe" | "cwde" | "cbw") {
            self.regs[0] = None;
            return;
        }
        if matches!(op, "cdq" | "cqo" | "cwd") {
            self.regs[2] = None;
            return;
        }
        if matches!(op, "div" | "idiv" | "mul") || (op == "imul" && i.operands.len() == 1) {
            self.regs[0] = None;
            self.regs[2] = None;
            return;
        }
        let Some((&dst, rest)) = i.operands.split_first() else {
            return;
        };
        if matches!(op, "test" | "cmp" | "bt") {
            if let [rhs] = rest
                && let Some(Word::Result(result)) = self.read(dst, dst_ptr)
                && let Some(width) = operand_bits(dst)
            {
                let rhs = match op {
                    "test" if dst == *rhs => 0,
                    "cmp" => match self.read(*rhs, src_ptr) {
                        Some(Word::Constant(n)) => n & mask(width),
                        _ => return,
                    },
                    _ => return,
                };
                self.test = Some(Test { result, width, rhs });
            }
            return;
        }
        let value = computed.map(Word::Constant).or_else(|| match (op, rest) {
            ("mov" | "movzx", [src]) => self.read(*src, src_ptr),
            ("xor" | "sub", [src]) if *src == dst => Some(Word::Constant(0)),
            _ => None,
        });
        match dst {
            Register { bits, .. } => {
                if let Some(r) = reg_num(dst) {
                    self.regs[r as usize] = value
                        .filter(|_| matches!(bits, 32 | 64))
                        .map(|x| x.truncate(bits))
                }
            }
            Memory { bits, .. } => {
                let Some((STACK, at)) = dst_ptr else {
                    self.spills.clear();
                    return;
                };
                let end = at.saturating_add(i32::from(bits / 8));
                self.spills.retain(|&k, (width, _)| {
                    k >= end || k.saturating_add(i32::from(*width / 8)) <= at
                });
                if let Some(v) = value
                    && operand_bits(dst).is_some()
                {
                    self.spills.insert(at, (bits, v.truncate(bits)));
                }
            }
            _ => {}
        }
    }

    pub(super) fn after_call(site: u32, target: u32, cases: Cases) -> Self {
        let mut status = Self::default();
        if !cases.is_empty() {
            status.pending = Some(Arc::new(Pending {
                site,
                target,
                cases,
            }));
            status.regs[0] = Some(Word::Result(64));
        }
        status
    }

    pub(super) fn returns(&self, outputs: &Bytes, cases: &mut Cases) {
        let mut include = |value, bytes: Bytes| {
            cases
                .entry(value)
                .and_modify(|prev| prev.retain(|b| bytes.contains(b)))
                .or_insert(bytes);
        };
        match (self.regs[0], self.pending.as_deref()) {
            (Some(Word::Constant(n)), _) => include(Some(n), outputs.clone()),
            (Some(Word::Result(width)), Some(pending)) => {
                for (v, extra) in &pending.cases {
                    let mut combined = outputs.clone();
                    combined.extend(extra.iter().copied().filter(|(base, _)| *base != STACK));
                    include(v.map(|x| x & mask(width)), combined);
                }
            }
            _ => include(None, outputs.clone()),
        }
    }

    pub(super) fn on_edge(
        &self,
        last: &cfg::Located,
        dest: u32,
        taken: bool,
    ) -> Option<(u32, u32, Guard, Bytes)> {
        let test = self.test?;
        let pending = self.pending.as_deref()?;
        let mut compatible_returns = Vec::new();
        let mut common: Option<Bytes> = None;
        let op = last.instruction.mnemonic;
        for (&value, bytes) in &pending.cases {
            if let Some(n) = value
                && test.taken(op, n)? != taken
            {
                continue;
            }
            compatible_returns.push(value);
            if let Some(prior) = &mut common {
                prior.retain(|byte| bytes.contains(byte))
            } else {
                common = Some(bytes.clone())
            }
        }
        let bytes = common?;
        if bytes.is_empty() {
            return None;
        }
        let guard = Guard {
            branch_rva: last.rva,
            successor_rva: dest,
            taken,
            condition: op,
            compare_bits: test.width,
            result_bits: test.result,
            rhs: test.rhs,
            compatible_returns,
        };
        Some((pending.site, pending.target, guard, bytes))
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/outputs_conditions.rs"]
mod tests;
