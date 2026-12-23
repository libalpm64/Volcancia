//! Output contracts inferred only from declared x64 import slots. Keep
//! the actual call opaque, including all effects outside the named fields.
use super::*;

#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
enum When {
    NormalReturn,
    EaxZero,
    EaxNonzero,
    HandleValid,
}

#[derive(Debug, Serialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct ImportOutput {
    site: u32,
    slot: u32,
    symbol: String,
    argument: u8,
    when: When,
    extent: i32,
    fields: &'static [(i32, i32)],
}

impl ImportOutput {
    fn contract(site: u32, slot: u32, symbol: &str) -> Option<Self> {
        use When::*;
        let (dll, name) = symbol.split_once('!')?;
        let dll = dll.to_ascii_lowercase();
        let (argument, when, extent, fields): (u8, When, i32, &'static [(i32, i32)]) =
            match dll.as_str() {
                "kernel32.dll" => match name {
                    // Windows x64, valid output buffer. Only the processor
                    // count is needed from SYSTEM_INFO.
                    "FindFirstFileA" => (2, HandleValid, 320, &[(0, 4)]),
                    "FindNextFileA" => (2, EaxNonzero, 320, &[(0, 4)]),
                    "GetSystemInfo" => (1, NormalReturn, 48, &[(32, 36)]),
                    "QueryPerformanceCounter" | "QueryPerformanceFrequency" => {
                        (1, NormalReturn, 8, &[(0, 8)])
                    }
                    _ => return None,
                },
                "api-ms-win-crt-filesystem-l1-1-0.dll" | "ucrtbase.dll" => match name {
                    // Do not credit struct padding, reserved fields or the
                    // variable length file name in the search result.
                    "_stat64" | "_fstat64" => (2, EaxZero, 56, &[(6, 8), (24, 32), (40, 48)]),
                    "_stat64i32" | "_fstat64i32" => (2, EaxZero, 48, &[(6, 8), (20, 24), (32, 40)]),
                    "_findfirst64" => (2, HandleValid, 304, &[(0, 4), (8, 40)]),
                    "_findnext64" => (2, EaxZero, 304, &[(0, 4), (8, 40)]),
                    _ => return None,
                },
                _ => return None,
            };
        Some(Self {
            site,
            slot,
            symbol: symbol.to_string(),
            argument,
            when,
            extent,
            fields,
        })
    }

    pub(super) fn detect(image: &Analyzer<'_>, block: &cfg::Block) -> Option<Self> {
        let (call, prior) = block.instructions.split_last()?;
        let inst = &call.instruction;
        if inst.flow != Flow::Call || inst.modifier.is_some() {
            return None;
        }
        if let Some(target) = inst.direct_target() {
            let (slot, symbol) = library::import_slot(image, u32::try_from(target).ok()?)?;
            return Self::contract(call.rva, slot, symbol);
        }
        let (pc, op) = match inst.operands.as_slice() {
            [mem @ Memory { .. }] => (call, *mem),
            [reg @ Register { bits: 64, .. }] => {
                // Same block, adjacent load, exact full register.
                let mov = prior.last()?;
                let [dst, mem] = mov.instruction.operands.as_slice() else {
                    return None;
                };
                if mov.instruction.mnemonic != "mov"
                    || mov.instruction.modifier.is_some()
                    || dst != reg
                {
                    return None;
                }
                (mov, *mem)
            }
            _ => return None,
        };
        let base_mem!("rip", displacement, 64) = op else {
            return None;
        };
        let slot = pc
            .rva
            .checked_add(u32::from(pc.instruction.len))?
            .checked_add_signed(displacement)?;
        Self::contract(call.rva, slot, image.imports().get(&slot)?)
    }

    pub(super) fn extent(&self) -> i32 {
        self.extent
    }

    pub(super) fn argument(&self) -> usize {
        usize::from(self.argument - 1)
    }

    /// The low 32 bits of a CRT status do not constrain high RAX.
    pub(super) fn cases(&self) -> Vec<(Option<Predicate>, bool, Bytes)> {
        let bytes = self
            .fields
            .iter()
            .flat_map(|&(a, b)| (a..b).map(|i| (self.argument - 1, i)))
            .collect();
        let (width, rhs, success) = match self.when {
            When::NormalReturn => return vec![(None, true, bytes)],
            When::EaxZero => (32, 0, true),
            When::EaxNonzero => (32, 0, false),
            When::HandleValid => (64, u64::MAX, false),
        };
        let key = Some(Predicate {
            place: Place::Register(0),
            width,
            rhs,
        });
        let failure = Some(Predicate {
            place: Place::Register(0),
            width,
            rhs: if self.when == When::EaxZero {
                u64::from(u32::MAX)
            } else {
                rhs
            },
        });
        vec![(key, success, bytes), (failure, true, Bytes::new())]
    }
}

impl Path {
    /// MOV can transport a known inequality through a stack temporary.
    /// A partial copy must never propagate a wider comparison.
    pub(super) fn copy_fact(&self, i: &Decoded) -> Option<(Predicate, bool)> {
        let [dst, src] = i.operands.as_slice() else {
            return None;
        };
        if i.mnemonic != "mov" {
            return None;
        }
        let from = self.place(*src)?;
        let to = self.place(*dst)?;
        let width = conditions::operand_bits(*src)?.min(conditions::operand_bits(*dst)?);
        self.facts.iter().find_map(|(key, &value)| {
            (key.place == from && key.width <= width)
                .then_some((Predicate { place: to, ..*key }, value))
        })
    }

    pub(super) fn setcc(&self, i: &Decoded, cond: Option<Condition>) -> Option<(Predicate, bool)> {
        let want = match i.mnemonic {
            "sete" => true,
            "setne" => false,
            _ => return None,
        };
        let [dst @ Register { bits: 8, .. }] = i.operands.as_slice() else {
            return None;
        };
        let equal = match cond? {
            Condition::Compare(w, a, b) => Status::compare("je", w, a, b)?,
            Condition::Equal(bit) => bit,
            _ => return None,
        };
        Some((
            Predicate {
                place: self.place(*dst)?,
                width: 8,
                rhs: u64::from(want == equal),
            },
            true,
        ))
    }
}

impl ReadProof {
    /// Definite initialization is monotone on ordinary returns. If the
    /// full traversal failed, salvage immediate stores that must execute
    /// before the first transfer. Never reuse partial traversal state or
    /// infer a bounded clobber set from this prefix.
    pub(super) fn entry_stores(
        &mut self,
        g: &cfg::Graph,
        frame: &Frame,
        inputs: Inputs,
    ) -> Option<Summary> {
        let start = g.range.begin_rva;
        let b = g
            .blocks
            .iter()
            .find(|b| b.instructions.first().is_some_and(|i| i.rva == start))?;
        let mut state = State::entry(frame);
        let mut bytes = Bytes::new();
        let mut local = BTreeSet::new();
        for item in b.instructions.iter().skip(frame.prologue.len()).take(32) {
            let i = &item.instruction;
            if i.flow != Flow::Next
                || i.modifier.is_some()
                || !matches!(i.mnemonic, "mov" | "lea" | "movzx" | "movsx" | "movsxd")
            {
                break;
            }
            let address = match i.operands.as_slice() {
                [dst @ Memory { bits, .. }, Immediate { .. }]
                    if i.mnemonic == "mov" && matches!(bits, 8 | 16 | 32 | 64) =>
                {
                    state.address(*dst).map(|(arg, off)| (arg, off, bits / 8))
                }
                _ => None,
            };
            if state.step(frame, i, &mut local).is_err() {
                break;
            }
            if let Some((arg, off, len)) = address
                && arg != STACK
                && off >= 0
                && let Some(end) = off.checked_add(i32::from(len))
                && inputs.stack[arg as usize].is_some()
                && inputs.available[arg as usize].is_some_and(|n| end <= n)
            {
                self.entry_writes
                    .insert((start, item.rva, arg + 1, off, len));
                bytes.extend((off..end).map(|k| (arg, k)));
            }
        }
        if bytes.is_empty() {
            return None;
        }
        let mut out = Summary::default();
        out.cases.insert(None, bytes);
        Some(out)
    }
}
