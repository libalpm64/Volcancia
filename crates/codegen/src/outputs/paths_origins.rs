//! Provenance used only by the last independent stack-read check.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum Exposure {
    #[default]
    Hidden,
    Register(u8),
    Outgoing(i32),
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Origins {
    // A bit is set only for a value derived without using any frame
    // address or load. A join requires that fact on every predecessor.
    external: u16,
    exposure: Exposure,
    // A single caller-owned slot holding the only copy of a frame
    // address passed into this helper. Stop protecting it on first use.
    incoming: Option<i32>,
}

impl Origins {
    pub(super) fn entry(incoming: Option<i32>) -> Self {
        Self {
            external: ARG.iter().fold(0, |mask, r| mask | (1 << r)),
            exposure: Exposure::Hidden,
            incoming,
        }
    }

    pub(super) fn meet(&mut self, other: Self) {
        self.external &= other.external;
        if self.incoming != other.incoming {
            self.incoming = None
        }
        if self.exposure != other.exposure {
            self.exposure = Exposure::Unknown
        }
    }

    fn address(&self, op: Operand) -> bool {
        let Memory {
            base: Some(name),
            index,
            segment: None,
            address_bits: 64,
            ..
        } = op
        else {
            return false;
        };
        [Some(name), index]
            .into_iter()
            .flatten()
            .all(|n| integer_view(n, 64).is_some_and(|(r, _)| self.external & (1 << r) != 0))
    }

    fn independent(&self, op: Operand) -> bool {
        matches!(op, Immediate { .. }) || reg_num(op).is_some_and(|r| self.external & (1 << r) != 0)
    }

    pub(super) fn outgoing(&self, frame: &Frame) -> Option<i32> {
        let Exposure::Outgoing(at) = self.exposure else {
            return None;
        };
        let arg = at.checked_add(frame.size())?;
        (arg >= 32 && arg % 8 == 0 && arg <= 120 && arg + 8 <= frame.usable() as i32)
            .then_some(arg + 8)
    }
    pub(super) fn call(&mut self) -> Option<i32> {
        self.external &= !0x0f07; // RAX, RCX, RDX and R8-R11
        self.exposure = Exposure::Unknown;
        self.incoming
    }

    // Track a stack address made in a volatile, non-argument scratch
    // register and put into exactly one outgoing stack argument. A second
    // use or any opportunity for another copy ends exclusivity.
    fn observe(&mut self, frame: &Frame, i: &Decoded, data: &State) {
        let is_frame = |r: u8| r == 4 || (r == 5 && frame.frame_pointer.is_some());
        let refers = |op: Operand, r: u8| match op {
            Memory { base, index, .. } => [base, index]
                .into_iter()
                .flatten()
                .any(|n| integer_view(n, 64).is_some_and(|(j, _)| j == r as usize)),
            _ => reg_num(op) == Some(r),
        };
        let mut forms_address = false;
        for &op in &i.operands {
            if reg_num(op).is_some_and(is_frame) {
                self.exposure = Exposure::Unknown;
                self.incoming = None;
            }
            if matches!(op, Memory { .. }) && (refers(op, 4) || (is_frame(5) && refers(op, 5))) {
                if i.mnemonic == "lea" {
                    forms_address = true;
                    self.incoming = None;
                } else if let Some(slot) = self.incoming {
                    let Memory { bits, .. } = op else {
                        unreachable!()
                    };
                    if !matches!(data.address(op),Some((STACK,k)) if k.saturating_add(i32::from(bits/8))<=slot || k>=slot+8)
                    {
                        self.incoming = None;
                    }
                }
            }
        }
        self.exposure = match (self.exposure, forms_address, i.operands.as_slice()) {
            (Exposure::Hidden, true, [dst, src])
                if matches!(reg_num(*dst), Some(0 | 10 | 11))
                    && matches!(data.address(*src), Some((STACK, _))) =>
            {
                Exposure::Register(reg_num(*dst).unwrap())
            }
            (_, true, _) => Exposure::Unknown,
            (Exposure::Register(r), false, [dst, src])
                if i.mnemonic == "mov"
                    && reg_num(*src) == Some(r)
                    && matches!(src, Register { bits: 64, .. })
                    && !refers(*dst, r) =>
            {
                match data.address(*dst) {
                    Some((STACK, k)) => Exposure::Outgoing(k),
                    _ => Exposure::Unknown,
                }
            }
            (Exposure::Register(r), false, ops) if ops.iter().any(|&o| refers(o, r)) => {
                Exposure::Unknown
            }
            (Exposure::Outgoing(_), false, _) => Exposure::Unknown,
            (state, false, _) => state,
        };
    }

    pub(super) fn step(&mut self, frame: &Frame, i: &Decoded, data: &State) -> bool {
        self.observe(frame, i, data);
        if slots::identity_barrier(i) {
            return false;
        }
        if i.modifier.is_some() {
            self.external = 0;
            self.exposure = Exposure::Unknown;
            self.incoming = None;
            return false;
        }
        let op = i.mnemonic;
        if matches!(op, "cmp" | "test" | "bt" | "nop" | "endbr64") || i.is_prefetch() {
            return false;
        }
        if matches!(
            op,
            "cbw" | "cwde" | "cdqe" | "cdq" | "cwd" | "cqo" | "div" | "idiv" | "mul"
        ) || (op == "imul" && i.operands.len() == 1)
        {
            if matches!(self.exposure, Exposure::Register(0)) {
                self.exposure = Exposure::Unknown
            }
            self.external &= !5;
            return false;
        }
        let Some((&dst, rest)) = i.operands.split_first() else {
            return false;
        };
        if let Some(r) = reg_num(dst) {
            let keep = matches!(dst, Register { bits: 32 | 64, .. })
                && match (op, rest) {
                    ("lea", [mem]) => self.address(*mem),
                    ("mov" | "movzx" | "movsx" | "movsxd", [src]) => self.independent(*src),
                    ("shl" | "shr" | "sar" | "add" | "sub" | "and" | "or" | "xor", [src]) => {
                        self.independent(dst) && self.independent(*src)
                    }
                    ("inc" | "dec" | "neg" | "not", []) => self.independent(dst),
                    _ => false,
                };
            self.external = (self.external & !(1 << r)) | (u16::from(keep) << r);
            false
        } else {
            self.address(dst)
        }
    }
}

// Propagate possible writes in the opposite direction to argument
// binding. Missing bindings or unknown effects invalidate the whole
// upper bound, even when the callee has some guaranteed outputs.
impl Summary {
    pub(in crate::framed::outputs) fn include_call(
        &mut self,
        child: &Summary,
        frame: &Frame,
        args: &[Option<Pointer>; 16],
    ) {
        let Some(mut all) = self.possible.take() else {
            return;
        };
        let Some(writes) = &child.possible else {
            return;
        };
        let Some(mapped) = provenance::Contract::project(writes, args) else {
            return;
        };
        for (owner, bytes) in mapped {
            for &at in bytes.0.keys() {
                if owner == STACK {
                    if at < -frame.size() || at >= 40 {
                        return;
                    }
                } else {
                    all.insert((owner, at));
                    if all.len() > 1024 {
                        return;
                    }
                }
            }
        }
        self.possible = Some(all);
    }
}
