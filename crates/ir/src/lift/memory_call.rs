//! Conditional Windows x64 effects, only for opt-in module lifting.
//! The three block labels are synthetic positions inside the six-byte thunk.
//! The memory trace is the abstract byte order, not a CRT implementation trace.
use super::*;
use Type::{I1, I8, I64};

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum MemoryRoutine {
    Memset,
    Memcpy,
}

impl MemoryRoutine {
    pub(super) fn model(self, at: u32) -> Result<Function> {
        let end = at.checked_add(6).context("import span wraps")?;
        let mut b = Builder {
            rva: at,
            ..Builder::default()
        };
        let mut blocks = BTreeMap::new();
        let mut finish = |b: &mut Builder, exit| {
            blocks.insert(
                b.rva,
                Block {
                    params: std::mem::take(&mut b.params),
                    definitions: std::mem::take(&mut b.definitions),
                    exit_rva: b.rva,
                    exit,
                },
            );
            b.state.clear();
            b.rva += 1;
        };
        let done = |ptr| Target {
            rva: at + 2,
            arguments: Bindings::from([(Rax, ptr)]),
        };
        let step = |base, dst, src, n| Target {
            rva: at + 1,
            arguments: Bindings::from([(Rax, base), (Rcx, dst), (Rdx, src), (R8, n)]),
        };
        let dst = b.read(Rcx);
        let src = b.read(Rdx);
        let n = b.read(R8);
        let zero = b.constant(I64, 0);
        let empty = b.binary(I1, Binary::Eq, n, zero);
        finish(
            &mut b,
            Exit::Branch {
                condition: empty,
                taken: done(dst),
                otherwise: step(dst, dst, src, n),
            },
        );

        let base = b.read(Rax);
        let dst = b.read(Rcx);
        let src = b.read(Rdx);
        let n = b.read(R8);
        let byte = match self {
            Self::Memset => b.emit(
                I8,
                Op::Extract {
                    source: src,
                    offset: 0,
                },
            ),
            Self::Memcpy => b.emit(
                I8,
                Op::Load {
                    address: src,
                    alignment: 1,
                    range: RangeTag::ProgramVisible,
                    forwarded_from: None,
                },
            ),
        };
        b.emit(
            I8,
            Op::Store {
                address: dst,
                source: byte,
                alignment: 1,
                range: RangeTag::ProgramVisible,
            },
        );
        let one = b.constant(I64, 1);
        let dst = b.binary(I64, Binary::Add, dst, one);
        let src = if self == Self::Memcpy {
            b.binary(I64, Binary::Add, src, one)
        } else {
            src
        };
        let last = b.binary(I1, Binary::Eq, n, one);
        let next = b.binary(I64, Binary::Sub, n, one);
        finish(
            &mut b,
            Exit::Branch {
                condition: last,
                taken: done(base),
                otherwise: step(base, dst, src, next),
            },
        );

        let mut outputs = Bindings::from([(Rax, b.read(Rax))]);
        for reg in [Rcx, Rdx, R8, R9, R10, R11]
            .into_iter()
            .chain(Location::FLAGS)
        {
            let v = if reg == Df {
                b.constant(I1, 0)
            } else {
                b.emit(reg.ty(), Op::Undefined)
            };
            outputs.insert(reg, v);
        }
        finish(&mut b, Exit::Return { outputs });
        Ok(Function {
            range: cfg::CodeRange {
                begin_rva: at,
                end_rva: end,
                unwind_rva: None,
            },
            origin: cfg::Origin::ImportThunk,
            blocks,
        })
    }
}

// Do not relax the recorded-callee rule for arbitrary inferred bodies.
pub(crate) fn canonical_contract(f: &Function) -> bool {
    if f.origin != cfg::Origin::ImportThunk || f.range.unwind_rva.is_some() || f.blocks.len() != 3 {
        return false;
    }
    [MemoryRoutine::Memset, MemoryRoutine::Memcpy]
        .into_iter()
        .any(|routine| {
            let Ok(model) = routine.model(f.range.begin_rva) else {
                return false;
            };
            f.range.end_rva == model.range.end_rva
                && model.blocks.iter().all(|(at, b)| {
                    let Some(actual) = f.blocks.get(at) else {
                        return false;
                    };
                    actual.params == b.params
                        && actual.exit_rva == b.exit_rva
                        && actual.definitions == b.definitions
                        && match (&actual.exit, &b.exit) {
                            (
                                Exit::Branch {
                                    condition: c,
                                    taken: t,
                                    otherwise: o,
                                },
                                Exit::Branch {
                                    condition: cc,
                                    taken: tt,
                                    otherwise: oo,
                                },
                            ) => c == cc && t == tt && o == oo,
                            (Exit::Return { outputs: x }, Exit::Return { outputs: y }) => x == y,
                            _ => false,
                        }
                })
        })
}

#[cfg(test)]
#[path = "../../../../tests/unit/ir/lift_memory_call.rs"]
mod tests;
