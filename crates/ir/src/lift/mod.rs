//! Lower reachable ordinary integer code. Unsupported effects fail at
//! their original RVA. No branch follows a guessed address or calls native code.
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use anyhow::{Context, Result, bail, ensure};

use super::{
    Binary, Bindings, Block, Definition, DirectCall, Exit, Function, Location, MAX_CALL_DEPTH, Op,
    Target, Type, Value,
};
use super::{Frontier, FrontierKind, MAX_RECURSION, RangeTag, TargetExpr, Transfer, UnknownTarget};
use crate::cfg::{self, EdgeKind, Graph, Resolution};
use crate::x64::{self, Decoded, Flow, Operand};
use Location::*;

use super::bundle::{FlagDemand, FlagKind, flag_plan};
mod bits;
mod flags;
pub use flags::{FlagEffect, FlagFlow, FlagOrigin, FlagWrite};
mod integer;
mod memory_call;
pub use memory_call::MemoryRoutine;
pub(super) use memory_call::canonical_contract;
pub(super) mod point;
pub use point::{Phase, PointValue, StatePoint, lift_at_point};
mod vector;

// LAHF and SAHF transfer exactly these five bits. OF has its own producer.
pub(super) const STATUS_BYTE: [(Location, u8); 5] = [(Cf, 0), (Pf, 2), (Af, 4), (Zf, 6), (Sf, 7)];

#[derive(Debug)]
pub struct LockedOperation {
    pub rva: u32,
    pub mnemonic: &'static str,
}
impl std::fmt::Display for LockedOperation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "unsupported LOCK modifier at {:#x} (lock {})",
            self.rva, self.mnemonic
        )
    }
}
impl std::error::Error for LockedOperation {}

use super::{Finding, FindingKind, FindingSite};

const MAX_INSTRUCTIONS: usize = 8192;
const MAX_ANALYSIS_INSTRUCTIONS: usize = 32_768;
const MAX_CALL_SITES: usize = 128;

// The integer model tracks six status flags and the string direction.
const STACK_FLAGS: [(Location, u8); 7] = [
    (Cf, 0),
    (Pf, 2),
    (Af, 4),
    (Zf, 6),
    (Sf, 7),
    (Df, 10),
    (Of, 11),
];

/// Limit repeated entries along a single active path. Ordinary calls have
/// a separate depth budget so an acyclic prefix cannot consume this limit.
#[derive(Clone, Copy, Debug)]
pub struct LiftOptions {
    pub max_recursion_depth: usize,
}

impl Default for LiftOptions {
    fn default() -> Self {
        Self {
            max_recursion_depth: 2,
        }
    }
}

// Budget the complete tree, including repeated call sites. Never use a
// candidate boundary or an import address as evidence of a callee body.
#[derive(Default)]
struct Linker<'a, 'pe> {
    analyzer: Option<&'a cfg::Analyzer<'pe>>,
    module: Option<&'a BTreeMap<u32, Graph>>,
    contracts: Option<&'a BTreeMap<u32, MemoryRoutine>>,
    path: Vec<u32>,
    options: LiftOptions,
    sites: usize,
    instructions: usize,
    large_root: bool,
    survey: bool,
    independent: bool,
    processor: bool,
    slot_effects: bool,
    // Oversized analysis roots get only independently verified leaves.
    // Cache within one image and charge every attachment, even on a hit.
    leaf_budget: Option<usize>,
    leaves: BTreeMap<u32, Result<(usize, Function), String>>,
    // Only the requested root gets a log. Callees have different SSA namespaces.
    flags: Option<flags::Recorder>,
    point: Option<point::Capture>,
}

/// Only actual condition reads count as dependencies. Other already available
/// flags at this site can be checked against a fixture without forcing reads.
#[derive(Default)]
pub(super) struct BranchFlags {
    pub site: u32,
    pub reads: Bindings,
    pub available: Bindings,
}

impl Linker<'_, '_> {
    fn analysis_leaf(
        a: &cfg::Analyzer<'_>,
        rva: u32,
        remaining: usize,
    ) -> Result<(usize, Function)> {
        let graph = graph_for_lift(a, rva)?;
        ensure!(
            graph.origin == cfg::Origin::Runtime && graph.range.begin_rva == rva,
            "no recorded entry at {rva:#x}"
        );
        let cost = graph.instructions().count();
        ensure!(cost <= remaining, "leaf exceeds remaining analysis budget");
        // The separate linker cannot expand any call. Inspection, decode,
        // frame and SSA verification are identical to the ordinary lift.
        let mut child = Linker {
            analyzer: Some(a),
            sites: MAX_CALL_SITES,
            ..Default::default()
        };
        let f = lift_inner(&graph, &mut child)?;
        ensure!(
            f.return_state().is_some()
                && f.blocks.values().all(|b| !matches!(
                    b.exit,
                    Exit::Call { .. } | Exit::UnknownTarget { .. } | Exit::Finding { .. }
                )),
            "callee is not a closed leaf with an ordinary return"
        );
        Ok((cost, f))
    }

    fn callee(&mut self, parent: &Graph, rva: u32) -> Result<Option<Function>> {
        let unique = self.path.iter().copied().collect::<BTreeSet<_>>();
        let limited = if unique.contains(&rva) {
            self.path.len() - unique.len() >= self.options.max_recursion_depth
        } else {
            unique.len() > MAX_CALL_DEPTH
        };
        if limited || self.sites >= MAX_CALL_SITES {
            return Ok(None);
        }
        if let Some(remaining) = &mut self.leaf_budget {
            if *remaining == 0 || unique.contains(&rva) {
                return Ok(None);
            }
            let a = self.analyzer.context("analysis leaf requires an image")?;
            self.sites += 1;
            let candidate = self.leaves.entry(rva).or_insert_with(|| {
                Self::analysis_leaf(a, rva, *remaining).map_err(|e| format!("{e:#}"))
            });
            let Ok((cost, f)) = candidate else {
                return Ok(None);
            };
            if *cost > *remaining {
                return Ok(None);
            }
            *remaining -= *cost;
            return Ok(Some(f.clone()));
        }
        if self.large_root && self.instructions >= MAX_INSTRUCTIONS {
            return Ok(None);
        }
        let child;
        let graph = if rva == parent.range.begin_rva {
            parent
        } else if let Some(module) = self.module {
            module.get(&rva).context("missing local callee")?
        } else {
            let a = self.analyzer.context("call requires an image")?;
            child = graph_for_lift(a, rva)?;
            &child
        };
        ensure!(
            graph.origin == cfg::Origin::Runtime && graph.range.begin_rva == rva,
            "callee {rva:#x} is not a recorded entry"
        );
        if self.instructions + graph.instructions().count() > MAX_INSTRUCTIONS {
            return Ok(None);
        }
        self.sites += 1;
        lift_inner(graph, self).map(Some)
    }
}

#[derive(Clone, Copy)]
struct Register {
    loc: Location,
    ty: Type,
    offset: u8,
}

#[derive(Clone, Copy)]
enum Place {
    Reg(Register),
    Memory { address: Value, ty: Type },
}

impl Place {
    fn ty(self) -> Type {
        match self {
            Self::Reg(r) => r.ty,
            Self::Memory { ty, .. } => ty,
        }
    }
}

fn width(operand: Operand) -> Result<Type> {
    match operand {
        Operand::Register { bits, .. } | Operand::Memory { bits, .. } => Ok(match bits {
            8 => Type::I8,
            16 => Type::I16,
            32 => Type::I32,
            64 => Type::I64,
            _ => bail!("unsupported integer width {bits}"),
        }),
        _ => bail!("expected register or memory operand"),
    }
}

fn register(operand: Operand) -> Result<Register> {
    let Operand::Register { name, bits } = operand else {
        bail!("expected integer register, got {operand}");
    };
    let (index, offset) = x64::integer_view(name, bits).context("unsupported register class")?;
    let ty = width(operand)?;
    Ok(Register {
        loc: Location::GPRS[index],
        ty,
        offset,
    })
}

fn fresh(next: &mut u32) -> Value {
    let id = Value(*next);
    *next += 1;
    id
}

#[derive(Default)]
struct Builder {
    independent: bool,
    region_fences: bool,
    slot_effects: bool,
    processor: bool,
    demand: Option<FlagDemand>,
    next: u32,
    outputs: BTreeSet<Location>,
    rva: u32,
    next_rva: u32,
    params: Bindings,
    state: Bindings,
    definitions: Vec<Definition>,
    // The full-register SSA ID is the clobber check, including partial writes.
    immediates: BTreeMap<Location, (Value, u64)>,
    flags: Option<flags::Recorder>,
    point: Option<point::Capture>,
}

impl Builder {
    fn emit(&mut self, ty: Type, op: Op) -> Value {
        let value = fresh(&mut self.next);
        self.definitions.push(Definition {
            value,
            ty,
            rva: self.rva,
            op,
        });
        value
    }

    fn constant(&mut self, ty: Type, n: u64) -> Value {
        self.emit(
            ty,
            Op::Constant {
                bits: n & ty.mask(),
            },
        )
    }

    fn binary(&mut self, ty: Type, kind: Binary, lhs: Value, rhs: Value) -> Value {
        self.emit(ty, Op::Binary { kind, lhs, rhs })
    }

    fn version(&mut self, loc: Location) -> Value {
        *self.state.entry(loc).or_insert_with(|| {
            let id = fresh(&mut self.next);
            self.params.insert(loc, id);
            id
        })
    }

    fn read(&mut self, loc: Location) -> Value {
        let value = self.version(loc);
        if let Some(log) = &mut self.flags {
            log.read(loc, value, &self.params);
        }
        value
    }

    fn get(&mut self, reg: Register) -> Value {
        let source = self.read(reg.loc);
        if reg.ty == Type::I64 {
            source
        } else {
            self.emit(
                reg.ty,
                Op::Extract {
                    source,
                    offset: reg.offset,
                },
            )
        }
    }

    fn write(&mut self, reg: Register, part: Value) -> Result<()> {
        ensure!(
            reg.loc != Rsp || reg.ty == Type::I64,
            "partial stack-pointer writes are unsupported"
        );
        let value = match reg.ty {
            Type::I64 => part,
            Type::I32 => self.emit(
                Type::I64,
                Op::Extend {
                    source: part,
                    signed: false,
                },
            ),
            _ => {
                let base = self.read(reg.loc);
                self.emit(
                    Type::I64,
                    Op::Insert {
                        base,
                        part,
                        offset: reg.offset,
                    },
                )
            }
        };
        self.outputs.insert(reg.loc);
        self.state.insert(reg.loc, value);
        Ok(())
    }

    fn source(&mut self, operand: Operand, ty: Type) -> Result<Value> {
        if let Operand::Immediate {
            raw,
            encoded_bits,
            sign_extended,
        } = operand
        {
            let from = match encoded_bits {
                8 => Type::I8,
                16 => Type::I16,
                32 => Type::I32,
                64 => Type::I64,
                _ => bail!("invalid immediate width"),
            };
            ensure!(
                encoded_bits <= ty.bits() && raw <= from.mask(),
                "invalid immediate"
            );
            return Ok(self.constant(ty, if sign_extended { from.extend(raw) } else { raw }));
        }
        ensure!(width(operand)? == ty, "operand width mismatch");
        let place = self.place(operand)?;
        Ok(self.read_place(place))
    }

    // Compute the address just once, before a read-modify-write changes state.
    fn place(&mut self, operand: Operand) -> Result<Place> {
        if let Operand::Memory { .. } = operand {
            return Ok(Place::Memory {
                address: self.address(operand, true)?,
                ty: width(operand)?,
            });
        }
        Ok(Place::Reg(register(operand)?))
    }

    fn read_place(&mut self, place: Place) -> Value {
        match place {
            Place::Reg(reg) => self.get(reg),
            Place::Memory { address, ty } => self.emit(
                ty,
                Op::Load {
                    address,
                    alignment: 1,
                    range: RangeTag::ProgramVisible,
                    forwarded_from: None,
                },
            ),
        }
    }

    fn write_place(&mut self, place: Place, source: Value) -> Result<()> {
        match place {
            Place::Reg(reg) => self.write(reg, source),
            Place::Memory { address, ty } => {
                self.emit(
                    ty,
                    Op::Store {
                        address,
                        source,
                        alignment: 1,
                        range: RangeTag::ProgramVisible,
                    },
                );
                Ok(())
            }
        }
    }

    fn stack_pointer(&mut self, value: Value) {
        self.outputs.insert(Rsp);
        self.state.insert(Rsp, value);
    }

    fn push(&mut self, operand: Operand) -> Result<()> {
        // PUSH reads its source, including an RSP-relative address, before
        // decrementing RSP. The implicit subtraction does not change flags.
        let source = self.source(operand, Type::I64)?;
        self.push_word(source)
    }

    fn push_word(&mut self, source: Value) -> Result<()> {
        let rsp = self.read(Rsp);
        let eight = self.constant(Type::I64, 8);
        let address = self.binary(Type::I64, Binary::Sub, rsp, eight);
        self.stack_pointer(address);
        self.write_place(
            Place::Memory {
                address,
                ty: Type::I64,
            },
            source,
        )
    }

    fn pop(&mut self, reg: Register) -> Result<()> {
        ensure!(reg.ty == Type::I64, "unsupported POP width");
        let value = self.pop_word();
        // POP RSP replaces the incremented pointer with the loaded value.
        self.write(reg, value)
    }

    fn pop_word(&mut self) -> Value {
        let address = self.read(Rsp);
        let value = self.read_place(Place::Memory {
            address,
            ty: Type::I64,
        });
        let eight = self.constant(Type::I64, 8);
        let next = self.binary(Type::I64, Binary::Add, address, eight);
        self.stack_pointer(next);
        value
    }

    fn push_flags(&mut self) -> Result<()> {
        // Leave TF, IF, IOPL, NT, AC, VIF, VIP and ID unknown. The saved
        // image has bit 1 set and RF, VM and the other reserved bits clear.
        let ty = Type::I64;
        let opaque = self.emit(ty, Op::Undefined);
        let mask = self.constant(ty, 0x3c_7300);
        let control = self.binary(ty, Binary::And, opaque, mask);
        let fixed = self.constant(ty, 2);
        let mut base = self.binary(ty, Binary::Or, control, fixed);
        for (loc, offset) in STACK_FLAGS {
            let part = self.read(loc);
            base = self.emit(ty, Op::Insert { base, part, offset });
        }
        self.push_word(base)
    }

    fn condition(&mut self, cc: &str) -> Result<Value> {
        use Binary::*;
        use Type::I1;
        let (value, invert) = match cc {
            "o" | "no" => (self.read(Of), cc == "no"),
            "b" | "ae" => (self.read(Cf), cc == "ae"),
            "e" | "ne" => (self.read(Zf), cc == "ne"),
            "s" | "ns" => (self.read(Sf), cc == "ns"),
            "p" | "np" => (self.read(Pf), cc == "np"),
            "be" | "a" => {
                let cf = self.read(Cf);
                let zf = self.read(Zf);
                (self.binary(I1, Or, cf, zf), cc == "a")
            }
            "l" | "ge" | "le" | "g" => {
                let sf = self.read(Sf);
                let of = self.read(Of);
                let less = self.binary(I1, Xor, sf, of);
                if matches!(cc, "le" | "g") {
                    let zf = self.read(Zf);
                    (self.binary(I1, Or, less, zf), cc == "g")
                } else {
                    (less, cc == "ge")
                }
            }
            _ => bail!("unsupported condition {cc}"),
        };
        Ok(if invert {
            self.emit(I1, Op::Not { source: value })
        } else {
            value
        })
    }

    fn flag_bit(&mut self, loc: Location, source: Value, offset: u8) {
        let v = self.emit(Type::I1, Op::Extract { source, offset });
        self.state.insert(loc, v);
    }

    fn scan_string(&mut self, bytes: u16) -> Result<()> {
        let element = match bytes {
            1 => Type::I8,
            2 => Type::I16,
            4 => Type::I32,
            8 => Type::I64,
            _ => bail!("invalid scan element"),
        };
        let source = self.get(Register {
            loc: Rax,
            ty: element,
            offset: 0,
        });
        let dst = self.read(Rdi);
        let count = self.read(Rcx);
        let backwards = self.read(Df);
        let used = self.emit(
            Type::I64,
            Op::ScanString {
                dst,
                source,
                count,
                backwards,
                element,
            },
        );
        let last = self.emit(element, Op::ScanLast { scan: used });
        let zero = self.constant(Type::I64, 0);
        let empty = self.binary(Type::I1, Binary::Eq, count, zero);
        let stride = self.constant(Type::I64, u64::from(bytes));
        let distance = self.binary(Type::I64, Binary::Mul, used, stride);
        let reverse = self.binary(Type::I64, Binary::Sub, zero, distance);
        let delta = self.emit(
            Type::I64,
            Op::Select {
                condition: backwards,
                yes: reverse,
                no: distance,
            },
        );
        let end = self.binary(Type::I64, Binary::Add, dst, delta);
        let remaining = self.binary(Type::I64, Binary::Sub, count, used);
        self.state.insert(Rdi, end);
        self.state.insert(Rcx, remaining);
        self.outputs.extend([Rdi, Rcx]);
        // RCX == 0 performs no compare and preserves every arithmetic flag.
        let before = [Cf, Pf, Af, Zf, Sf, Of].map(|loc| (loc, self.read(loc)));
        let demand = self.demand.take();
        self.alu("cmp", element, source, last)?;
        self.demand = demand;
        for (loc, old) in before {
            let flag = self.emit(
                Type::I1,
                Op::Select {
                    condition: empty,
                    yes: old,
                    no: self.state[&loc],
                },
            );
            self.state.insert(loc, flag);
        }
        Ok(())
    }
    fn result_flags(&mut self, ty: Type, result: Value) -> [(Location, Value); 3] {
        let zero = self.constant(ty, 0);
        let zf = self.binary(Type::I1, Binary::Eq, result, zero);
        let pf = self.emit(Type::I1, Op::Parity { source: result });
        let sf = self.emit(
            Type::I1,
            Op::Extract {
                source: result,
                offset: ty.bits() - 1,
            },
        );
        [(Zf, zf), (Pf, pf), (Sf, sf)]
    }

    fn alu(&mut self, name: &str, ty: Type, a: Value, b: Value) -> Result<Value> {
        use Binary::*;
        use Type::I1;
        let kind = match name {
            "add" | "adc" | "adcx" | "adox" | "inc" => Add,
            "sub" | "sbb" | "dec" | "neg" | "cmp" => Sub,
            "and" | "test" => And,
            "or" => Or,
            "xor" => Xor,
            _ => bail!("unsupported ALU instruction {name}"),
        };
        let first = self.binary(ty, kind, a, b);
        let with_carry = matches!(name, "adc" | "sbb" | "adcx" | "adox");
        let carry_flag = if name == "adox" { Of } else { Cf };
        let result = if with_carry {
            let source = self.read(carry_flag);
            let carry = self.emit(
                ty,
                Op::Extend {
                    source,
                    signed: false,
                },
            );
            self.binary(ty, kind, first, carry)
        } else {
            first
        };
        if let Some(FlagDemand(mut mask)) = self.demand
            && !matches!(name, "adcx" | "adox")
        {
            if matches!(name, "inc" | "dec") {
                mask &= !1;
            }
            let kind = match kind {
                Add => FlagKind::Add,
                Sub => FlagKind::Sub,
                _ => FlagKind::Logic,
            };
            // Preserve the scalar interpreter's work bound. The result
            // operation and carry-in extension are common to both forms.
            let scalar = match kind {
                FlagKind::Logic => 6,
                FlagKind::Add | FlagKind::Sub => {
                    10 + u8::from(kind == FlagKind::Add)
                        + u8::from(!matches!(name, "inc" | "dec"))
                        + 2 * u8::from(with_carry)
                }
            };
            // Logical operations clear both CF and OF, so one projection
            // can supply the two architectural bindings.
            let shared = kind == FlagKind::Logic && mask & 0x801 == 0x801;
            if shared {
                mask &= !0x800;
            }
            let packed = self.emit(
                Type::I16,
                Op::FlagBundle {
                    kind,
                    extra_steps: scalar - 1 - mask.count_ones() as u8,
                    lhs: a,
                    rhs: b,
                    first,
                    result,
                },
            );
            for (loc, offset) in STATUS_BYTE.into_iter().chain([(Of, 11)]) {
                if mask & (1 << offset) != 0 {
                    self.flag_bit(loc, packed, offset);
                }
            }
            if shared {
                self.state.insert(Of, self.state[&Cf]);
            }
            return Ok(result);
        }
        if matches!(kind, Add | Sub) && !matches!(name, "inc" | "dec") {
            // Either stage may wrap. AF and OF below must still use
            // the original operands and the final result.
            let mut cf = if kind == Add {
                self.binary(I1, Ult, first, a)
            } else {
                self.binary(I1, Ult, a, b)
            };
            if with_carry {
                let second = if kind == Add {
                    self.binary(I1, Ult, result, first)
                } else {
                    self.binary(I1, Ult, first, result)
                };
                cf = self.binary(I1, Or, cf, second);
            }
            self.state.insert(carry_flag, cf);
            // Independent unsigned carry chains leave every other flag intact.
            if matches!(name, "adcx" | "adox") {
                return Ok(result);
            }
        }
        let flags = self.result_flags(ty, result);
        self.state.extend(flags);
        let top = ty.bits() - 1;

        if matches!(kind, Add | Sub) {
            let ab = self.binary(ty, Xor, a, b);
            let aux = self.binary(ty, Xor, ab, result);
            self.flag_bit(Af, aux, 4);
            let sign = if kind == Add {
                self.emit(ty, Op::Not { source: ab })
            } else {
                ab
            };
            let changed = self.binary(ty, Xor, a, result);
            let overflow = self.binary(ty, And, sign, changed);
            self.flag_bit(Of, overflow, top);
        } else {
            let clear = self.constant(I1, 0);
            self.state.insert(Cf, clear);
            self.state.insert(Of, clear);
            let undefined = self.emit(I1, Op::Undefined);
            self.state.insert(Af, undefined);
        }
        Ok(result)
    }

    fn address(&mut self, operand: Operand, load: bool) -> Result<Value> {
        self.offset_address(operand, load, None)
    }

    fn offset_address(
        &mut self,
        operand: Operand,
        load: bool,
        extra: Option<Value>,
    ) -> Result<Value> {
        let Operand::Memory {
            base,
            index,
            scale,
            displacement,
            segment,
            address_bits,
            ..
        } = operand
        else {
            bail!("expected address");
        };
        let ty = match address_bits {
            64 => Type::I64,
            32 => Type::I32,
            _ => bail!("unsupported address width"),
        };
        let reg = |name| {
            register(Operand::Register {
                name,
                bits: address_bits.into(),
            })
        };
        let mut value = self.constant(ty, displacement as u64);
        if let Some(name) = base {
            let a = if matches!(name, "rip" | "eip") {
                let base = self.read(ImageBase);
                let next = self.constant(Type::I64, u64::from(self.next_rva));
                let ip = self.binary(Type::I64, Binary::Add, base, next);
                if ty == Type::I32 {
                    self.emit(
                        ty,
                        Op::Extract {
                            source: ip,
                            offset: 0,
                        },
                    )
                } else {
                    ip
                }
            } else {
                self.get(reg(name)?)
            };
            value = self.binary(ty, Binary::Add, value, a);
        }
        if let Some(name) = index {
            ensure!(matches!(scale, 1 | 2 | 4 | 8), "invalid index scale");
            let i = self.get(reg(name)?);
            let k = self.constant(ty, u64::from(scale));
            let b = self.binary(ty, Binary::Mul, i, k);
            value = self.binary(ty, Binary::Add, value, b);
        }
        if let Some(extra) = extra {
            let offset = if ty == Type::I32 {
                self.emit(
                    ty,
                    Op::Extract {
                        source: extra,
                        offset: 0,
                    },
                )
            } else {
                extra
            };
            value = self.binary(ty, Binary::Add, value, offset);
        }
        if ty == Type::I32 {
            value = self.emit(
                Type::I64,
                Op::Extend {
                    source: value,
                    signed: false,
                },
            );
        }
        if load && let Some(seg) = segment {
            let base = self.read(match seg {
                "fs" => FsBase,
                "gs" => GsBase,
                _ => bail!("unsupported segment {seg}"),
            });
            value = self.binary(Type::I64, Binary::Add, value, base);
        }
        Ok(value)
    }

    fn lea(&mut self, dst: Register, operand: Operand) -> Result<()> {
        let mut value = self.address(operand, false)?;
        if dst.ty != Type::I64 {
            value = self.emit(
                dst.ty,
                Op::Extract {
                    source: value,
                    offset: 0,
                },
            );
        }
        self.write(dst, value)
    }

    fn pack_flags(&mut self) -> Value {
        let mut base = self.constant(Type::I16, 2);
        for (loc, offset) in STATUS_BYTE {
            let part = self.read(loc);
            base = self.emit(Type::I16, Op::Insert { base, part, offset });
        }
        base
    }

    fn lahf(&mut self, input: Value) -> Result<()> {
        let part = self.emit(
            Type::I8,
            Op::Extract {
                source: input,
                offset: 0,
            },
        );
        self.write(
            Register {
                loc: Rax,
                ty: Type::I8,
                offset: 8,
            },
            part,
        )
    }

    fn instruction(&mut self, inst: &Decoded) -> Result<()> {
        let name = inst.mnemonic;
        if matches!(name, "nop" | "endbr64" | "pause") {
            return Ok(());
        }
        match (name, inst.operands.as_slice()) {
            ("cpuid" | "xgetbv", []) if self.processor => {
                let dword = |loc| Register {
                    loc,
                    ty: Type::I32,
                    offset: 0,
                };
                let selector = self.get(dword(Rcx));
                let leaf = (name == "cpuid").then(|| self.get(dword(Rax)));
                for (output, loc) in [(0, Rax), (2, Rdx), (3, Rbx), (1, Rcx)] {
                    if leaf.is_none() && matches!(loc, Rbx | Rcx) {
                        continue;
                    }
                    let part = self.emit(
                        Type::I32,
                        Op::ProcessorQuery {
                            leaf,
                            selector,
                            output,
                        },
                    );
                    self.write(dword(loc), part)?;
                }
                Ok(())
            }
            ("clc" | "stc" | "cld" | "std", []) => {
                let loc = if matches!(name, "clc" | "stc") {
                    Cf
                } else {
                    Df
                };
                let bit = self.constant(Type::I1, u64::from(matches!(name, "stc" | "std")));
                self.state.insert(loc, bit);
                Ok(())
            }
            ("cmc", []) => {
                let source = self.read(Cf);
                let bit = self.emit(Type::I1, Op::Not { source });
                self.state.insert(Cf, bit);
                Ok(())
            }
            ("lahf", []) => {
                let input = self.pack_flags();
                self.lahf(input)
            }
            ("sahf", []) => {
                let ah = self.get(Register {
                    loc: Rax,
                    ty: Type::I8,
                    offset: 8,
                });
                for (loc, offset) in STATUS_BYTE {
                    self.flag_bit(loc, ah, offset);
                }
                Ok(())
            }
            ("andn", [dst, lhs @ Operand::Register { .. }, rhs]) => {
                // BMI1 ANDN complements its first source. Read both sources before
                // defining the destination, including when the registers alias.
                let dst = register(*dst)?;
                let ty = dst.ty;
                ensure!(matches!(ty, Type::I32 | Type::I64), "invalid ANDN width");
                let a = self.source(*lhs, ty)?;
                let b = self.source(*rhs, ty)?;
                let inv = self.emit(ty, Op::Not { source: a });
                let value = self.binary(ty, Binary::And, inv, b);
                let zero = self.constant(ty, 0);
                let zf = self.binary(Type::I1, Binary::Eq, value, zero);
                self.state.insert(Zf, zf);
                self.flag_bit(Sf, value, ty.bits() - 1);
                let clear = self.constant(Type::I1, 0);
                self.state.insert(Cf, clear);
                self.state.insert(Of, clear);
                for loc in [Af, Pf] {
                    let v = self.emit(Type::I1, Op::Undefined);
                    self.state.insert(loc, v);
                }
                self.write(dst, value)
            }
            ("bswap", [dst]) => {
                let r = register(*dst)?;
                ensure!(
                    matches!(r.ty, Type::I32 | Type::I64),
                    "undefined BSWAP width"
                );
                let source = self.get(r);
                let v = self.emit(r.ty, Op::ByteSwap { source });
                self.write(r, v)
            }
            ("bt" | "bts" | "btr" | "btc", [dst, index]) => self.bit_test(name, *dst, *index),
            ("bsf" | "bsr" | "popcnt" | "lzcnt" | "tzcnt", [dst, src]) => {
                self.scan(name, register(*dst)?, *src)
            }
            ("xchg", [lhs, rhs]) => self.exchange(*lhs, register(*rhs)?),
            ("cmpxchg" | "xadd", [dst @ Operand::Memory { .. }, src]) => {
                self.memory_exchange(name, *dst, register(*src)?)
            }
            (
                "vcvtss2si" | "vcvttsd2si" | "cvtsd2si" | "cvtss2si" | "cvtsi2sd" | "cvtsi2ss"
                | "cvttsd2si" | "cvttss2si" | "cvtss2sd" | "cvtsd2ss" | "comisd" | "comiss"
                | "ucomisd" | "ucomiss" | "vcomisd" | "vcomiss" | "vucomisd" | "vucomiss" | "addsd"
                | "addss" | "subsd" | "subss" | "mulsd" | "mulss" | "divsd" | "divss" | "minsd"
                | "minss" | "maxsd" | "maxss" | "sqrtss" | "sqrtsd" | "rcpss" | "rsqrtss",
                [dst, src],
            ) if self.independent => {
                self.scalar_float(name.strip_prefix('v').unwrap_or(name), *dst, *src)
            }
            ("kxnorw", [dst, a, b]) if self.independent => {
                let mask = |op: &Operand| -> Result<Location> {
                    let Operand::Register { name, bits: 64 } = op else {
                        bail!("expected mask")
                    };
                    let Ok(loc @ Location::Mask(_)) = name.parse::<Location>() else {
                        bail!("invalid mask")
                    };
                    Ok(loc)
                };
                let dst = mask(dst)?;
                let left = mask(a)?;
                let right = mask(b)?;
                let low = self.constant(Type::I64, 0xffff);
                let value = if left == right {
                    low
                } else {
                    let x = self.read(left);
                    let y = self.read(right);
                    let xor = self.binary(Type::I64, Binary::Xor, x, y);
                    let inv = self.emit(Type::I64, Op::Not { source: xor });
                    self.binary(Type::I64, Binary::And, inv, low)
                };
                self.outputs.insert(dst);
                self.state.insert(dst, value);
                Ok(())
            }
            ("kmovq" | "kmovw", [Operand::Register { name: dst, .. }, src]) if self.independent => {
                let id = dst
                    .strip_prefix('k')
                    .and_then(|s| s.parse::<u8>().ok())
                    .filter(|&k| k < 8)
                    .context("invalid mask register")?;
                let value = if name == "kmovw" {
                    let source = self.source(*src, Type::I16)?;
                    self.emit(
                        Type::I64,
                        Op::Extend {
                            source,
                            signed: false,
                        },
                    )
                } else {
                    self.source(*src, Type::I64)?
                };
                self.outputs.insert(Location::Mask(id));
                self.state.insert(Location::Mask(id), value);
                Ok(())
            }
            ("vzeroupper", []) => self.zero_upper(),
            (
                "vmovntps" | "vmovntdq" | "vmovups" | "vmovaps" | "vmaxps" | "vcvtdq2pd" | "vxorps"
                | "vbroadcastss" | "vfmadd132ps" | "vfmadd213ps" | "vfmadd231ps" | "vmovdqu"
                | "vmovdqa" | "vmovd" | "vmovq" | "vpxor" | "vpand" | "vpshufb" | "vpaddd"
                | "vpslldq" | "vpsrldq" | "vaesenc" | "vaesenclast" | "vpclmulqdq" | "vtestps"
                | "vblendvps" | "vcmpps" | "vroundps" | "vcvtdq2ps" | "vcvttps2dq" | "vpslld"
                | "vpsrad" | "vpbroadcastd" | "vandps" | "vorps" | "vaddps" | "vsubps" | "vmulps"
                | "vdivps" | "vfmsub213ps" | "vfmsub231ps" | "vfnmadd213ps" | "vfnmadd231ps"
                | "vmovss" | "vmaxss" | "vmulss" | "vdivss" | "vpmovsxdq" | "vpmovzxdq" | "vpaddq"
                | "vmovsd" | "vmovapd" | "vpsubq" | "vpsubd" | "vxorpd" | "vandpd" | "vorpd"
                | "vcvtps2pd" | "vcvtss2sd" | "vcvtsd2ss" | "vcvtsi2ss" | "vaddss" | "vpshufd"
                | "vpunpckldq" | "vunpcklpd" | "vaddpd" | "vmulpd" | "vcmpsd" | "vroundsd"
                | "vmovlhps" | "vhaddpd" | "vcvttpd2dq" | "vfmadd132pd" | "vcvtpd2dq" | "vaddsd"
                | "vsubsd" | "vmulsd" | "vdivsd" | "vfmadd132sd" | "vfmadd213sd" | "vfmadd231sd"
                | "vfmsub132sd" | "vfmsub213sd" | "vfmsub231sd" | "vfnmadd132sd" | "vfnmadd213sd"
                | "vfnmadd231sd" | "vpmuludq" | "vpor" | "vpbroadcastq" | "vpsrld" | "vpsrlq"
                | "vpsllq" | "vpsllw" | "vpcmpeqb" | "vpcmpeqw" | "vpcmpeqq" | "vextracti128"
                | "vsubss" | "vshufps" | "vandnpd" | "vfmadd213ss" | "vfmadd231ss" | "vfmsub213ss",
                ops,
            ) if self.independent => self.wide_instruction(name, ops, false),
            (
                "prefetchw" | "prefetchnta" | "prefetcht0" | "prefetcht1" | "prefetcht2",
                [mem @ Operand::Memory { bits: 8, .. }],
            ) => {
                let address = self.address(*mem, true)?;
                let hint = match name {
                    "prefetchw" => super::PrefetchHint::Write,
                    "prefetchnta" => super::PrefetchHint::Nta,
                    "prefetcht0" => super::PrefetchHint::T0,
                    "prefetcht1" => super::PrefetchHint::T1,
                    _ => super::PrefetchHint::T2,
                };
                self.emit(Type::I1, Op::Prefetch { address, hint });
                Ok(())
            }
            (
                "stmxcsr" | "ldmxcsr" | "vstmxcsr" | "vldmxcsr",
                [
                    mem @ Operand::Memory {
                        base: Some("rsp"),
                        index: None,
                        address_bits: 64,
                        segment: None,
                        bits: 32,
                        ..
                    },
                ],
            ) if self.slot_effects => {
                if matches!(name, "ldmxcsr" | "vldmxcsr") {
                    let source = self.source(*mem, Type::I32)?;
                    self.emit(Type::I1, Op::WriteMxcsr { source });
                    return Ok(());
                }
                // The integer machine has no floating-point control state.
                // Preserve a fresh opaque observation at the original slot.
                let dst = self.place(*mem)?;
                let sample = self.emit(
                    Type::I32,
                    Op::ProcessorRead {
                        source: super::ProcessorSource::Mxcsr,
                        selector: None,
                    },
                );
                self.write_place(dst, sample)
            }
            ("read_cr8" | "write_cr8", [reg @ Operand::Register { bits: 64, .. }])
                if self.slot_effects =>
            {
                let reg = register(*reg)?;
                ensure!(reg.loc != Rsp, "stack pointer in CR8 transfer");
                if name == "read_cr8" {
                    let sample = self.emit(
                        Type::I64,
                        Op::ProcessorRead {
                            source: super::ProcessorSource::Cr8,
                            selector: None,
                        },
                    );
                    self.write(reg, sample)?;
                } else {
                    let source = self.get(reg);
                    self.emit(Type::I1, Op::WriteCr8 { source });
                }
                self.undefine(&[Cf, Pf, Af, Zf, Sf, Of]);
                Ok(())
            }
            ("rdtsc" | "rdpmc" | "rdmsr" | "wrmsr", []) if self.slot_effects => {
                use super::ProcessorSource;
                let dword = |loc| Register {
                    loc,
                    ty: Type::I32,
                    offset: 0,
                };
                if name == "wrmsr" {
                    let selector = self.get(dword(Rcx));
                    let low = self.get(dword(Rax));
                    let high = self.get(dword(Rdx));
                    self.emit(
                        Type::I1,
                        Op::ProcessorWrite {
                            selector,
                            low,
                            high,
                        },
                    );
                } else {
                    let source = match name {
                        "rdpmc" => ProcessorSource::Counter,
                        "rdmsr" => ProcessorSource::ModelRegister,
                        _ => ProcessorSource::Timestamp,
                    };
                    let selector =
                        (source != ProcessorSource::Timestamp).then(|| self.get(dword(Rcx)));
                    let sample = self.emit(Type::I64, Op::ProcessorRead { source, selector });
                    for (loc, offset) in [(Rax, 0), (Rdx, 32)] {
                        let part = self.emit(
                            Type::I32,
                            Op::Extract {
                                source: sample,
                                offset,
                            },
                        );
                        self.write(dword(loc), part)?;
                    }
                }
                Ok(())
            }
            ("sfence" | "mfence" | "hlt" | "cli" | "sti", [])
                if self.slot_effects
                    || (self.region_fences && matches!(name, "sfence" | "mfence")) =>
            {
                use super::SystemBarrier;
                let kind = match name {
                    "cli" => SystemBarrier::DisableInterrupts,
                    "sti" => SystemBarrier::EnableInterrupts,
                    "sfence" => SystemBarrier::StoreFence,
                    "mfence" => SystemBarrier::FullFence,
                    _ => SystemBarrier::Halt,
                };
                self.emit(Type::I1, Op::SystemBarrier { kind });
                Ok(())
            }
            ("lfence", []) => {
                self.emit(Type::I1, Op::LFence);
                Ok(())
            }
            ("pmovmskb", [dst, src]) => self.sign_mask(*dst, *src, 8, false),
            ("vpmovmskb", [dst, src]) if self.independent => self.sign_mask(*dst, *src, 8, true),
            ("vmovmskps", [dst, src]) if self.independent => self.sign_mask(*dst, *src, 32, true),
            ("vmovmskpd", [dst, src]) if self.independent => self.sign_mask(*dst, *src, 64, true),
            ("movmskps" | "movmskpd", [dst, src]) if self.independent => {
                self.sign_mask(*dst, *src, if name == "movmskps" { 32 } else { 64 }, false)
            }
            ("shld" | "shrd", [dst, src, count]) if self.independent => {
                self.double_shift(name, *dst, *src, *count)
            }
            (
                "pshufd",
                [
                    dst,
                    src,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    },
                ],
            ) => self.shuffle_dwords(*dst, *src, *raw),
            ("pinsrw", [dst, src, Operand::Immediate { raw, .. }]) if self.independent => {
                self.insert_word(*dst, *src, *raw)
            }
            (
                "paddsb" | "paddsw" | "paddusb" | "paddusw" | "psubsb" | "psubsw" | "psubusb"
                | "pavgb" | "pavgw" | "pmaxsb" | "pminsb" | "pminsw" | "pmaxsw" | "pminuw"
                | "pmaxuw" | "pminsd" | "pmaxsd" | "pminud" | "pmaxud" | "pmulld" | "pmulhw"
                | "pmulhuw" | "pmulhrsw" | "pmuldq" | "psadbw" | "pmaddubsw" | "pabsb" | "pabsw"
                | "pabsd",
                [dst, src],
            ) if self.independent => self.packed_math(name, *dst, *src),
            ("phminposuw", [dst, src]) if self.independent => self.min_position(*dst, *src),
            (
                "pcmpistri",
                [
                    left,
                    right,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        sign_extended: false,
                    },
                ],
            ) if self.slot_effects => {
                self.implicit_string_index(*left, *right, u8::try_from(*raw)?)
            }
            ("ptest", [dst, src]) if self.independent => self.packed_test(*dst, *src),
            (
                "palignr",
                [
                    dst,
                    src,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        sign_extended: false,
                    },
                ],
            ) if self.independent => self.align_bytes(*dst, *src, *raw),
            ("pshufb", [dst, src]) if self.independent => self.shuffle_bytes(*dst, *src),
            (
                "pmovsxbw" | "pmovsxbd" | "pmovsxbq" | "pmovsxwd" | "pmovsxwq" | "pmovsxdq"
                | "pmovzxbw" | "pmovzxbd" | "pmovzxbq" | "pmovzxwd" | "pmovzxwq" | "pmovzxdq",
                [dst, src],
            ) if self.independent => self.move_extend_lanes(name, *dst, *src),
            (
                "pextrb" | "pextrd" | "pextrq" | "vpextrd" | "vpextrq" | "extractps" | "pinsrb"
                | "pinsrd" | "pinsrq",
                [
                    dst,
                    src,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    },
                ],
            ) if self.independent => {
                self.scalar_lane(name.strip_prefix('v').unwrap_or(name), *dst, *src, *raw)
            }
            ("pcmpgtb" | "pcmpgtw" | "pcmpgtd", [dst, src]) if self.independent => self
                .compare_packed(
                    *dst,
                    *src,
                    if name == "pcmpgtw" {
                        Type::I16
                    } else if name == "pcmpgtb" {
                        Type::I8
                    } else {
                        Type::I32
                    },
                    true,
                ),
            ("pcmpeqb", [dst, src]) => self.compare_packed(*dst, *src, Type::I8, false),
            ("pcmpeqw", [dst, src]) => self.compare_packed(*dst, *src, Type::I16, false),
            ("pcmpeqd", [dst, src]) => self.compare_packed(*dst, *src, Type::I32, false),
            ("punpcklbw" | "punpckhbw", [dst, src]) => {
                self.unpack(*dst, *src, Type::I8, name == "punpckhbw")
            }
            ("punpcklwd" | "punpckhwd", [dst, src]) => {
                self.unpack(*dst, *src, Type::I16, name == "punpckhwd")
            }
            ("punpckldq" | "punpckhdq", [dst, src]) => {
                self.unpack(*dst, *src, Type::I32, name == "punpckhdq")
            }
            ("punpcklqdq" | "punpckhqdq" | "unpckhpd", [dst, src]) => {
                self.unpack(*dst, *src, Type::I64, name != "punpcklqdq")
            }
            (
                "paddb" | "paddw" | "psubb" | "psubw" | "psubd" | "psubq" | "pand" | "por"
                | "pandn" | "pmuludq" | "andpd" | "psllw" | "psrlw" | "psraw" | "pslld" | "psrld"
                | "psrad",
                [dst, src],
            ) if self.independent => self.packed_integer(name, *dst, *src),
            (
                "insertps" | "roundps",
                [
                    dst,
                    src,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        sign_extended: false,
                    },
                ],
            ) if self.independent => self.packed_lanes(name, *dst, *src, *raw),
            ("blendvps" | "packusdw", [dst, src]) if self.independent => {
                self.packed_lanes(name, *dst, *src, 0)
            }
            ("unpcklpd", [dst, src]) if self.independent => {
                self.unpack(*dst, *src, Type::I64, false)
            }
            (
                "cvtps2dq" | "cvtpd2dq" | "phaddd" | "phsubd" | "addsubps" | "addsubpd" | "sqrtps"
                | "rcpps" | "rsqrtps" | "sqrtpd" | "addps" | "addpd" | "subps" | "subpd" | "mulps"
                | "mulpd" | "divps" | "divpd" | "minps" | "minpd" | "maxps" | "maxpd" | "cvtdq2ps"
                | "cvttpd2dq" | "cvtpd2ps" | "movshdup" | "movsldup" | "packuswb" | "packssdw"
                | "packsswb" | "pminub" | "pmullw" | "pmaddwd" | "hsubpd" | "pmaxub" | "psubusw"
                | "hsubps" | "haddpd" | "cvtdq2pd" | "haddps" | "cvttps2dq" | "cvtps2pd",
                [dst, src],
            ) if self.independent => self.packed_lanes(name, *dst, *src, 0),
            (
                "blendps" | "blendpd" | "pblendw" | "cmpss" | "cmpsd" | "cmpps" | "cmppd",
                [
                    dst,
                    src,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    },
                ],
            ) if self.independent => self.packed_lanes(name, *dst, *src, *raw),
            ("unpcklps" | "unpckhps", [dst, src]) if self.independent => {
                self.unpack(*dst, *src, Type::I32, name == "unpckhps")
            }
            ("andps" | "orps" | "orpd" | "andnps" | "andnpd", [dst, src]) if self.independent => {
                self.packed_integer(name, *dst, *src)
            }
            ("movlhps" | "movhlps", [dst, src]) if self.independent => {
                self.shuffle_packed(name, *dst, *src, 0)
            }
            (
                "pshuflw" | "pshufhw" | "shufpd" | "shufps",
                [
                    dst,
                    src,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    },
                ],
            ) if self.independent => self.shuffle_packed(name, *dst, *src, *raw),
            ("movhpd" | "movlpd", [dst, src]) if self.independent => {
                self.half_move(*dst, *src, u8::from(name == "movhpd"))
            }
            (
                "pslldq",
                [
                    dst,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    },
                ],
            ) if self.independent => self.byte_shift(*dst, *raw, true),
            ("movhps" | "movlps", [dst, src]) => {
                self.half_move(*dst, *src, u8::from(name == "movhps"))
            }
            ("movddup", [dst, src]) => self.duplicate_low(*dst, *src),
            ("pextrw", [dst, src, Operand::Immediate { raw, .. }]) => {
                self.extract_word(*dst, *src, *raw)
            }
            (
                "psrldq",
                [
                    dst,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    },
                ],
            ) => self.byte_shift(*dst, *raw, false),
            (
                "psrlq" | "psllq",
                [
                    dst,
                    Operand::Immediate {
                        raw,
                        encoded_bits: 8,
                        ..
                    },
                ],
            ) => self.quad_shift(name, *dst, *raw),
            ("psrlq" | "psllq", [dst, src]) if self.independent => {
                self.packed_integer(name, *dst, *src)
            }
            (
                "movaps" | "movapd" | "movdqa" | "movups" | "movupd" | "movdqu" | "xorps" | "xorpd"
                | "pxor" | "paddd" | "paddq",
                [dst, src],
            ) => self.packed(name, *dst, *src),
            ("lddqu", [dst, src @ Operand::Memory { bits: 128, .. }]) if self.independent => {
                self.packed(name, *dst, *src)
            }
            ("movd" | "movq" | "movss" | "movsd", [dst, src]) => self.scalar_move(name, *dst, *src),
            ("pushfq", []) => self.push_flags(),
            ("popfq", []) => {
                let word = self.pop_word();
                for (flag, offset) in STACK_FLAGS {
                    self.flag_bit(flag, word, offset);
                }
                Ok(())
            }
            ("push", [src]) => self.push(*src),
            ("pop", [dst]) => self.pop(register(*dst)?),
            ("leave", []) => {
                let frame = self.read(Rbp);
                self.stack_pointer(frame);
                self.pop(Register {
                    loc: Rbp,
                    ty: Type::I64,
                    offset: 0,
                })
            }
            ("lea", [dst, addr]) => self.lea(register(*dst)?, *addr),
            ("cbw" | "cwde" | "cdqe" | "cwd" | "cdq" | "cqo", []) => {
                self.sign_extend_accumulator(name)
            }
            ("shl" | "shr" | "sar", [dst, count]) => self.shift(name, *dst, *count),
            ("pext" | "pdep" | "shlx" | "shrx" | "sarx" | "rorx", [dst, src, arg]) => {
                self.bmi2(name, *dst, *src, *arg)
            }
            ("rol" | "ror" | "rcl" | "rcr", [dst, count]) => self.rotate(name, *dst, *count),
            ("mul" | "imul", args) => self.multiply(name == "imul", args),
            ("div" | "idiv", [src]) => self.divide(name == "idiv", *src),
            ("in", [acc, port]) | ("out", [port, acc]) if self.slot_effects => {
                let acc = register(*acc)?;
                let port = self.source(*port, Type::I16)?;
                let output = (name == "out").then(|| self.get(acc));
                let value = self.emit(acc.ty, Op::PortIo { port, output });
                if output.is_none() {
                    self.write(acc, value)?;
                }
                Ok(())
            }
            ("movnti", [dst, src]) if self.slot_effects => {
                let Place::Memory { address, ty } = self.place(*dst)? else {
                    bail!("expected streaming store");
                };
                let source = self.source(*src, ty)?;
                self.emit(
                    ty,
                    Op::Store {
                        address,
                        source,
                        alignment: 1,
                        range: RangeTag::Streaming,
                    },
                );
                Ok(())
            }
            ("movntps" | "movntpd" | "movntdq", [dst, src]) if self.slot_effects => {
                self.packed(name, *dst, *src)
            }
            ("mov", [dst, src]) => {
                let dst = self.place(*dst)?;
                let v = self.source(*src, dst.ty())?;
                self.write_place(dst, v)?;
                if let (Place::Reg(reg), Operand::Immediate { .. }) = (dst, src)
                    && matches!(reg.ty, Type::I32 | Type::I64)
                    && let Some(d) = self.definitions.iter().rev().find(|d| d.value == v)
                    && let Op::Constant { bits } = d.op
                {
                    self.immediates
                        .insert(reg.loc, (self.state[&reg.loc], bits));
                }
                Ok(())
            }
            ("movzx" | "movsx" | "movsxd", [dst, src]) => {
                let dst = register(*dst)?;
                let from = width(*src)?;
                ensure!(from.bits() < dst.ty.bits(), "invalid extension width");
                let source = self.source(*src, from)?;
                let v = self.emit(
                    dst.ty,
                    Op::Extend {
                        source,
                        signed: name != "movzx",
                    },
                );
                self.write(dst, v)
            }
            (
                "add" | "adc" | "adcx" | "adox" | "sub" | "sbb" | "and" | "or" | "xor" | "cmp"
                | "test",
                [dst, src],
            ) => {
                let place = self.place(*dst)?;
                let ty = place.ty();
                let a = self.read_place(place);
                let b = if src == dst {
                    a
                } else {
                    self.source(*src, ty)?
                };
                let value = self.alu(name, ty, a, b)?;
                if !matches!(name, "cmp" | "test") {
                    self.write_place(place, value)?;
                }
                Ok(())
            }
            ("inc" | "dec" | "neg" | "not", [dst]) => {
                let place = self.place(*dst)?;
                let ty = place.ty();
                let a = self.read_place(place);
                let value = match name {
                    "not" => self.emit(ty, Op::Not { source: a }),
                    "neg" => {
                        let zero = self.constant(ty, 0);
                        self.alu(name, ty, zero, a)?
                    }
                    _ => {
                        let one = self.constant(ty, 1);
                        self.alu(name, ty, a, one)?
                    }
                };
                self.write_place(place, value)
            }
            (name, [dst]) if name.starts_with("set") => {
                let dst = self.place(*dst)?;
                ensure!(dst.ty() == Type::I8, "invalid SETcc width");
                let source = self.condition(&name[3..])?;
                let v = self.emit(
                    Type::I8,
                    Op::Extend {
                        source,
                        signed: false,
                    },
                );
                self.write_place(dst, v)
            }
            (name, [dst, src]) if name.starts_with("cmov") => {
                let dst = register(*dst)?;
                let condition = self.condition(&name[4..])?;
                let yes = self.source(*src, dst.ty)?;
                let no = self.get(dst);
                let v = self.emit(dst.ty, Op::Select { condition, yes, no });
                self.write(dst, v)
            }
            _ => bail!("unsupported instruction"),
        }
    }

    fn call(
        &mut self,
        target_rva: u32,
        preferred_base: Option<u64>,
        instruction_len: u8,
        continuation: Target,
        callee: Function,
        survey: bool,
    ) -> Exit {
        let mut inputs = Bindings::new();
        for loc in DirectCall::ABI_INPUTS
            .into_iter()
            .chain(callee.blocks[&target_rva].params.keys().copied())
        {
            inputs.insert(loc, self.read(loc));
        }
        // A separately surveyed leaf may preserve a register it never
        // mentions. Capture the actual SSA value before replacing outputs.
        if survey {
            for loc in Location::GPRS.into_iter().chain(Location::FLAGS) {
                inputs.entry(loc).or_insert_with(|| self.read(loc));
            }
        }
        let mut outputs = Bindings::new();
        for &loc in callee
            .return_state()
            .into_iter()
            .flat_map(|state| state.keys())
        {
            let id = fresh(&mut self.next);
            outputs.insert(loc, id);
            self.state.insert(loc, id);
            self.outputs.insert(loc);
        }
        Exit::Call {
            site: Box::new(DirectCall {
                target_rva,
                preferred_base,
                instruction_len,
                inputs,
                outputs,
                continuation,
                callee,
            }),
        }
    }

    fn register_target(&mut self, operand: Operand) -> Result<TargetExpr<Value>> {
        let reg = register(operand)?;
        let value = self.get(reg);
        Ok(
            if let Some(&(id, address)) = self.immediates.get(&reg.loc)
                && id == value
            {
                TargetExpr::Absolute { address }
            } else {
                TargetExpr::Register { value }
            },
        )
    }

    fn transfer(
        &mut self,
        graph: &Graph,
        inst: &Decoded,
        edge: &cfg::Edge,
        continuation: Option<Target>,
        condition: Option<Value>,
        linker: &mut Linker<'_, '_>,
    ) -> Result<Exit> {
        let call = edge.kind == EdgeKind::Call;
        let mut resolution = edge.resolution;
        let mut preferred_base = None;
        let mut target = if let Some(n) = edge.target_rva {
            TargetExpr::Rva {
                rva: u32::try_from(n).context("invalid destination")?,
            }
        } else {
            ensure!(resolution == Resolution::Indirect, "missing destination");
            match inst.operands.as_slice() {
                [op @ Operand::Register { bits: 64, .. }] if linker.independent && call => {
                    TargetExpr::Register {
                        value: self.get(register(*op)?),
                    }
                }
                [op @ Operand::Register { bits: 64, .. }] => self.register_target(*op)?,
                [op @ Operand::Memory { bits: 64, .. }] => {
                    let address = self.address(*op, true)?;
                    if let Some(slot_rva) = edge.slot_rva
                        && let Some(symbol) =
                            linker.analyzer.and_then(|a| a.imports().get(&slot_rva))
                    {
                        TargetExpr::ImportTarget {
                            address,
                            slot_rva,
                            symbol: symbol.clone(),
                        }
                    } else {
                        TargetExpr::Memory { address }
                    }
                }
                _ => bail!("unsupported indirect operand at {:#x}", self.rva),
            }
        };
        if let TargetExpr::Absolute { address } = target {
            resolution = Resolution::ExecutableGap;
            if let Some(a) = linker.analyzer {
                let map = a.map();
                let base = map.headers.preferred_base;
                if let Some(rva) = map.to_rva(address, base)
                    && map
                        .headers
                        .section(rva)
                        .is_some_and(|s| s.executable && rva - s.rva < s.file_size)
                {
                    preferred_base = Some(base);
                    target = TargetExpr::Rva { rva };
                    resolution = if graph
                        .blocks
                        .binary_search_by_key(&rva, |b| b.begin_rva)
                        .is_ok()
                    {
                        Resolution::Block
                    } else {
                        a.discovery()?.classify(map, rva).0
                    };
                }
            }
        }
        let transfer = match (call, resolution == Resolution::Indirect) {
            (true, true) => Transfer::IndirectCall,
            (false, true) => Transfer::IndirectJump,
            (true, false) => Transfer::DirectCall,
            (false, false) => Transfer::DirectJump,
        };
        if let TargetExpr::Rva { rva } = target
            && !call
            && resolution == Resolution::Block
        {
            let target = Target {
                rva,
                arguments: Bindings::new(),
            };
            return Ok(if let Some(base) = preferred_base {
                Exit::DirectJump {
                    target,
                    preferred_base: base,
                    image_base: self.read(ImageBase),
                }
            } else {
                Exit::Jump { target }
            });
        }
        let mut kind = match resolution {
            Resolution::Indirect if call => FrontierKind::IndirectCall,
            Resolution::Indirect => FrontierKind::IndirectJump,
            Resolution::InferredEntry => FrontierKind::InferredEntry,
            Resolution::OtherRange | Resolution::OtherInstruction | Resolution::UnvisitedTarget => {
                FrontierKind::CrossRange
            }
            // A local CALL can lack a separate recorded callee boundary.
            Resolution::Block | Resolution::ExecutableGap | Resolution::RangeEnd => {
                FrontierKind::Gap
            }
            _ => bail!(
                "nonlocal or unresolved {:?} at {:#x} ({resolution:?})",
                edge.kind,
                self.rva
            ),
        };
        if let TargetExpr::Rva { rva } = target {
            if call
                && preferred_base.is_none()
                && matches!(
                    resolution,
                    Resolution::InferredEntry | Resolution::OtherRange
                )
                && let Some(routine) = linker.contracts.and_then(|contracts| contracts.get(&rva))
            {
                ensure!(
                    linker.sites < MAX_CALL_SITES && linker.path.len() <= MAX_CALL_DEPTH,
                    "import contract call budget"
                );
                linker.sites += 1;
                let next = continuation
                    .clone()
                    .context("missing import continuation")?;
                return Ok(self.call(rva, None, inst.len, next, routine.model(rva)?, true));
            }
            let recorded = (resolution == Resolution::OtherRange
                && (linker.analyzer.is_some()
                    || linker.module.is_some_and(|m| m.contains_key(&rva))))
                || (rva == graph.range.begin_rva && graph.origin == cfg::Origin::Runtime);
            if call && linker.independent && rva == graph.range.begin_rva {
                kind = FrontierKind::DepthLimit;
            }
            if call && recorded && !linker.independent {
                if let Some(next) = &continuation {
                    if let Some(callee) = linker
                        .callee(graph, rva)
                        .with_context(|| format!("callee {rva:#x}"))?
                    {
                        return Ok(self.call(
                            rva,
                            preferred_base,
                            inst.len,
                            next.clone(),
                            callee,
                            linker.survey,
                        ));
                    }
                    kind = FrontierKind::DepthLimit;
                } else {
                    kind = FrontierKind::Gap;
                }
            }
        }
        let inputs = Location::all().map(|loc| (loc, self.read(loc))).collect();
        Ok(Exit::UnknownTarget {
            site: Box::new(UnknownTarget {
                dispatch: vec![],
                frontier: Frontier {
                    site_rva: self.rva,
                    kind,
                    transfer,
                    target,
                    verified: false,
                    continuation_rva: continuation.as_ref().map(|t| t.rva),
                },
                otherwise: (condition.is_some() && continuation.is_none()).then_some(Frontier {
                    site_rva: self.rva,
                    kind: FrontierKind::Gap,
                    transfer: Transfer::DirectJump,
                    target: TargetExpr::Rva { rva: self.next_rva },
                    verified: false,
                    continuation_rva: None,
                }),
                instruction_len: inst.len,
                inputs,
                condition,
                continuation,
            }),
        })
    }

    fn body(
        &mut self,
        block: &cfg::Block,
        plan: Option<&[FlagDemand]>,
    ) -> Result<Option<FindingSite>> {
        self.immediates.clear();
        let last = block.instructions.last().context("empty CFG block")?;
        let mut at = block.begin_rva;
        let mut pending: Option<(super::FlagGadget, Value)> = None;
        let (mut prior, mut saved) = (None, None);
        for (index, loc) in block.instructions.iter().enumerate() {
            self.demand = plan.map(|p| p[index]);
            let inst = &loc.instruction;
            ensure!(
                loc.rva == at && (1..=15).contains(&inst.len),
                "inconsistent instruction span at {at:#x}"
            );
            self.rva = at;
            self.next_rva = at
                .checked_add(u32::from(inst.len))
                .context("instruction wraps")?;
            self.capture(block.begin_rva, Phase::Before);
            let locked = inst.modifier == Some("lock");
            let repeat = inst.repeat_width().filter(|_| self.independent);
            let scalar = self.independent
                && inst.modifier.is_none()
                && matches!(
                    inst.mnemonic,
                    "subsd" | "addsd" | "divsd" | "mulsd" | "cvtdq2pd"
                );
            let processor = self.processor
                && inst.modifier.is_none()
                && matches!(inst.mnemonic, "cpuid" | "xgetbv");
            if repeat.is_none()
                && !processor
                && !scalar
                && let Some(kind) = FindingKind::classify(inst.modifier, inst.mnemonic)
            {
                let vector = match (inst.mnemonic, inst.operands.as_slice()) {
                    ("int", [Operand::Immediate { raw, .. }]) => Some(u8::try_from(*raw)?),
                    ("int3", _) => Some(3),
                    _ => None,
                };
                let inputs: Bindings = Location::all().map(|loc| (loc, self.read(loc))).collect();
                let finding = Finding {
                    site_rva: at,
                    kind,
                    mnemonic: inst.mnemonic,
                    instruction_len: inst.len,
                    vector,
                    count: (kind == FindingKind::UnsupportedMemoryLoop).then(|| inputs[&Rcx]),
                };
                return Ok(Some(FindingSite { finding, inputs }));
            }
            if inst.flow == Flow::Next {
                self.begin_flags();
            }
            let implicit = inst.mnemonic == "xchg"
                && matches!(inst.operands.first(), Some(Operand::Memory { .. }));
            if locked || implicit {
                let kind = super::Atomic::from_mnemonic(inst.mnemonic)
                    .filter(|_| {
                        !matches!(inst.mnemonic, "bts" | "btr" | "btc") || inst.locked_bit_update()
                    })
                    .filter(|_| {
                        inst.flow == Flow::Next
                            && matches!(inst.operands.first(), Some(Operand::Memory { .. }))
                    })
                    .ok_or(LockedOperation {
                        rva: at,
                        mnemonic: inst.mnemonic,
                    })?;
                let start = self.definitions.len();
                self.instruction(inst)
                    .with_context(|| format!("at {at:#x} ({inst})"))?;
                for d in &mut self.definitions[start..] {
                    if let Op::Load { range, .. } | Op::Store { range, .. } = &mut d.op {
                        *range = RangeTag::Atomic(kind);
                    }
                }
            } else if let Some(bytes) = inst.scan_width().filter(|_| self.slot_effects) {
                self.scan_string(bytes)?;
            } else if let Some(bytes) = repeat {
                ensure!(
                    inst.operands.is_empty() && inst.flow == Flow::Next,
                    "invalid string operation"
                );
                let copy = inst.mnemonic.starts_with("movs");
                let element = match bytes {
                    1 => Type::I8,
                    2 => Type::I16,
                    4 => Type::I32,
                    8 => Type::I64,
                    _ => bail!("REP element size"),
                };
                let dst = self.read(Rdi);
                let source = self.read(if copy { Rsi } else { Rax });
                let count = self.read(Rcx);
                let backwards = self.read(Df);
                self.emit(
                    Type::I1,
                    Op::RepeatString {
                        dst,
                        source,
                        count,
                        backwards,
                        element,
                        copy,
                    },
                );
                let stride = self.constant(Type::I64, u64::from(bytes));
                let distance = self.binary(Type::I64, Binary::Mul, count, stride);
                let zero = self.constant(Type::I64, 0);
                let reverse = self.binary(Type::I64, Binary::Sub, zero, distance);
                let delta = self.emit(
                    Type::I64,
                    Op::Select {
                        condition: backwards,
                        yes: reverse,
                        no: distance,
                    },
                );
                for (loc, input) in [(Rdi, dst), (Rsi, source)] {
                    if loc == Rdi || copy {
                        let next = self.binary(Type::I64, Binary::Add, input, delta);
                        self.outputs.insert(loc);
                        self.state.insert(loc, next);
                    }
                }
                self.outputs.insert(Rcx);
                self.state.insert(Rcx, zero);
            } else if self.independent
                && matches!(
                    inst.modifier,
                    Some("evex" | "evex.store" | "evex.z" | "evex.store.z")
                )
            {
                self.wide_instruction(
                    inst.mnemonic,
                    &inst.operands,
                    inst.modifier.is_some_and(|m| m.ends_with(".z")),
                )
                .with_context(|| format!("at {at:#x} ({inst})"))?;
            } else if self.slot_effects && inst.is_bnd_transfer() {
                // BND preserves the bound registers. Keep the exact prefix
                // in fixed selection and use the ordinary terminator below.
                ensure!(at == last.rva, "early BND transfer");
            } else if inst.modifier.is_some() {
                bail!("unsupported modifier at {at:#x} ({inst})");
            } else if inst.flow == Flow::Next {
                if inst.mnemonic == "lahf"
                    && let Some(g) = super::gadget::recognize(&block.instructions, index)
                {
                    let input = self.pack_flags();
                    self.lahf(input)?;
                    pending = Some((g, input));
                    (prior, saved) = (None, None);
                } else if pending.as_ref().is_some_and(|(g, _)| g.sahf_rva == at) {
                    let (g, input) = pending.take().unwrap();
                    let stage = g.stages.last().unwrap();
                    let overflow = *self.state.get(&Of).context("missing overflow from DEC")?;
                    let packed = self.emit(
                        Type::I16,
                        Op::FlagPreserve {
                            input,
                            prior,
                            saved: saved.context("missing flag byte")?,
                            overflow,
                            mask: g.mask,
                            rotate: stage.rotate,
                            slot: stage.slot,
                            save_slot: g.saved_ah,
                        },
                    );
                    for (loc, offset) in STATUS_BYTE {
                        self.flag_bit(loc, packed, offset);
                    }
                } else {
                    let final_or = pending
                        .as_ref()
                        .filter(|(g, _)| g.stages.last().unwrap().or_rva == at);
                    if final_or
                        .is_some_and(|(g, _)| g.initial_rotation.is_some() || g.stages.len() > 1)
                    {
                        prior = Some(self.get(Register {
                            loc: Rax,
                            ty: Type::I8,
                            offset: 8,
                        }));
                    }
                    let start = self.definitions.len();
                    self.instruction(inst)
                        .with_context(|| format!("at {at:#x} ({inst})"))?;
                    if final_or.is_some() {
                        saved = self.definitions[start..]
                            .iter()
                            .find(|d| matches!(d.op, Op::Load { .. }))
                            .map(|d| d.value);
                    }
                }
            } else {
                ensure!(at == last.rva, "early transfer at {at:#x}");
            }
            self.finish_flags(false);
            if inst.flow == Flow::Next {
                self.capture(block.begin_rva, Phase::After);
            }
            at = self.next_rva;
        }
        ensure!(at == block.end_rva, "incorrect block end at {at:#x}");
        Ok(None)
    }

    fn block(
        &mut self,
        graph: &Graph,
        block: &cfg::Block,
        linker: &mut Linker<'_, '_>,
    ) -> Result<Block> {
        let plan = self.independent.then(|| flag_plan(block));
        if let Some(site) = self.body(block, plan.as_deref())? {
            return Ok(Block {
                params: std::mem::take(&mut self.params),
                definitions: std::mem::take(&mut self.definitions),
                exit_rva: self.rva,
                exit: Exit::Finding {
                    site: Box::new(site),
                },
            });
        }
        let last = block.instructions.last().context("empty CFG block")?;
        let at = block.end_rva;
        let inst = &last.instruction;
        let edge = |kind| -> Result<&cfg::Edge> {
            let e = block
                .edges
                .iter()
                .find(|e| e.kind == kind)
                .context("missing CFG edge")?;
            let expected = match kind {
                EdgeKind::Fallthrough | EdgeKind::Continuation => Some(i64::from(at)),
                _ => inst.direct_target(),
            };
            ensure!(
                e.from_rva == last.rva && e.target_rva == expected,
                "inconsistent transfer at {:#x}",
                last.rva
            );
            Ok(e)
        };
        let local = |e: &cfg::Edge| -> Result<Target> {
            ensure!(
                e.resolution == Resolution::Block,
                "invalid local edge at {:#x}",
                last.rva
            );
            Ok(Target {
                rva: u32::try_from(e.target_rva.context("missing edge destination")?)?,
                arguments: Bindings::new(),
            })
        };
        let exit = match inst.flow {
            Flow::Call if block.edges.len() == 2 => {
                let next = edge(EdgeKind::Continuation)?;
                let continuation = if next.resolution == Resolution::RangeEnd {
                    None
                } else {
                    Some(local(next)?)
                };
                self.transfer(
                    graph,
                    inst,
                    edge(EdgeKind::Call)?,
                    continuation,
                    None,
                    linker,
                )
                .with_context(|| format!("call at {:#x} ({inst})", last.rva))?
            }
            Flow::Jump
                if linker.independent
                    && inst.direct_target().is_none()
                    && block
                        .edges
                        .first()
                        .is_some_and(|e| e.resolution == Resolution::Block) =>
            {
                let mut indirect = block.edges[0].clone();
                indirect.target_rva = None;
                indirect.resolution = Resolution::Indirect;
                let mut exit = self.transfer(graph, inst, &indirect, None, None, linker)?;
                let Exit::UnknownTarget { site } = &mut exit else {
                    bail!("expected register dispatch")
                };
                for edge in &block.edges {
                    ensure!(
                        edge.kind == EdgeKind::Jump && edge.from_rva == last.rva,
                        "invalid dispatch source"
                    );
                    site.dispatch.push(local(edge)?);
                }
                exit
            }
            Flow::Next | Flow::Jump if block.edges.len() == 1 => {
                let kind = if inst.flow == Flow::Next {
                    EdgeKind::Fallthrough
                } else {
                    EdgeKind::Jump
                };
                self.transfer(graph, inst, edge(kind)?, None, None, linker)?
            }
            Flow::Conditional if block.edges.len() == 2 => {
                let cc = inst.mnemonic.strip_prefix('j').unwrap_or(inst.mnemonic);
                self.begin_flags();
                let condition = self
                    .condition(cc)
                    .with_context(|| format!("at {:#x} ({inst})", last.rva))?;
                self.finish_flags(true);
                let taken = edge(EdgeKind::Taken)?;
                let fallthrough = edge(EdgeKind::Fallthrough)?;
                if fallthrough.resolution == Resolution::RangeEnd {
                    if taken.resolution == Resolution::Block {
                        let inverse = self.emit(Type::I1, Op::Not { source: condition });
                        self.transfer(
                            graph,
                            inst,
                            fallthrough,
                            Some(local(taken)?),
                            Some(inverse),
                            linker,
                        )?
                    } else {
                        self.transfer(graph, inst, taken, None, Some(condition), linker)?
                    }
                } else if taken.resolution == Resolution::Block {
                    Exit::Branch {
                        condition,
                        taken: local(taken)?,
                        otherwise: local(fallthrough)?,
                    }
                } else {
                    self.transfer(
                        graph,
                        inst,
                        taken,
                        Some(local(fallthrough)?),
                        Some(condition),
                        linker,
                    )?
                }
            }
            Flow::Return
                if inst.mnemonic == "ret"
                    && matches!(
                        inst.operands.as_slice(),
                        [] | [Operand::Immediate { raw: 0, .. }]
                    )
                    && block.edges.is_empty() =>
            {
                Exit::Return {
                    outputs: Bindings::new(),
                }
            }
            _ => bail!("unsupported control flow at {:#x} ({inst})", last.rva),
        };
        Ok(Block {
            params: std::mem::take(&mut self.params),
            definitions: std::mem::take(&mut self.definitions),
            exit_rva: last.rva,
            exit,
        })
    }
}

/// Turn one complete ordinary CFG into a verified SSA function. The original
/// source addresses and whether the entry was inferred travel with the IR.
pub fn lift(graph: &Graph) -> Result<Function> {
    lift_inner(graph, &mut Linker::default())
}

/// Lift the caller in isolation. Every call, including a recursive one, is
/// an observation before the transfer. Continuations are structural edges
/// only. Never substitute pre-call values for the state returned by a callee.
pub fn lift_independent(graph: &Graph) -> Result<Function> {
    isolated(graph, false, false)
}

/// For exact-slot leaf selection only. Ordinary analysis still stops
/// before observing processor state.
pub fn lift_processor_leaf(graph: &Graph) -> Result<Function> {
    ensure!(
        graph
            .instructions()
            .all(|i| i.instruction.flow != Flow::Call),
        "processor query with calls"
    );
    isolated(graph, true, false)
}

/// Only for fixed slots whose instruction and effect order will be verified.
pub fn lift_slot_effects(graph: &Graph) -> Result<Function> {
    isolated(graph, false, true)
}

fn isolated(graph: &Graph, processor: bool, slot_effects: bool) -> Result<Function> {
    lift_inner(
        graph,
        &mut Linker {
            survey: true,
            processor,
            slot_effects,
            // Independent roots cannot expand a call tree.
            large_root: true,
            independent: true,
            ..Linker::default()
        },
    )
}

/// Re-lift a closed set of compiler-generated graphs. Keep normal call
/// depth and instruction budgets and reject any unresolved boundary.
pub fn lift_module(graphs: &BTreeMap<u32, Graph>, entry: u32) -> Result<Function> {
    lift_module_with_contracts(graphs, entry, &BTreeMap::new())
}

/// Lift assuming the supplied direct thunk addresses implement their declared
/// contracts. The client must establish valid ranges and disjoint copy buffers.
/// Ordinary image lifting never enables these assumptions.
pub fn lift_module_with_contracts(
    graphs: &BTreeMap<u32, Graph>,
    entry: u32,
    contracts: &BTreeMap<u32, MemoryRoutine>,
) -> Result<Function> {
    ensure!(
        contracts.keys().all(|k| !graphs.contains_key(k)),
        "contract shadows a body"
    );
    let graph = graphs.get(&entry).context("missing module entry")?;
    ensure!(graph.range.begin_rva == entry, "incorrect module entry");
    let mut linker = Linker {
        module: Some(graphs),
        contracts: Some(contracts),
        survey: true,
        ..Default::default()
    };
    let f = lift_inner(graph, &mut linker)?;
    ensure!(
        !f.is_partial(),
        "module contains an unresolved exit or exceeds lift budgets"
    );
    Ok(f)
}

/// Lift an image entry together with a bounded tree of direct, recorded
/// callees. Every function must lift and verify in full before use.
pub fn lift_at(analyzer: &cfg::Analyzer<'_>, rva: u32) -> Result<Function> {
    lift_at_with_options(analyzer, rva, LiftOptions::default())
}

pub fn lift_at_with_options(
    analyzer: &cfg::Analyzer<'_>,
    rva: u32,
    options: LiftOptions,
) -> Result<Function> {
    ensure!(
        options.max_recursion_depth <= MAX_RECURSION,
        "recursion depth exceeds {MAX_RECURSION}"
    );
    let graph = graph_for_lift(analyzer, rva)?;
    let mut linker = Linker {
        analyzer: Some(analyzer),
        options,
        ..Linker::default()
    };
    lift_inner(&graph, &mut linker)
}

/// An oversized analysis root can include bounded closed leaves. The ordinary
/// lift and backend retain the original tree-wide budget.
pub(super) fn analysis_root(a: &cfg::Analyzer<'_>, graph: &Graph) -> Result<Function> {
    let mut linker = Linker {
        analyzer: Some(a),
        large_root: true,
        ..Linker::default()
    };
    lift_inner(graph, &mut linker)
}

/// Return flag versions alongside the verified root. The version IDs refer
/// to this function before optimization, never to a callee or rewritten IR.
pub fn lift_at_with_flags(a: &cfg::Analyzer<'_>, rva: u32) -> Result<(Function, FlagFlow)> {
    lift_at_with_flags_and_options(a, rva, LiftOptions::default())
}

pub fn lift_at_with_flags_and_options(
    a: &cfg::Analyzer<'_>,
    rva: u32,
    options: LiftOptions,
) -> Result<(Function, FlagFlow)> {
    ensure!(
        options.max_recursion_depth <= MAX_RECURSION,
        "recursion depth exceeds {MAX_RECURSION}"
    );
    let graph = graph_for_lift(a, rva)?;
    flag_root(a, &graph, options)
}

pub(super) fn flag_root(
    a: &cfg::Analyzer<'_>,
    graph: &Graph,
    options: LiftOptions,
) -> Result<(Function, FlagFlow)> {
    let (f, flow, _) = point::root(a, graph, options, None)?;
    Ok((f, flow))
}

// A register jump can be the only path to a local block. Reuse the SSA
// clobber check before seeding that block, and again after any block split.
// Do not consult caller inputs, snapshot bytes or pointer-slot contents.
pub fn graph_for_lift(a: &cfg::Analyzer<'_>, rva: u32) -> Result<Graph> {
    let mut starts = BTreeSet::new();
    let mut graph = a.at(rva)?;
    let map = a.map();
    let mut work = 0;
    loop {
        let before = starts.len();
        work += graph.instructions().count();
        if !graph.issues.is_empty() || work > MAX_INSTRUCTIONS * 8 {
            break;
        }
        for block in &graph.blocks {
            let Some(last) = block.instructions.last() else {
                continue;
            };
            if last.instruction.flow == Flow::Jump
                && let [op @ Operand::Register { bits: 64, .. }] =
                    last.instruction.operands.as_slice()
                && block
                    .instructions
                    .iter()
                    .any(|i| i.instruction.mnemonic == "mov")
            {
                let mut builder = Builder::default();
                if builder.body(block, None)?.is_some() {
                    continue;
                }
                if let TargetExpr::Absolute { address } = builder.register_target(*op)?
                    && let Some(dest) = map.to_rva(address, map.headers.preferred_base)
                    && (graph.range.begin_rva..graph.range.end_rva).contains(&dest)
                    && graph
                        .blocks
                        .binary_search_by_key(&dest, |b| b.begin_rva)
                        .is_err()
                {
                    starts.insert(dest);
                }
            }
        }
        if before == starts.len() {
            break;
        }
        graph = a.at_with_local_targets(rva, &starts)?;
    }
    Ok(graph)
}

/// One image survey job owns one decoded root. Only attach independently
/// verified leaves within a separate allowance. Open calls stay frontiers.
pub(super) fn survey_root(a: &cfg::Analyzer<'_>, graph: &Graph) -> Result<Function> {
    let mut linker = Linker {
        analyzer: Some(a),
        large_root: true,
        survey: true,
        leaf_budget: Some(MAX_INSTRUCTIONS),
        ..Default::default()
    };
    lift_inner(graph, &mut linker)
}

fn lift_inner(graph: &Graph, linker: &mut Linker<'_, '_>) -> Result<Function> {
    lift_roots(graph, linker, &BTreeSet::new())
}

/// Fixed-layout exception regions. Each additional entry consumes a fresh
/// set of machine parameters, never the outputs of an assumed normal call.
/// Kept separate from Function so single-entry passes cannot silently drop pads.
#[derive(Debug, serde::Serialize)]
pub struct ExceptionSsa {
    body: Function,
    entries: BTreeSet<u32>,
    table: cfg::ExceptionTable,
}

impl ExceptionSsa {
    /// Separate a verified multi-entry body from the scope table when
    /// placing the owner and its funclets in a single runtime group.
    pub fn into_regions(self) -> (RegionSsa, cfg::ExceptionTable) {
        (
            RegionSsa {
                body: self.body,
                entries: self.entries,
            },
            self.table,
        )
    }

    pub fn blocks(&self) -> &BTreeMap<u32, Block> {
        &self.body.blocks
    }
    pub fn entries(&self) -> &BTreeSet<u32> {
        &self.entries
    }
    pub fn table(&self) -> &cfg::ExceptionTable {
        &self.table
    }
    pub fn verify(&self) -> Result<()> {
        let start = self.body.range.begin_rva;
        let len = self
            .body
            .range
            .end_rva
            .checked_sub(start)
            .context("invalid exception range")?;
        for site in &self.table.ranges {
            ensure!(
                site.start_offset < site.end_offset && site.end_offset <= len,
                "invalid protected interval"
            );
            if let Some(offset) = site.landing_offset {
                ensure!(
                    offset < len && self.entries.contains(&(start + offset)),
                    "missing landing entry"
                );
            }
        }
        self.body.verify_frame(&mut Vec::new(), &self.entries)
    }
}

pub fn lift_exception_regions(
    graph: &Graph,
    table: &cfg::ExceptionTable,
    mut entries: BTreeSet<u32>,
) -> Result<ExceptionSsa> {
    let h = graph
        .exception
        .as_ref()
        .and_then(|e| e.handler.as_ref())
        .context("missing exception handler")?;
    ensure!(
        h.owner_rva == graph.range.begin_rva
            && h.target_rva == table.handler_rva
            && (table.matches_c_handler(h)
                || (h.dispatch
                    && (h.unwind || table.dispatch_only_for(h.owner_rva, h.target_rva)))),
        "handler identity mismatch"
    );
    for offset in table.ranges.iter().filter_map(|s| s.landing_offset) {
        entries.insert(
            graph
                .range
                .begin_rva
                .checked_add(offset)
                .context("landing address overflow")?,
        );
    }
    let body = region_body(graph, &entries, false, false)?;
    let result = ExceptionSsa {
        body,
        entries,
        table: table.clone(),
    };
    result.verify()?;
    Ok(result)
}

/// Exact-layout regions with separate incoming states. An additional
/// root is evidence of code, never an inferred branch or an ABI signature.
#[derive(Debug, serde::Serialize)]
pub struct RegionSsa {
    body: Function,
    entries: BTreeSet<u32>,
}
impl RegionSsa {
    pub fn blocks(&self) -> &BTreeMap<u32, Block> {
        &self.body.blocks
    }
    pub fn entries(&self) -> &BTreeSet<u32> {
        &self.entries
    }
    pub fn verify(&self) -> Result<()> {
        self.body.verify_frame(&mut Vec::new(), &self.entries)
    }
}
pub fn lift_regions(graph: &Graph, entries: BTreeSet<u32>) -> Result<RegionSsa> {
    regions(graph, entries, false)
}

/// Slot effects at separately evidenced leaders. Only for exact
/// instruction and effect replay at the original offsets.
pub fn lift_slot_regions(graph: &Graph, entries: BTreeSet<u32>) -> Result<RegionSsa> {
    regions(graph, entries, true)
}

fn regions(graph: &Graph, entries: BTreeSet<u32>, slot_effects: bool) -> Result<RegionSsa> {
    ensure!(
        graph.exception.is_none() && !entries.is_empty(),
        "expected disconnected non-handler regions"
    );
    let result = RegionSsa {
        body: region_body(graph, &entries, slot_effects, false)?,
        entries,
    };
    result.verify()?;
    Ok(result)
}

/// Single-entry processor queries for exact slot replay. The caller must
/// separately prove the frame, implicit register effects and call boundary.
pub fn lift_processor_region(graph: &Graph) -> Result<RegionSsa> {
    ensure!(
        graph.exception.is_none(),
        "processor region with exception entries"
    );
    let entries = BTreeSet::from([graph.range.begin_rva]);
    let result = RegionSsa {
        body: region_body(graph, &entries, false, true)?,
        entries,
    };
    result.verify()?;
    Ok(result)
}

fn region_body(
    graph: &Graph,
    entries: &BTreeSet<u32>,
    slot_effects: bool,
    processor: bool,
) -> Result<Function> {
    let mut linker = Linker {
        processor,
        slot_effects,
        survey: true,
        large_root: true,
        independent: true,
        ..Linker::default()
    };
    let body = lift_roots(graph, &mut linker, entries)?;
    // Check exact leader coverage, including independently supplied case
    // roots. A finding can end lifting before the end of its source block.
    for src in &graph.blocks {
        let Some(block) = body.blocks.get(&src.begin_rva) else {
            bail!("uncovered region block at {:#x}", src.begin_rva);
        };
        if let Exit::Finding { site } = &block.exit
            && site.finding.kind != FindingKind::Trap
        {
            bail!(
                "unsupported region finding at {:#x} ({})",
                site.finding.site_rva,
                site.finding.mnemonic
            );
        }
    }
    ensure!(
        body.blocks.len() == graph.blocks.len()
            && entries.iter().all(|r| body.blocks.contains_key(r)),
        "inconsistent region leaders"
    );
    Ok(body)
}

fn lift_roots(
    graph: &Graph,
    linker: &mut Linker<'_, '_>,
    roots: &BTreeSet<u32>,
) -> Result<Function> {
    if let Some(a) = linker.analyzer
        && let Some(f) = a
            .map()
            .findings
            .iter()
            .find(|f| f.function_rva == Some(graph.range.begin_rva))
    {
        bail!("inspection finding at {:#x}: {}", f.at_rva, f.reason);
    }
    if let Some(issue) = graph.issues.first() {
        bail!("graph issue at {:#x}: {}", issue.at_rva, issue.reason);
    }
    linker.instructions += graph.instructions().count();
    ensure!(
        linker.instructions <= MAX_INSTRUCTIONS
            || (linker.large_root
                && linker.path.is_empty()
                && linker.instructions
                    <= if linker.survey {
                        cfg::SURVEY_INSTRUCTIONS
                    } else {
                        MAX_ANALYSIS_INSTRUCTIONS
                    }),
        "call tree at {:#x} exceeds {MAX_INSTRUCTIONS} instructions",
        graph.range.begin_rva
    );
    if linker.large_root
        && !linker.survey
        && linker.path.is_empty()
        && linker.instructions > MAX_INSTRUCTIONS
    {
        linker.leaf_budget =
            Some(MAX_INSTRUCTIONS.min(MAX_ANALYSIS_INSTRUCTIONS - linker.instructions));
    }
    linker.path.push(graph.range.begin_rva);
    let mut builder = Builder {
        independent: linker.independent,
        // A register jump may use an inline table even before its case
        // edges resolve. Keep such graphs on the fixed-slot path that
        // proves selector repair space and rechecks the table entries.
        region_fences: !roots.is_empty()
            && !graph.instructions().any(|l| {
                l.instruction.flow == Flow::Jump
                    && matches!(l.instruction.operands.as_slice(), [Operand::Register { .. }])
            }),
        processor: linker.processor,
        slot_effects: linker.slot_effects,
        flags: linker.flags.take(),
        point: linker.point.take(),
        ..Builder::default()
    };
    builder.outputs.insert(Rax);
    builder.outputs.extend(Location::FLAGS);
    if linker.survey {
        builder.outputs.extend(Location::GPRS);
    }
    let mut blocks = BTreeMap::new();
    let mut states = BTreeMap::new();
    let mut predecessors = BTreeMap::<u32, Vec<u32>>::new();
    let mut previous = graph.range.begin_rva;
    for block in &graph.blocks {
        let at = block.begin_rva;
        ensure!(
            at >= previous && block.end_rva <= graph.range.end_rva,
            "invalid block ordering at {at:#x}"
        );
        previous = block.end_rva;
    }
    // A local CALL destination is not an intraprocedural successor. A new
    // leader can also break a previously observed MOV/transfer pair.
    let mut reachable = roots.clone();
    reachable.insert(graph.range.begin_rva);
    while let Some(at) = reachable.pop_first() {
        if blocks.contains_key(&at) {
            continue;
        }
        let index = graph
            .blocks
            .binary_search_by_key(&at, |b| b.begin_rva)
            .map_err(|_| anyhow::anyhow!("missing CFG target at {at:#x}"))?;
        let ir = builder.block(graph, &graph.blocks[index], linker)?;
        for target in ir.exit.edges(None) {
            predecessors.entry(target.rva).or_default().push(at);
            reachable.insert(target.rva);
        }
        states.insert(at, std::mem::take(&mut builder.state));
        blocks.insert(at, ir);
    }
    // A VEX write clears lanes above the encoded width. Carry these
    // definitions through every frontier, including paths on which the
    // destination was untouched. A linked call still needs a separate ABI
    // proof. Mask registers and ZMM16..31 remain outside this contract.
    let locations = || {
        builder
            .outputs
            .iter()
            .chain(blocks.values().flat_map(|b| b.params.keys()))
    };
    let upper = locations().any(|l| matches!(l, Location::Vector { lane: 4.., .. }));
    let extended =
        locations().any(|l| matches!(l, Location::Mask(_) | Location::Vector { reg: 16.., .. }));
    if upper || extended {
        for (&at, block) in &mut blocks {
            let inputs = match &mut block.exit {
                Exit::UnknownTarget { site } => &mut site.inputs,
                Exit::Finding { site } => &mut site.inputs,
                Exit::Call { .. } => anyhow::bail!("wide vector state at external boundary"),
                _ => continue,
            };
            ensure!(
                builder.independent && !extended,
                "wide vector state at external boundary"
            );
            let state = states.get_mut(&at).context("missing frontier state")?;
            for reg in 0..16 {
                for lane in 4..8 {
                    let loc = Location::Vector { reg, lane };
                    let value = *state.entry(loc).or_insert_with(|| {
                        let id = fresh(&mut builder.next);
                        block.params.insert(loc, id);
                        id
                    });
                    inputs.insert(loc, value);
                }
            }
        }
    }
    // Backward demand propagation inserts just the parameters needed by
    // local reads, pass-through paths and the shared return-state contract.
    let mut pending = VecDeque::new();
    for (&at, b) in &blocks {
        if matches!(b.exit, Exit::Return { .. }) {
            pending.extend(builder.outputs.iter().map(|&k| (at, k)));
        }
        if let Some(prev) = predecessors.get(&at) {
            for &p in prev {
                pending.extend(b.params.keys().map(|&k| (p, k)));
            }
        }
    }
    while let Some((at, loc)) = pending.pop_front() {
        let state = states.get_mut(&at).context("missing source block")?;
        if state.contains_key(&loc) {
            continue;
        }
        let id = fresh(&mut builder.next);
        state.insert(loc, id);
        blocks.get_mut(&at).unwrap().params.insert(loc, id);
        if let Some(prev) = predecessors.get(&at) {
            pending.extend(prev.iter().map(|&p| (p, loc)));
        }
    }
    let params: BTreeMap<_, _> = blocks
        .iter()
        .map(|(&at, b)| (at, b.params.keys().copied().collect::<Vec<_>>()))
        .collect();
    for (&at, b) in &mut blocks {
        let state = &states[&at];
        let bind = |t: &mut Target| -> Result<()> {
            let keys = params
                .get(&t.rva)
                .with_context(|| format!("missing block at {:#x}", t.rva))?;
            t.arguments.extend(keys.iter().map(|&k| (k, state[&k])));
            Ok(())
        };
        match &mut b.exit {
            Exit::Finding { .. } => {}
            Exit::UnknownTarget { site } => {
                if let Some(t) = &mut site.continuation {
                    bind(t)?;
                }
                for t in &mut site.dispatch {
                    bind(t)?;
                }
            }
            Exit::Call { site } => bind(&mut site.continuation)?,
            Exit::Jump { target } | Exit::DirectJump { target, .. } => bind(target)?,
            Exit::Branch {
                taken, otherwise, ..
            } => {
                bind(taken)?;
                bind(otherwise)?;
            }
            Exit::Return { outputs } => {
                outputs.extend(builder.outputs.iter().map(|&k| (k, state[&k])))
            }
        }
    }
    let f = Function {
        range: graph.range,
        origin: graph.origin,
        blocks,
    };
    f.verify_frame(&mut Vec::new(), roots)?;
    linker.path.pop();
    linker.flags = builder.flags;
    linker.point = builder.point;
    Ok(f)
}

// Build one instruction's typed pattern in a fresh SSA namespace. Matching
// uses only explicit operands and IR, never the original instruction bytes.
pub struct Pattern {
    pub params: Bindings,
    pub results: Bindings,
    pub definitions: Vec<Definition>,
    pub predicate: Option<Value>,
    pub address: Option<Value>,
}

pub fn pattern(at: u32, i: &Decoded, inverse: bool) -> Result<Pattern> {
    pattern_with_flags(at, i, inverse, None)
}

pub fn pattern_with_flags(
    at: u32,
    i: &Decoded,
    inverse: bool,
    demand: Option<FlagDemand>,
) -> Result<Pattern> {
    let mut b = Builder {
        independent: true,
        processor: true,
        slot_effects: true,
        rva: at,
        next_rva: at.checked_add(i.len.into()).context("source wraps")?,
        ..Default::default()
    };
    let mut predicate = None;
    let mut address = None;
    match i.flow {
        Flow::Next => {
            let block = cfg::Block {
                begin_rva: at,
                end_rva: b.next_rva,
                edges: vec![],
                instructions: vec![cfg::Located {
                    rva: at,
                    instruction: i.clone(),
                }],
            };
            ensure!(
                b.body(&block, demand.as_ref().map(std::slice::from_ref))?
                    .is_none(),
                "no pattern for an unsupported finding"
            );
        }
        Flow::Conditional => {
            let condition = b.condition(i.mnemonic.strip_prefix('j').context("condition code")?)?;
            predicate = Some(if inverse {
                b.emit(Type::I1, Op::Not { source: condition })
            } else {
                condition
            });
        }
        Flow::Call | Flow::Jump => {
            if let [op @ Operand::Memory { .. }] = i.operands.as_slice() {
                address = Some(b.address(*op, true)?);
            }
        }
        Flow::Return | Flow::Trap => {}
    }
    b.state.retain(|loc, id| b.params.get(loc) != Some(id));
    Ok(Pattern {
        params: b.params,
        results: b.state,
        definitions: b.definitions,
        predicate,
        address,
    })
}
