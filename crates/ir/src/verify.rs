use anyhow::{Context, Result, ensure};
use std::collections::{BTreeSet, VecDeque};

use super::{
    Binary, Bindings, Definition, DirectCall, Exit, Function, Location, MAX_CALL_DEPTH, Op, Target,
    Type, Value,
};
use super::{FindingKind, FrontierKind, MAX_RECURSION, TargetExpr, Transfer};
use crate::cfg::Origin;

type Types = Vec<Option<(u32, Type)>>;

fn define(types: &mut Types, block: u32, value: Value, ty: Type) -> Result<()> {
    let slot = types
        .get_mut(value.0 as usize)
        .with_context(|| format!("out-of-range definition {value}"))?;
    ensure!(slot.is_none(), "duplicate definition of {value}");
    *slot = Some((block, ty));
    Ok(())
}

fn check_op(d: &Definition, get: impl Fn(Value) -> Result<Type>) -> Result<()> {
    let ty = d.ty;
    let memory = |range, alignment| match range {
        super::RangeTag::Vector512Start => ty == Type::I64 && matches!(alignment, 1 | 64),
        super::RangeTag::Vector256Start => ty == Type::I64 && matches!(alignment, 1 | 32),
        super::RangeTag::StreamingVector512Start => {
            matches!(d.op, Op::Store { .. }) && ty == Type::I64 && alignment == 64
        }
        super::RangeTag::StreamingVector256Start => {
            matches!(d.op, Op::Store { .. }) && ty == Type::I64 && alignment == 32
        }
        super::RangeTag::StreamingVectorStart => {
            matches!(d.op, Op::Store { .. }) && ty == Type::I64 && alignment == 16
        }
        super::RangeTag::Streaming => {
            matches!(d.op, Op::Store { .. })
                && matches!(ty, Type::I32 | Type::I64)
                && alignment == 1
        }
        super::RangeTag::VectorStart => ty == Type::I64 && matches!(alignment, 1 | 16),
        _ => ty != Type::I1 && alignment == 1,
    };
    let fits = |source: Type, part: Type, offset: u8| {
        u16::from(offset) + u16::from(part.bits()) <= u16::from(source.bits())
    };
    let valid = match d.op {
        Op::MaskedBytes {
            address,
            data,
            fallback,
            mask,
            lane,
            store,
        } => {
            ty == Type::I64
                && lane < 8
                && (!store || address.is_some())
                && address
                    .map(&get)
                    .transpose()?
                    .is_none_or(|t| t == Type::I64)
                && get(data)? == ty
                && get(fallback)? == ty
                && get(mask)? == ty
        }
        Op::SimdLane { inputs, .. } => {
            ty == Type::I64 && inputs.into_iter().all(|v| get(v).ok() == Some(Type::I64))
        }
        Op::ScalarFloat { kind, lhs, rhs } => kind.valid(get(lhs)?, get(rhs)?, ty),
        Op::ScanLast { scan } => get(scan)? == Type::I64 && ty != Type::I1,
        Op::ScanString {
            dst,
            source,
            count,
            backwards,
            element,
        } => {
            element != Type::I1
                && ty == Type::I64
                && get(dst)? == Type::I64
                && get(source)? == element
                && get(count)? == Type::I64
                && get(backwards)? == Type::I1
        }
        Op::RepeatString {
            dst,
            source,
            count,
            backwards,
            element,
            ..
        } => {
            element != Type::I1
                && ty == Type::I1
                && get(dst)? == Type::I64
                && get(source)? == Type::I64
                && get(count)? == Type::I64
                && get(backwards)? == Type::I1
        }
        Op::Prefetch { address, .. } => ty == Type::I1 && get(address)? == Type::I64,
        Op::ProcessorRead { source, selector } => match source {
            super::ProcessorSource::Mxcsr => ty == Type::I32 && selector.is_none(),
            super::ProcessorSource::Timestamp | super::ProcessorSource::Cr8 => {
                ty == Type::I64 && selector.is_none()
            }
            super::ProcessorSource::Counter | super::ProcessorSource::ModelRegister => {
                ty == Type::I64 && selector.map(&get).transpose()? == Some(Type::I32)
            }
        },
        Op::WriteCr8 { source } => ty == Type::I1 && get(source)? == Type::I64,
        Op::WriteMxcsr { source } => ty == Type::I1 && get(source)? == Type::I32,
        Op::ProcessorWrite {
            selector,
            low,
            high,
        } => {
            ty == Type::I1
                && get(selector)? == Type::I32
                && get(low)? == Type::I32
                && get(high)? == Type::I32
        }
        Op::PortIo { port, output } => {
            get(port)? == Type::I16
                && matches!(ty, Type::I8 | Type::I16 | Type::I32)
                && output.map(&get).transpose()?.is_none_or(|t| t == ty)
        }
        Op::ProcessorQuery {
            leaf,
            selector,
            output,
        } => {
            ty == Type::I32
                && get(selector)? == Type::I32
                && match leaf {
                    Some(value) => get(value)? == Type::I32 && output < 4,
                    None => matches!(output, 0 | 2),
                }
        }
        Op::LFence | Op::SystemBarrier { .. } => ty == Type::I1,
        Op::KnownPrefix { source } => ty == get(source)?,
        Op::ByteSwap { source } => matches!(ty, Type::I32 | Type::I64) && get(source)? == ty,
        Op::FlagPreserve {
            input,
            prior,
            saved,
            overflow,
            ..
        } => {
            ty == Type::I16
                && get(input)? == Type::I16
                && prior.map(&get).transpose()?.is_none_or(|ty| ty == Type::I8)
                && get(saved)? == Type::I8
                && get(overflow)? == Type::I1
        }
        Op::Divide {
            high, low, divisor, ..
        } => ty != Type::I1 && get(high)? == ty && get(low)? == ty && get(divisor)? == ty,
        Op::Count { source, .. } => ty == get(source)? && ty != Type::I1,
        Op::Load {
            address,
            alignment,
            range,
            ..
        } => get(address)? == Type::I64 && memory(range, alignment),
        Op::Store {
            address,
            source,
            alignment,
            range,
        } => get(address)? == Type::I64 && get(source)? == ty && memory(range, alignment),
        Op::Constant { bits } => bits <= ty.mask(),
        Op::Undefined => true,
        Op::Extract { source, offset } => fits(get(source)?, ty, offset),
        Op::Insert { base, part, offset } => get(base)? == ty && fits(ty, get(part)?, offset),
        Op::Extend { source, .. } => get(source)?.bits() < ty.bits(),
        Op::Not { source } => get(source)? == ty,
        Op::FlagBundle {
            kind,
            lhs,
            rhs,
            first,
            result,
            ..
        } => {
            let width = get(result)?;
            ty == Type::I16
                && width.bits() >= 8
                && get(lhs)? == width
                && get(rhs)? == width
                && get(first)? == width
                && (kind != super::FlagKind::Logic || first == result)
        }
        Op::Parity { source } => get(source)?.bits() >= 8 && ty == Type::I1,
        Op::Binary { kind, lhs, rhs } => {
            let left = get(lhs)?;
            left == get(rhs)?
                && (!matches!(kind, Binary::Pext | Binary::Pdep)
                    || matches!(left, Type::I32 | Type::I64))
                && ty
                    == if matches!(kind, Binary::Eq | Binary::Ult) {
                        Type::I1
                    } else {
                        left
                    }
        }
        Op::Select { condition, yes, no } => {
            get(condition)? == Type::I1 && get(yes)? == ty && get(no)? == ty
        }
    };
    ensure!(
        valid,
        "invalid type or width for {}:{} = {}",
        d.value,
        ty,
        d.op
    );
    Ok(())
}

impl Function {
    /// Value IDs are dense within this frame. Each callee starts at zero.
    pub fn value_count(&self) -> usize {
        self.blocks
            .values()
            .map(|b| {
                b.params.len()
                    + b.definitions.len()
                    + match &b.exit {
                        Exit::Call { site } => site.outputs.len(),
                        _ => 0,
                    }
            })
            .sum()
    }

    /// Each block uses only its own parameters and prior definitions. This
    /// local rule plus edge checks enforces dominance even across backedges.
    pub fn verify(&self) -> Result<()> {
        self.verify_frame(&mut Vec::new(), &BTreeSet::new())
    }

    pub(super) fn verify_frame(&self, path: &mut Vec<u32>, roots: &BTreeSet<u32>) -> Result<()> {
        let entry = self.range.begin_rva;
        let end = self.range.end_rva;
        path.push(entry);
        let unique = path.iter().collect::<BTreeSet<_>>().len();
        ensure!(
            unique <= MAX_CALL_DEPTH + 1 && path.len() - unique <= MAX_RECURSION,
            "excessive call depth at {entry:#x}"
        );
        ensure!(
            self.blocks.contains_key(&entry),
            "missing entry block {entry:#x}"
        );
        let mut types = vec![None; self.value_count()];
        let mut pending = VecDeque::from([entry]);
        for &root in roots {
            ensure!(
                self.blocks.contains_key(&root),
                "missing exceptional root {root:#x}"
            );
            pending.push_back(root);
        }
        let mut seen = BTreeSet::new();
        let mut outputs: Option<&Bindings> = None;
        // Upper lanes at any exit or block input require a complete,
        // consistent 512-bit snapshot at every external frontier.
        let upper = self.blocks.values().any(|block| {
            let high = |l: &Location| matches!(l, Location::Vector { lane: 4.., .. });
            block.params.keys().any(high)
                || match &block.exit {
                    Exit::UnknownTarget { site } => site.inputs.keys().any(high),
                    Exit::Finding { site } => site.inputs.keys().any(high),
                    Exit::Return { outputs } => outputs.keys().any(high),
                    _ => false,
                }
        });
        let mut forwarded = Vec::new();
        while let Some(at) = pending.pop_front() {
            if !seen.insert(at) {
                continue;
            }
            let block = &self.blocks[&at];
            ensure!(
                (entry..end).contains(&at) && (at..end).contains(&block.exit_rva),
                "invalid block span at {at:#x}"
            );
            let get = |types: &Types, v: Value| -> Result<Type> {
                let (owner, ty) = types
                    .get(v.0 as usize)
                    .copied()
                    .flatten()
                    .with_context(|| format!("undefined {v} in block {at:#x}"))?;
                ensure!(owner == at, "nonlocal use of {v} in block {at:#x}");
                Ok(ty)
            };
            for (&loc, &value) in &block.params {
                define(&mut types, at, value, loc.ty())?;
            }
            let mut atomic = None;
            let mut scan_result = None;
            for d in &block.definitions {
                if let Op::ScanLast { scan } = d.op {
                    ensure!(
                        scan_result == Some((scan, d.ty, d.rva)),
                        "unmatched scan projection"
                    );
                }
                scan_result = match d.op {
                    Op::ScanString { element, .. } => Some((d.value, element, d.rva)),
                    _ => None,
                };
                ensure!(
                    (at..=block.exit_rva).contains(&d.rva),
                    "invalid source RVA for {}",
                    d.value
                );
                check_op(d, |v| get(&types, v)).with_context(|| format!("at {:#x}", d.rva))?;
                match d.op {
                    Op::Load {
                        address,
                        range: super::RangeTag::Atomic(kind),
                        forwarded_from,
                        ..
                    } => {
                        ensure!(
                            atomic.is_none() && forwarded_from.is_none(),
                            "invalid atomic load at {:#x}",
                            d.rva
                        );
                        atomic = Some((d.rva, kind, address, d.ty));
                    }
                    Op::Store {
                        address,
                        range: super::RangeTag::Atomic(kind),
                        ..
                    } => {
                        ensure!(
                            atomic.take() == Some((d.rva, kind, address, d.ty)),
                            "unpaired atomic store at {:#x}",
                            d.rva
                        );
                    }
                    op if op.is_memory_effect() => ensure!(
                        atomic.is_none(),
                        "interleaved atomic effects at {:#x}",
                        d.rva
                    ),
                    _ => {}
                }
                if let Op::Load {
                    forwarded_from: Some(store),
                    ..
                } = d.op
                {
                    forwarded.push((d.value, store));
                }
                define(&mut types, at, d.value, d.ty)?;
            }
            ensure!(atomic.is_none(), "unterminated atomic operation at {at:#x}");
            if let Exit::Call { site } = &block.exit {
                let callee = &site.callee;
                let dest = site.target_rva;
                ensure!(
                    (callee.origin == Origin::Runtime || super::lift::canonical_contract(callee))
                        && callee.range.begin_rva == dest
                        && (callee.range.end_rva <= entry
                            || dest >= end
                            || (dest == entry
                                && callee.range.end_rva == end
                                && self.origin == Origin::Runtime)),
                    "invalid callee range at {at:#x}"
                );
                ensure!(
                    ((if site.preferred_base.is_some() { 2 } else { 5 })..=15)
                        .contains(&site.instruction_len)
                        && block.exit_rva.checked_add(site.instruction_len.into())
                            == Some(site.continuation.rva),
                    "invalid call continuation at {at:#x}"
                );
                callee
                    .verify_frame(path, &BTreeSet::new())
                    .with_context(|| format!("callee {dest:#x}"))?;
                let params = &callee.blocks[&dest].params;
                ensure!(
                    DirectCall::ABI_INPUTS
                        .iter()
                        .chain(params.keys())
                        .all(|k| site.inputs.contains_key(k)),
                    "missing call inputs at {at:#x}"
                );
                for (&loc, &id) in &site.inputs {
                    ensure!(
                        get(&types, id)? == loc.ty(),
                        "invalid call input {loc} at {at:#x}"
                    );
                }
                ensure!(
                    match callee.return_state() {
                        Some(returned) => returned.keys().eq(site.outputs.keys()),
                        None => site.outputs.is_empty(),
                    },
                    "wrong call results at {at:#x}"
                );
                for (&loc, &id) in &site.outputs {
                    define(&mut types, at, id, loc.ty())?;
                }
            }
            let state = |args: &Bindings| -> Result<()> {
                for (&loc, &v) in args {
                    ensure!(
                        get(&types, v)? == loc.ty(),
                        "wrong type for {loc} at {at:#x}"
                    );
                }
                Ok(())
            };
            let mut target = |t: &Target| -> Result<()> {
                let next = self
                    .blocks
                    .get(&t.rva)
                    .with_context(|| format!("missing target {:#x}", t.rva))?;
                ensure!(
                    next.params.keys().eq(t.arguments.keys()),
                    "wrong arguments for {:#x} at {at:#x}",
                    t.rva
                );
                state(&t.arguments)?;
                pending.push_back(t.rva);
                Ok(())
            };
            match &block.exit {
                Exit::Finding { site } => {
                    let f = &site.finding;
                    ensure!(
                        Location::boundary(upper).eq(site.inputs.keys().copied()),
                        "incomplete finding state at {at:#x}"
                    );
                    state(&site.inputs)?;
                    let rep = f.kind == FindingKind::UnsupportedMemoryLoop;
                    ensure!(
                        f.site_rva == block.exit_rva
                            && (1..=15).contains(&f.instruction_len)
                            && f.site_rva
                                .checked_add(f.instruction_len.into())
                                .is_some_and(|n| n <= end)
                            && FindingKind::classify(rep.then_some("rep"), f.mnemonic)
                                == Some(f.kind)
                            && f.count == rep.then(|| site.inputs[&Location::Rcx])
                            && match f.mnemonic {
                                "int" => f.vector.is_some(),
                                "int3" => f.vector == Some(3),
                                _ => f.vector.is_none(),
                            },
                        "invalid finding at {at:#x}"
                    );
                }
                Exit::UnknownTarget { site } => {
                    let f = &site.frontier;
                    let next = block
                        .exit_rva
                        .checked_add(site.instruction_len.into())
                        .context("frontier instruction wraps")?;
                    ensure!(
                        f.site_rva == block.exit_rva
                            && !f.verified
                            && (1..=15).contains(&site.instruction_len)
                            && next <= end,
                        "invalid frontier at {at:#x}"
                    );
                    ensure!(
                        Location::boundary(upper).eq(site.inputs.keys().copied()),
                        "incomplete frontier state at {at:#x}"
                    );
                    state(&site.inputs)?;
                    if let Some(&v) = f.target.operand() {
                        ensure!(
                            get(&types, v)? == Type::I64,
                            "invalid frontier expression at {at:#x}"
                        );
                    }
                    let call = matches!(f.transfer, Transfer::DirectCall | Transfer::IndirectCall);
                    if call {
                        ensure!(
                            site.condition.is_none()
                                && site.otherwise.is_none()
                                && site.dispatch.is_empty()
                                && f.continuation_rva.is_none_or(|pc| pc == next),
                            "ambiguous opaque memory continuation at {at:#x}"
                        );
                    }
                    let indirect = f.target.operand().is_some();
                    let valid = match f.kind {
                        FrontierKind::IndirectCall => {
                            indirect && f.transfer == Transfer::IndirectCall
                        }
                        FrontierKind::IndirectJump => {
                            indirect && f.transfer == Transfer::IndirectJump
                        }
                        FrontierKind::DepthLimit => {
                            f.transfer == Transfer::DirectCall
                                && matches!(f.target, TargetExpr::Rva { .. })
                        }
                        FrontierKind::CrossRange | FrontierKind::InferredEntry => {
                            matches!(f.target, TargetExpr::Rva { .. })
                                && matches!(f.transfer, Transfer::DirectCall | Transfer::DirectJump)
                        }
                        FrontierKind::Gap => {
                            !indirect
                                && matches!(f.transfer, Transfer::DirectCall | Transfer::DirectJump)
                        }
                    };
                    ensure!(valid, "inconsistent frontier classification at {at:#x}");
                    if !site.dispatch.is_empty() {
                        ensure!(
                            f.transfer == Transfer::IndirectJump
                                && matches!(f.target, TargetExpr::Register { .. })
                                && site.dispatch.len() <= 512
                                && site.dispatch.windows(2).all(|t| t[0].rva < t[1].rva),
                            "invalid local dispatch"
                        );
                        for t in &site.dispatch {
                            target(t)?;
                            ensure!(
                                t.arguments
                                    .iter()
                                    .all(|(loc, id)| site.inputs.get(loc) == Some(id)),
                                "dispatch state drift"
                            );
                        }
                    }
                    if let Some(v) = site.condition {
                        ensure!(
                            f.transfer == Transfer::DirectJump && get(&types, v)? == Type::I1,
                            "invalid frontier condition at {at:#x}"
                        );
                    }
                    let expected = if let Some(other) = &site.otherwise {
                        ensure!(
                            site.condition.is_some()
                                && next == end
                                && other.site_rva == f.site_rva
                                && other.kind == FrontierKind::Gap
                                && other.transfer == Transfer::DirectJump
                                && other.target == TargetExpr::Rva { rva: end }
                                && !other.verified
                                && other.continuation_rva.is_none(),
                            "invalid frontier fallthrough at {at:#x}"
                        );
                        None
                    } else if site.condition.is_some() && next == end {
                        ensure!(
                            f.kind == FrontierKind::Gap
                                && f.target == TargetExpr::Rva { rva: end }
                                && site.continuation.is_some(),
                            "invalid range end at {at:#x}"
                        );
                        site.continuation.as_ref().map(|t| t.rva)
                    } else {
                        ((call && next < end) || site.condition.is_some()).then_some(next)
                    };
                    ensure!(
                        f.continuation_rva == expected
                            && site.continuation.as_ref().map(|t| t.rva) == expected,
                        "invalid frontier continuation at {at:#x}"
                    );
                    if let Some(t) = &site.continuation {
                        target(t)?;
                    }
                }
                Exit::DirectJump {
                    target: t,
                    image_base,
                    ..
                } => {
                    ensure!(
                        get(&types, *image_base)? == Type::I64,
                        "invalid image base at {at:#x}"
                    );
                    target(t)?;
                }
                Exit::Call { site } => target(&site.continuation)?,
                Exit::Jump { target: t } => target(t)?,
                Exit::Branch {
                    condition,
                    taken,
                    otherwise,
                } => {
                    ensure!(
                        get(&types, *condition)? == Type::I1,
                        "non-boolean branch at {at:#x}"
                    );
                    target(taken)?;
                    target(otherwise)?;
                }
                Exit::Return { outputs: args } => {
                    ensure!(
                        args.contains_key(&Location::Rax)
                            && Location::FLAGS.iter().all(|k| args.contains_key(k)),
                        "incomplete return state at {at:#x}"
                    );
                    if let Some(previous) = outputs {
                        ensure!(
                            previous.keys().eq(args.keys()),
                            "inconsistent return locations at {at:#x}"
                        );
                    }
                    outputs = Some(args);
                    state(args)?;
                }
            }
        }
        ensure!(seen.len() == self.blocks.len(), "unreachable SSA block");
        if !forwarded.is_empty() {
            let plan = super::optimize::memory_flow::plan(self, true);
            for (load, store) in forwarded {
                ensure!(
                    plan.get(&load).and_then(|p| p.cross_block) == Some(store),
                    "unproven store {store} for load {load}"
                );
            }
        }
        path.pop();
        Ok(())
    }
}
