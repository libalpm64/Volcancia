//! Common traversal for dataflow, verification and lowering.
use super::{Exit, Op, Target, Value};

impl Exit {
    pub(super) fn rewrite(
        &mut self,
        mut value: impl FnMut(&mut Value),
        mut edge: impl FnMut(&mut Target),
    ) {
        match self {
            Exit::Finding { site } => {
                if let Some(count) = &mut site.finding.count {
                    value(count);
                }
                site.inputs.values_mut().for_each(value);
            }
            Exit::UnknownTarget { site } => {
                if let Some(v) = site.frontier.target.operand_mut() {
                    value(v);
                }
                if let Some(v) = &mut site.condition {
                    value(v);
                }
                site.inputs.values_mut().for_each(value);
                if let Some(t) = &mut site.continuation {
                    edge(t);
                }
                site.dispatch.iter_mut().for_each(edge);
            }
            Exit::DirectJump {
                image_base, target, ..
            } => {
                value(image_base);
                edge(target);
            }
            Exit::Call { site } => {
                site.inputs.values_mut().for_each(value);
                edge(&mut site.continuation);
            }
            Exit::Jump { target } => edge(target),
            Exit::Branch {
                condition,
                taken,
                otherwise,
            } => {
                value(condition);
                edge(taken);
                edge(otherwise);
            }
            Exit::Return { outputs } => outputs.values_mut().for_each(value),
        }
    }

    /// Return local successor edges. Pass a known branch flag to choose one arm.
    /// A call exposes its continuation, never the callee's entry.
    pub fn edges(&self, flag: Option<u64>) -> impl Iterator<Item = &Target> {
        match self {
            Self::UnknownTarget { site } => [site.continuation.as_ref(), None],
            Self::Call { site } => [Some(&site.continuation), None],
            Self::Jump { target } | Self::DirectJump { target, .. } => [Some(target), None],
            Self::Branch {
                taken, otherwise, ..
            } => match flag {
                Some(0) => [Some(otherwise), None],
                Some(_) => [Some(taken), None],
                None => [Some(taken), Some(otherwise)],
            },
            Self::Finding { .. } | Self::Return { .. } => [None, None],
        }
        .into_iter()
        .flatten()
        .chain(match self {
            Self::UnknownTarget { site } => site.dispatch.as_slice(),
            _ => &[],
        })
    }
}

impl Op {
    /// Visit operand IDs in expression order. A pass that changes IDs must
    /// preserve types and dominance and reverify the enclosing function.
    pub fn operands(&mut self, mut visit: impl FnMut(&mut Value)) {
        // Each row lists the local dependencies in visit order. Arrays and
        // optional operands expand in place. Load.forwarded_from is evidence
        // from another block, never an operand in the current block.
        macro_rules! operands {
            (@field $v:ident) => { visit($v) };
            (@field $vs:ident: iter) => { $vs.iter_mut().for_each(&mut visit) };
            ($($op:ident($($field:ident $(: $mode:ident)?),*)),* $(,)?) => {
                match self {
                    $(Self::$op { $($field,)* .. } => {
                        $(operands!(@field $field $(: $mode)?);)*
                    },)*
                }
            };
        }
        operands! {
            MaskedBytes(address: iter, data, fallback, mask),
            SimdLane(inputs: iter),
            FlagBundle(lhs, rhs, first, result),
            ScalarFloat(lhs, rhs),
            ScanString(dst, source, count, backwards),
            ScanLast(scan),
            RepeatString(dst, source, count, backwards),
            Prefetch(address),
            KnownPrefix(source),
            ByteSwap(source),
            FlagPreserve(input, prior: iter, saved, overflow),
            ProcessorQuery(leaf: iter, selector),
            ProcessorRead(selector: iter),
            WriteCr8(source),
            WriteMxcsr(source),
            ProcessorWrite(selector, low, high),
            PortIo(port, output: iter),
            SystemBarrier(),
            LFence(),
            Divide(high, low, divisor),
            Count(source),
            Load(address),
            Store(address, source),
            Constant(),
            Undefined(),
            Extract(source),
            Insert(base, part),
            Extend(source),
            Not(source),
            Parity(source),
            Binary(lhs, rhs),
            Select(condition, yes, no),
        }
    }
}
