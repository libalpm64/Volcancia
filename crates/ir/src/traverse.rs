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
        match self {
            Self::Divide {
                high, low, divisor, ..
            } => {
                visit(high);
                visit(low);
                visit(divisor);
            }
            Self::FlagBundle {
                lhs,
                rhs,
                first,
                result,
                ..
            } => {
                visit(lhs);
                visit(rhs);
                visit(first);
                visit(result);
            }
            Self::MaskedBytes {
                address,
                data,
                fallback,
                mask,
                ..
            } => {
                if let Some(v) = address {
                    visit(v)
                }
                visit(data);
                visit(fallback);
                visit(mask);
            }
            Self::SimdLane { inputs, .. } => {
                for v in inputs {
                    visit(v);
                }
            }
            Self::ScalarFloat { lhs, rhs, .. } => {
                visit(lhs);
                visit(rhs);
            }
            Self::ScanLast { scan } => visit(scan),
            Self::ScanString {
                dst,
                source,
                count,
                backwards,
                ..
            }
            | Self::RepeatString {
                dst,
                source,
                count,
                backwards,
                ..
            } => {
                visit(dst);
                visit(source);
                visit(count);
                visit(backwards);
            }
            Self::Load { address, .. } | Self::Prefetch { address, .. } => visit(address),
            Self::Store {
                address, source, ..
            } => {
                visit(address);
                visit(source);
            }
            Self::ProcessorRead { selector, .. } => {
                if let Some(value) = selector {
                    visit(value);
                }
            }
            Self::WriteCr8 { source } | Self::WriteMxcsr { source } => visit(source),
            Self::ProcessorWrite {
                selector,
                low,
                high,
            } => {
                visit(selector);
                visit(low);
                visit(high);
            }
            Self::PortIo { port, output } => {
                visit(port);
                if let Some(value) = output {
                    visit(value);
                }
            }
            Self::ProcessorQuery { leaf, selector, .. } => {
                if let Some(value) = leaf {
                    visit(value);
                }
                visit(selector);
            }
            Self::Constant { .. } | Self::Undefined | Self::LFence | Self::SystemBarrier { .. } => {
            }
            Self::FlagPreserve {
                input,
                prior,
                saved,
                overflow,
                ..
            } => {
                visit(input);
                if let Some(v) = prior {
                    visit(v);
                }
                visit(saved);
                visit(overflow);
            }
            Self::KnownPrefix { source }
            | Self::ByteSwap { source }
            | Self::Count { source, .. }
            | Self::Extract { source, .. }
            | Self::Extend { source, .. }
            | Self::Not { source }
            | Self::Parity { source } => visit(source),
            Self::Binary { lhs, rhs, .. }
            | Self::Insert {
                base: lhs,
                part: rhs,
                ..
            } => {
                visit(lhs);
                visit(rhs);
            }
            Self::Select { condition, yes, no } => {
                visit(condition);
                visit(yes);
                visit(no);
            }
        }
    }
}
