//! Conditional effects for a recorded direct wrapper. Replay every acyclic
//! return route. A nested call starts a new register file and memory version.
//! Only an explicit, checked child input identity can bridge a register.
use super::*;

type Check<T> = Result<T, &'static str>;

pub(super) fn continuation(b: &Block) -> Option<&Target> {
    let (len, edge) = match &b.exit {
        Exit::Call { site }
            if site.preferred_base.is_none() && site.target_rva == site.callee.range.begin_rva =>
        {
            (site.instruction_len, &site.continuation)
        }
        Exit::UnknownTarget { site }
            if site.frontier.site_rva == b.exit_rva && site.instruction_len != 0 =>
        {
            let next = site.call_continuation(b.exit_rva)?;
            return (site.frontier.continuation_rva == Some(next.rva)).then_some(next);
        }
        _ => return None,
    };
    (len != 0 && b.exit_rva.checked_add(len.into())? == edge.rva).then_some(edge)
}

// Path indices are unique on a simple route. Keep these outside all
// ordinary frame keys and the reserved scan, push and memory identifiers.
pub(super) fn post_memory(step: usize) -> Value {
    Value(u32::MAX - 32 - step as u32)
}

pub(super) fn identity(root: &Root, at: u32, loc: Location) -> Option<(u32, Value)> {
    let b = root.blocks.get(&at)?;
    let Exit::Call { site } = &b.exit else {
        return None;
    };
    let summary = root.calls.get(&at)?;
    let output = summary.results.get(&loc)?;
    let source = output.from_input?;
    (summary.summarized()
        && summary.site == b.exit_rva
        && summary.target == site.target_rva
        && site.outputs.get(&loc) == Some(&output.value)
        && site.continuation.arguments.get(&loc) == Some(&output.value)
        && site
            .inputs
            .iter()
            .any(|(l, &v)| v == source && l.ty() == loc.ty()))
    .then_some((site.target_rva, source))
}

// A clear of a GPR is independent of the post-call contents, including
// two distinct SSA extracts of precisely the same register view.
pub(super) fn zero_idiom(b: &Block, d: &Definition) -> bool {
    let binary_op!(Binary::Xor | Binary::Sub, lhs, rhs) = d.op else {
        return false;
    };
    let view = |v| {
        let (base, offset) = if d.ty == Type::I64 {
            (v, 0)
        } else {
            let def = b
                .definitions
                .iter()
                .find(|p| p.value == v && p.ty == d.ty)?;
            let Op::Extract { source, offset } = def.op else {
                return None;
            };
            (source, offset)
        };
        Location::GPRS
            .into_iter()
            .find(|loc| b.params.get(loc) == Some(&base))
            .map(|loc| (loc, offset))
    };
    view(lhs).is_some_and(|l| Some(l) == view(rhs))
}

impl Cache {
    pub(super) fn compose(
        &mut self,
        a: &Analyzer<'_>,
        row: &Row,
        call: &uses::Call,
        read: &uses::Read,
    ) -> Check<Json> {
        if call.resolution != cfg::Resolution::OtherRange || read.mask == 0 {
            return Err("unverified_target");
        }
        let target = call.entry.ok_or("missing_target")?;
        let caller = self.get(a, row.entry).ok_or("caller_unavailable")?;
        let (at, b) = caller.site(call.site).ok_or("missing_site")?;
        let Exit::UnknownTarget { site } = &b.exit else {
            return Err("call_kind");
        };
        if site.frontier.kind != FrontierKind::DepthLimit
            || site.frontier.transfer != Transfer::DirectCall
            || !matches!(site.frontier.target,TargetExpr::Rva{rva} if rva==target)
            || continuation(b).map(|t| t.rva) != Some(call.continuation)
        {
            return Err("unverified_target");
        }
        let callee = self.get(a, target).ok_or("callee_unavailable")?;
        if callee.origin != cfg::Origin::Runtime {
            return Err("unverified_callee");
        }
        for b in callee.blocks.values() {
            match b.exit {
                Exit::Jump { .. } | Exit::Branch { .. } | Exit::Return { .. } => {}
                Exit::Finding { .. } => return Err("terminal_finding"),
                _ if continuation(b).is_some() => {}
                _ => return Err("unmodeled_escape"),
            }
        }
        let exits = routes(&callee, None);
        if exits.paths.is_empty() {
            return Err("no_return");
        }
        if exits.cut || !replay::covers(&callee, None, &exits.paths) {
            return Err("wrapper_return_coverage");
        }
        let q = query(&caller, &callee, call.site, read);
        let before = Route::start(at);
        dependency::prove(
            q,
            &[before],
            &exits.paths,
            dependency::Scope::Effects,
            &mut self.effect_work,
        )
    }
}
