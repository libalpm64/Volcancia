//! Certify a one-byte return PC at the end of an exact-layout range.
//! Only normal control flow is considered. Calls may always return unless
//! their continuation would leave the range, in which case the callee must
//! itself pass this check. Never turn an import address into a runtime target.
use super::*;

#[derive(Debug, Serialize)]
pub(super) struct TerminalPadding {
    pub site_rva: u32,
    callees: BTreeSet<u32>,
    imports: BTreeMap<u32, String>,
}

fn crt_exit(name: &str) -> bool {
    name.split_once('!').is_some_and(|(dll, symbol)| {
        matches!(
            dll.to_ascii_lowercase().as_str(),
            "msvcrt.dll" | "ucrtbase.dll" | "api-ms-win-crt-runtime-l1-1-0.dll"
        ) && matches!(symbol, "exit" | "_exit" | "_Exit" | "quick_exit")
    })
}

fn terminal_import(name: &str) -> bool {
    let Some((dll, symbol)) = name.split_once('!') else {
        return false;
    };
    match dll.to_ascii_lowercase().as_str() {
        "msvcrt.dll" | "ucrtbase.dll" | "api-ms-win-crt-runtime-l1-1-0.dll" => symbol == "abort",
        "msvcp140.dll" => matches!(
            symbol,
            "?_Xbad_alloc@std@@YAXXZ"
                | "?_Xlength_error@std@@YAXPEBD@Z"
                | "?_Xout_of_range@std@@YAXPEBD@Z"
        ),
        "libgcc_s_seh-1.dll" => symbol == "_Unwind_Resume",
        "libstdc++-6.dll" => matches!(
            symbol,
            "_ZSt9terminatev"
                | "__cxa_rethrow"
                | "__cxa_call_terminate"
                | "_ZSt20__throw_length_errorPKc"
                | "_ZSt19__throw_logic_errorPKc"
                | "_ZSt24__throw_out_of_range_fmtPKcz"
                | "_ZSt24__throw_invalid_argumentPKc"
                | "_ZSt20__throw_out_of_rangePKc"
                | "_ZSt20__throw_system_errori"
                | "_ZSt25__throw_bad_function_callv"
        ),
        _ => false,
    }
}

// RaiseException can resume unless its second argument contains
// EXCEPTION_NONCONTINUABLE. Require an exact assignment in this block
// and reject partial writes, implicit operands and intervening calls.
fn noncontinuable(prior: &[volcanica_core::cfg::Located]) -> bool {
    for loc in prior.iter().rev().take(16) {
        let i = &loc.instruction;
        if i.modifier.is_some() || i.flow != Flow::Next || !matches!(i.mnemonic, "mov" | "lea") {
            return false;
        }
        match i.operands.as_slice() {
            [
                Operand::Register {
                    name: "edx" | "rdx",
                    ..
                },
                Operand::Immediate { raw: 1, .. },
            ] if i.mnemonic == "mov" => return true,
            [Operand::Register { name, bits }, _]
                if integer_view(name, *bits).is_some_and(|(r, _)| r != 2) => {}
            [Operand::Memory { .. }, _] if i.mnemonic == "mov" => {}
            _ => return false,
        }
    }
    false
}

impl TerminalPadding {
    fn stops_at_import(&mut self, a: &Analyzer<'_>, b: &volcanica_core::cfg::Block) -> bool {
        let Some((last, prior)) = b.instructions.split_last() else {
            return false;
        };
        if last.instruction.flow != Flow::Call
            || last.instruction.modifier.is_some()
            || !matches!(
                last.instruction.operands.as_slice(),
                [Operand::Memory {
                    base: Some("rip"),
                    address_bits: 64,
                    index: None,
                    segment: None,
                    bits: 64,
                    ..
                }]
            )
        {
            return false;
        }
        let Some(slot) = b
            .edges
            .iter()
            .find(|e| e.kind == EdgeKind::Call && e.from_rva == last.rva)
            .and_then(|e| e.slot_rva)
        else {
            return false;
        };
        let Some(name) = a.imports().get(&slot) else {
            return false;
        };
        if terminal_import(name)
            || (name.eq_ignore_ascii_case("kernel32.dll!RaiseException")
                && name.ends_with("!RaiseException")
                && noncontinuable(prior))
        {
            self.imports.insert(slot, name.clone());
            return true;
        }
        false
    }

    fn prove(&mut self, a: &Analyzer<'_>, entry: u32, depth: u8, budget: &mut usize) -> Option<()> {
        if depth == 0 || self.callees.len() >= 32 {
            return None;
        }
        if let Some(slot) = thunk(a, entry) {
            let name = a.imports().get(&slot)?;
            if !terminal_import(name) {
                return None;
            }
            self.imports.insert(slot, name.clone());
            return Some(());
        }
        if self.callees.contains(&entry) {
            return Some(());
        }
        let owner = a.map().lookup(entry)?;
        let u = owner.unwind.as_ref()?;
        if owner.range.begin_rva != entry
            || u.handler_rva.is_some()
            || u.chain.is_some()
            || u.version != 1
        {
            return None;
        }
        let g = a.at(entry).ok()?;
        if g.origin != Origin::Runtime || !g.issues.is_empty() || g.blocks.is_empty() {
            return None;
        }
        *budget = budget.checked_sub(g.instructions().count())?;
        // No optimistic recursion. A cycle of external edges consumes the
        // depth budget. Intra-range loops are checked as a closed graph.
        let mut pending = vec![entry];
        let mut seen = BTreeSet::new();
        while let Some(pc) = pending.pop() {
            if !seen.insert(pc) {
                continue;
            }
            let b = &g.blocks[g.blocks.binary_search_by_key(&pc, |b| b.begin_rva).ok()?];
            let last = b.instructions.last()?;
            if b.edges.is_empty() {
                return None;
            }
            if self.stops_at_import(a, b) {
                continue;
            }
            // A breakpoint is not proof of termination. Only prune the
            // continuation if the preceding call independently cannot
            // return. Another edge into that breakpoint still fails.
            if last.instruction.flow == Flow::Call
                && let Ok(next) = g.blocks.binary_search_by_key(&b.end_rva, |b| b.begin_rva)
                && g.blocks[next]
                    .instructions
                    .first()
                    .is_some_and(|l| l.instruction.mnemonic == "int3")
            {
                self.prove(
                    a,
                    u32::try_from(last.instruction.direct_target()?).ok()?,
                    depth - 1,
                    budget,
                )?;
                continue;
            }
            for edge in &b.edges {
                if edge.kind == EdgeKind::Call {
                    continue;
                }
                if edge.resolution == Resolution::Block {
                    pending.push(u32::try_from(edge.target_rva?).ok()?);
                    continue;
                }
                let target = match (edge.kind, edge.resolution) {
                    (
                        EdgeKind::Jump | EdgeKind::Taken,
                        Resolution::OtherRange
                        | Resolution::InferredEntry
                        | Resolution::ExecutableGap,
                    ) => u32::try_from(edge.target_rva?).ok()?,
                    (EdgeKind::Continuation, Resolution::RangeEnd)
                        if last.instruction.flow == Flow::Call =>
                    {
                        u32::try_from(last.instruction.direct_target()?).ok()?
                    }
                    (EdgeKind::Fallthrough, Resolution::RangeEnd) => {
                        padding_call(a, &g, &BTreeSet::new()).ok()??.1
                    }
                    _ => return None,
                };
                self.prove(a, target, depth - 1, budget)?;
            }
        }
        self.callees.insert(entry);
        Some(())
    }
}

pub(crate) fn no_normal_return(a: &Analyzer<'_>, entry: u32, budget: &mut usize) -> bool {
    let mut remaining = (*budget).min(8192);
    let before = remaining;
    let mut proof = TerminalPadding {
        site_rva: entry,
        callees: BTreeSet::new(),
        imports: BTreeMap::new(),
    };
    let proven = proof.prove(a, entry, 8, &mut remaining).is_some();
    *budget -= before - remaining;
    proven
}

pub(super) fn check(
    a: &Analyzer<'_>,
    g: &Graph,
    roots: &BTreeSet<u32>,
) -> Result<Option<TerminalPadding>> {
    if g.origin != Origin::Runtime || !g.edges().any(|e| e.resolution == Resolution::RangeEnd) {
        return Ok(None);
    }
    let Some((site_rva, entry)) = padding_call(a, g, roots)? else {
        return Ok(None);
    };
    let mut proof = TerminalPadding {
        site_rva,
        callees: BTreeSet::new(),
        imports: BTreeMap::new(),
    };
    if let Some(slot) = thunk(a, entry)
        && let Some(name) = a.imports().get(&slot)
        && crt_exit(name)
    {
        proof.imports.insert(slot, name.clone());
        return Ok(Some(proof));
    }
    Ok(proof.prove(a, entry, 8, &mut 8192).map(|_| proof))
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/structural_terminal.rs"]
mod tests;
