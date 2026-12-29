//! Certify a one-byte return PC at the end of an exact-layout range.
//! Only normal control flow is considered. Calls may always return unless
//! their continuation would leave the range, in which case the callee must
//! itself pass this check. Never turn an import address into a runtime target.
use super::*;
use volcanica_core::cfg::{Block, Located};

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
fn noncontinuable(prior: &[Located]) -> bool {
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

// Extra exit contracts apply only to a protected return PC. A caller's
// pointer-effect proof must still account for its original continuations.
fn eh_import(name: &str) -> bool {
    let Some((dll, symbol)) = name.split_once('!') else {
        return false;
    };
    match dll.to_ascii_lowercase().as_str() {
        "ucrtbase.dll" | "api-ms-win-crt-runtime-l1-1-0.dll" => {
            symbol == "_invalid_parameter_noinfo_noreturn"
        }
        "vcruntime140.dll" | "api-ms-win-crt-private-l1-1-0.dll" => symbol == "_CxxThrowException",
        _ => false,
    }
}

pub(super) fn fast_fail(i: &Decoded) -> bool {
    i.flow == Flow::Trap
        && i.modifier.is_none()
        && i.mnemonic == "int"
        && i.len == 2
        && matches!(
            i.operands.as_slice(),
            [Operand::Immediate {
                raw: 0x29,
                encoded_bits: 8,
                sign_extended: false
            }]
        )
}

pub(super) fn indirect_slot(b: &Block, kind: EdgeKind) -> Option<u32> {
    let last = b.instructions.last()?;
    let i = &last.instruction;
    if i.modifier.is_some()
        || !matches!(
            (kind, i.flow),
            (EdgeKind::Call, Flow::Call) | (EdgeKind::Jump, Flow::Jump)
        )
        || !matches!(
            i.operands.as_slice(),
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
        return None;
    }
    b.edges
        .iter()
        .find(|e| e.kind == kind && e.from_rva == last.rva && e.resolution == Resolution::Indirect)?
        .slot_rva
}

// TerminateProcess only guarantees a nonreturning transfer for the
// calling process. Track the full pseudo-handle through the epilogue.
fn forwards_handle(body: &[Located]) -> bool {
    let [arg, status, restore] = body else {
        return false;
    };
    body.iter()
        .all(|l| l.instruction.flow == Flow::Next && l.instruction.modifier.is_none())
        && arg.instruction.mnemonic == "mov"
        && matches!(
            arg.instruction.operands.as_slice(),
            [
                Operand::Register {
                    name: "rcx",
                    bits: 64
                },
                Operand::Register {
                    name: "rax",
                    bits: 64
                }
            ]
        )
        && status.instruction.mnemonic == "mov"
        && matches!(
            status.instruction.operands.as_slice(),
            [
                Operand::Register {
                    name: "edx",
                    bits: 32
                },
                Operand::Immediate { .. }
            ]
        )
        && restore.instruction.mnemonic == "add"
        && matches!(
            restore.instruction.operands.as_slice(),
            [
                Operand::Register {
                    name: "rsp",
                    bits: 64
                },
                Operand::Immediate { .. }
            ]
        )
}

// Padding has a checked final call and no continuation. Pointer analysis
// has a separate obligation to follow every observable use of the argument,
// so it retains its original set of terminal imports.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ProofUse {
    Pointer,
    Padding,
    ExceptionPadding,
    CDispatchPadding,
}

fn raise_exception(name: &str, purpose: ProofUse) -> bool {
    name.split_once('!').is_some_and(|(dll, symbol)| {
        symbol == "RaiseException"
            && (dll.eq_ignore_ascii_case("kernel32.dll")
                || (purpose != ProofUse::Pointer
                    && dll.eq_ignore_ascii_case("api-ms-win-core-errorhandling-l1-1-0.dll")))
    })
}

fn kernel_import(name: &str, symbol: &str) -> bool {
    name.split_once('!').is_some_and(|(dll, api)| {
        (dll.eq_ignore_ascii_case("kernel32.dll")
            || dll.eq_ignore_ascii_case("api-ms-win-core-processthreads-l1-1-0.dll"))
            && api == symbol
    })
}

impl TerminalPadding {
    fn process_exit(
        &mut self,
        imports: &BTreeMap<u32, String>,
        g: &Graph,
        b: &Block,
    ) -> Option<()> {
        let exit = indirect_slot(b, EdgeKind::Jump)?;
        let end = imports.get(&exit)?;
        let (_, body) = b.instructions.split_last()?;
        if !kernel_import(end, "TerminateProcess")
            || !forwards_handle(body)
            || b.begin_rva == g.range.begin_rva
        {
            return None;
        }
        // A branch into the argument setup could supply an arbitrary RAX.
        let mut incoming = g
            .edges()
            .filter(|e| e.target_rva == Some(i64::from(b.begin_rva)));
        let edge = incoming.next()?;
        if edge.kind != EdgeKind::Continuation
            || edge.resolution != Resolution::Block
            || incoming.next().is_some()
        {
            return None;
        }
        let caller = g.blocks.iter().find(|p| {
            p.end_rva == b.begin_rva
                && p.instructions
                    .last()
                    .is_some_and(|l| l.rva == edge.from_rva)
        })?;
        let get = indirect_slot(caller, EdgeKind::Call)?;
        let start = imports.get(&get)?;
        if !kernel_import(start, "GetCurrentProcess") {
            return None;
        }
        self.imports.insert(get, start.clone());
        self.imports.insert(exit, end.clone());
        Some(())
    }

    fn stops_at_import(&mut self, a: &Analyzer<'_>, b: &Block, purpose: ProofUse) -> bool {
        let Some((_, prior)) = b.instructions.split_last() else {
            return false;
        };
        let Some(slot) = indirect_slot(b, EdgeKind::Call) else {
            return false;
        };
        let Some(name) = a.imports().get(&slot) else {
            return false;
        };
        if terminal_import(name)
            || (purpose == ProofUse::ExceptionPadding && eh_import(name))
            || (raise_exception(name, purpose) && noncontinuable(prior))
        {
            self.imports.insert(slot, name.clone());
            return true;
        }
        false
    }

    fn prove(
        &mut self,
        a: &Analyzer<'_>,
        entry: u32,
        depth: u8,
        budget: &mut usize,
        purpose: ProofUse,
    ) -> Option<()> {
        let eh = purpose == ProofUse::ExceptionPadding;
        if depth == 0 || self.callees.len() >= 32 {
            return None;
        }
        if let Some(slot) = thunk(a, entry) {
            let name = a.imports().get(&slot)?;
            if !(terminal_import(name) || (eh && eh_import(name))) {
                return None;
            }
            self.imports.insert(slot, name.clone());
            return Some(());
        }
        if self.callees.contains(&entry) {
            return Some(());
        }
        if purpose == ProofUse::CDispatchPadding
            && let Some(slot) = a.static_exit_slot(entry)
        {
            let name = a.imports().get(&slot)?;
            if !kernel_import(name, "ExitProcess") {
                return None;
            }
            // Charge one instruction per verified code byte, an upper
            // bound for the thunk, shared code, actions and exit helper.
            *budget = budget.checked_sub(12 + 364 + 27 + 25 + 12 + 73)?;
            // Never cache the conditional-return shared routine as a
            // no-return target. Only this argument-setting stub qualifies.
            self.callees.insert(entry);
            self.imports.insert(slot, name.clone());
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
                if matches!(
                    purpose,
                    ProofUse::CDispatchPadding | ProofUse::ExceptionPadding
                ) && fast_fail(&last.instruction)
                {
                    continue;
                }
                return None;
            }
            if eh
                && last.instruction.flow == Flow::Jump
                && self.process_exit(a.imports(), &g, b).is_some()
            {
                continue;
            }
            if self.stops_at_import(a, b, purpose) {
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
                    purpose,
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
                self.prove(a, target, depth - 1, budget, purpose)?;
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
    let proven = proof
        .prove(a, entry, 8, &mut remaining, ProofUse::Pointer)
        .is_some();
    *budget -= before - remaining;
    proven
}

pub(super) fn check(
    a: &Analyzer<'_>,
    g: &Graph,
    roots: &BTreeSet<u32>,
    eh: bool,
    table: Option<&ExceptionTable>,
) -> Result<Option<TerminalPadding>> {
    if g.origin != Origin::Runtime || !g.edges().any(|e| e.resolution == Resolution::RangeEnd) {
        return Ok(None);
    }
    let Some((site_rva, call)) = padding_site(a, g, roots)? else {
        return Ok(None);
    };
    let mut proof = TerminalPadding {
        site_rva,
        callees: BTreeSet::new(),
        imports: BTreeMap::new(),
    };
    let dispatch = table.is_some_and(|table| {
        g.exception
            .as_ref()
            .and_then(|e| e.handler.as_ref())
            .is_some_and(|h| {
                h.dispatch && !h.unwind && h.import_slot.is_none() && table.matches_c_handler(h)
            })
    });
    let purpose = if dispatch {
        ProofUse::CDispatchPadding
    } else if eh {
        ProofUse::ExceptionPadding
    } else {
        ProofUse::Padding
    };
    let Some(entry) = call.target_rva.and_then(|v| u32::try_from(v).ok()) else {
        let [.., caller, _] = g.blocks.as_slice() else {
            return Ok(None);
        };
        return Ok((eh && proof.stops_at_import(a, caller, purpose)).then_some(proof));
    };
    if let Some(slot) = thunk(a, entry)
        && let Some(name) = a.imports().get(&slot)
        && crt_exit(name)
    {
        proof.imports.insert(slot, name.clone());
        return Ok(Some(proof));
    }
    Ok(proof.prove(a, entry, 8, &mut 8192, purpose).map(|_| proof))
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/structural_terminal.rs"]
mod tests;
