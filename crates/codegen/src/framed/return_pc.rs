//! A diagnostic callee can move if one verified transfer stays in place.
//! This certificate applies only at that caller's original continuation.
use super::*;
pub(super) mod diagnostic;
pub(super) mod observers;

/// Additional, mandatory placement contract for a conditional fixed body.
/// The linker must check the complete caller with matches_caller before use.
/// The original callee stays mapped for all other potential transfers.
#[derive(Debug)]
pub struct PinnedReturn {
    reads: Vec<u32>,
    tail: bool,
    base: u64,
    owner: u32,
    call: u32,
    caller: Vec<u8>,
}

impl PinnedReturn {
    pub fn read_rva(&self) -> u32 {
        self.reads[0]
    }

    pub fn read_rvas(&self) -> &[u32] {
        &self.reads
    }

    pub fn is_tail(&self) -> bool {
        self.tail
    }

    pub fn call_rva(&self) -> u32 {
        self.call
    }

    pub fn caller_rva(&self) -> u32 {
        self.owner
    }

    /// Check the actual linked bytes, including the complete call and return.
    pub fn matches_caller(&self, base: u64, owner: u32, bytes: &[u8]) -> bool {
        self.base == base && self.owner == owner && self.caller == bytes
    }

    pub(super) fn accesses(&self) -> impl Iterator<Item = Access> + '_ {
        self.reads.iter().map(|&source_rva| Access {
            source_rva,
            entry_offset: 0,
            bytes: 8,
            read: true,
            write: false,
            preserves_bytes: false,
        })
    }

    pub(super) fn prove(
        index: &RangeCompiler<'_, '_>,
        graph: &cfg::Graph,
        ssa: &ir::Function,
        frame: &Frame,
        destination: u32,
    ) -> Option<Self> {
        if !graph.unvisited.is_empty()
            || graph.exception.is_some()
            || !frame.valid_call_frame()
            || !graph.blocks.iter().any(|b| {
                b.instructions
                    .last()
                    .is_some_and(|l| l.instruction.mnemonic == "int")
                    && fixed::verified_fault(ssa, b)
            })
        {
            return None;
        }
        let reads = if frame.frame_pointer.is_some() || frame.saved.as_slice() == [7] {
            diagnostic::reads(graph, ssa, frame)?
        } else {
            if !frame.saved.is_empty() {
                return None;
            }
            vec![Self::single_read(graph, ssa, frame)?]
        };
        let entry = graph.range.begin_rva;
        let image = index.image_analyzer();
        let contract = index.callers.contract_for_extent(entry, 0, 0);
        if contract.blocker == Some("public entry") {
            return None;
        }
        let address_taken = index.callers.address_taken(entry);
        if contract.callers.is_empty() {
            let (owner, jump) = index.callers.sole_transfer(entry)?;
            if image.cookie_failure_jump(owner)? != jump {
                return None;
            }
            // Only the checker's direct rel32 jump can use this private
            // copy. Guard CF and every indirect transfer still target the
            // original, which must remain mapped and unchanged.
            if address_taken
                && (!index.callers.guard_table_only(entry)
                    || destination < image.map().headers.image_size
                    || image.is_indirect_entry(destination))
            {
                return None;
            }
            return Self::witness(index, entry, destination, reads, owner, jump, true);
        }
        if address_taken {
            return None;
        }
        // Choose one independently proved edge. All other calls keep
        // targeting the original callee and cannot use this certificate.
        for site in &contract.callers {
            if site.blocker.is_some()
                || site.target_definition.is_some()
                || site.via_stub.is_some()
                || site.caller_rva == entry
            {
                continue;
            }
            if let Some(pin) = Self::witness(
                index,
                entry,
                destination,
                reads.clone(),
                site.caller_rva,
                site.site_rva,
                false,
            ) {
                return Some(pin);
            }
        }
        None
    }

    pub(in crate::framed) fn single_read(
        graph: &cfg::Graph,
        ssa: &ir::Function,
        frame: &Frame,
    ) -> Option<u32> {
        let mut found = None;
        for block in &graph.blocks {
            // Do not let LEA create an unchecked alias of the return slot.
            // A frame-address calculation is allowed only when the next
            // instruction advances it to the first incoming home byte.
            for (n, loc) in block.instructions.iter().enumerate() {
                let i = &loc.instruction;
                if i.mnemonic == "lea"
                    && i.operands.iter().any(|op| {
                        matches!(
                            op,
                            Operand::Memory {
                                base: Some("rsp" | "esp"),
                                ..
                            }
                        )
                    })
                {
                    let next = &block.instructions.get(n + 1)?.instruction;
                    if i.modifier.is_some()
                        || !matches!(i.operands.as_slice(), [
                            Operand::Register { name: "rax", bits: 64 },
                            base_mem!("rsp", displacement, 0)
                        ] if *displacement == frame.size())
                        || next.mnemonic != "add"
                        || next.modifier.is_some()
                        || !matches!(
                            next.operands.as_slice(),
                            [
                                Operand::Register {
                                    name: "rax",
                                    bits: 64
                                },
                                Operand::Immediate { raw: 8, .. }
                            ]
                        )
                    {
                        return None;
                    }
                }
            }
            for pair in block.instructions.windows(2) {
                let i = &pair[0].instruction;
                let store = &pair[1].instruction;
                if i.mnemonic == "mov"
                    && i.modifier.is_none()
                    && matches!(i.operands.as_slice(),
                        [Operand::Register { name: "rax", bits: 64 }, base_mem!("rsp", d, 64)]
                        if *d == frame.size())
                    && store.mnemonic == "mov"
                    && store.modifier.is_none()
                    && matches!(
                        store.operands.as_slice(),
                        [
                            base_mem!("rip", _, 64),
                            Operand::Register {
                                name: "rax",
                                bits: 64
                            }
                        ]
                    )
                {
                    let pc = pair[0].rva;
                    let mut loads = ssa
                        .blocks
                        .get(&block.begin_rva)?
                        .definitions
                        .iter()
                        .filter(|d| d.rva == pc && matches!(d.op, ir::Op::Load { .. }));
                    let load = loads.next()?;
                    if load.ty != ir::Type::I64
                        || !matches!(
                            load.op,
                            ir::Op::Load {
                                forwarded_from: None,
                                ..
                            }
                        )
                        || loads.next().is_some()
                        || found.replace(pc).is_some()
                    {
                        return None;
                    }
                }
            }
        }
        found
    }

    fn witness(
        index: &RangeCompiler<'_, '_>,
        entry: u32,
        destination: u32,
        reads: Vec<u32>,
        owner: u32,
        call: u32,
        tail: bool,
    ) -> Option<Self> {
        let image = index.image_analyzer();
        let row = image.map().lookup(owner)?;
        let u = row.unwind.as_ref()?;
        let next = call.checked_add(5)?;
        let transfer = if tail { Flow::Jump } else { Flow::Call };
        if row.range.begin_rva != owner || u.chain.is_some() || u.handler_rva.is_some() {
            return None;
        }
        if tail
            && (next != row.range.end_rva
                || u.stack_bytes != 0
                || !u.codes.is_empty()
                || u.frame_register.is_some()
                || u.prologue_size != 0)
        {
            return None;
        }
        if tail && owner.checked_add(33) == Some(next) {
            // cookie_failure_jump checks all instructions and both internal
            // targets in the prefixed form, including the two-byte return.
            // Check the external edge against this exact callee as well.
            if image.cookie_failure_jump(owner) != Some(call) {
                return None;
            }
            let original =
                volcanica_x64::decode_typed(image.code_bytes(call, next).ok()?, call).ok()?;
            if original.flow != transfer
                || original.len != 5
                || original.direct_target() != Some(i64::from(entry))
            {
                return None;
            }
        } else {
            let g = image.at(owner).ok()?;
            let before = g.blocks.iter().find(|b| b.end_rva == next)?;
            let last = before.instructions.last()?;

            if g.origin != cfg::Origin::Runtime
                || !g.unvisited.is_empty()
                || !g.issues.is_empty()
                || last.rva != call
                || last.instruction.flow != transfer
                || last.instruction.direct_target() != Some(i64::from(entry))
            {
                return None;
            }
            if !tail {
                if !before.edges.iter().any(|e| {
                    e.from_rva == call
                        && e.kind == cfg::EdgeKind::Continuation
                        && e.resolution == cfg::Resolution::Block
                        && e.target_rva == Some(i64::from(next))
                }) {
                    return None;
                }
                // Use the same physical frame proof as the caller index for
                // double snapshots, including saves before the allocation.
                let (caller_frame, ready) = if reads.len() == 2 {
                    homes::call_frame(&g, u, None, false).ok()?
                } else {
                    let first = g.blocks.first()?;
                    (
                        Frame::checked_prefix(first.instructions.iter(), u, None).ok()?,
                        owner,
                    )
                };
                if call < ready || !caller_frame.valid_call_frame() {
                    return None;
                }
                let after = g.blocks.iter().find(|b| b.begin_rva == next)?;
                let exit: Vec<_> = after.instructions.iter().map(|l| &l.instruction).collect();
                if g.blocks.len() == 2
                    && before.begin_rva == owner
                    && after.end_rva == row.range.end_rva
                {
                    if caller_frame.epilogue(&exit).ok()? != 0 {
                        return None;
                    }
                } else if reads.len() == 2
                    && let [i] = exit.as_slice()
                    && i.flow == Flow::Call
                    && i.len == 5
                    && i.modifier.is_none()
                {
                    // The continuation can itself be a direct call. Both
                    // edges and its following continuation must exist. The
                    // entire owner stays pinned, including the second call.
                    let target = u32::try_from(i.direct_target()?).ok()?;
                    let callee = image.map().lookup(target)?;
                    if target == entry
                        || target == owner
                        || callee.range.begin_rva != target
                        || callee.unwind.is_none()
                        || !after.edges.iter().any(|e| {
                            e.from_rva == next
                                && e.kind == cfg::EdgeKind::Call
                                && e.target_rva == Some(i64::from(target))
                        })
                        || !after.edges.iter().any(|e| {
                            e.from_rva == next
                                && e.kind == cfg::EdgeKind::Continuation
                                && e.resolution == cfg::Resolution::Block
                                && e.target_rva == Some(i64::from(after.end_rva))
                        })
                        || !g.blocks.iter().any(|b| b.begin_rva == after.end_rva)
                    {
                        return None;
                    }
                } else if !matches!(exit.as_slice(),[i] if i.mnemonic=="int3" && i.flow==Flow::Trap && i.len==1)
                    || !after.edges.is_empty()
                    || after.end_rva != row.range.end_rva
                {
                    return None;
                }
            }
        }
        // Construct a private witness. Only rel32 changes, so CALL pushes the
        // same return PC and a frame-neutral JMP inherits it unchanged.
        let mut caller = image.code_bytes(owner, row.range.end_rva).ok()?.to_vec();
        let pos = call.checked_sub(owner)? as usize;
        let bytes = caller.get_mut(pos..pos + 5)?;
        if bytes[0] != (if tail { 0xe9 } else { 0xe8 }) {
            return None;
        }
        let disp = i32::try_from(i64::from(destination) - i64::from(next)).ok()?;
        bytes[1..].copy_from_slice(&disp.to_le_bytes());
        let relocated = volcanica_x64::decode_typed(bytes, call).ok()?;
        let base = image.map().headers.preferred_base;
        base.checked_add(u64::from(next))?;
        if relocated.flow != transfer
            || relocated.len != 5
            || relocated.direct_target() != Some(i64::from(destination))
        {
            return None;
        }
        Some(Self {
            reads,
            tail,
            base,
            owner,
            call,
            caller,
        })
    }
}
