//! Source-only compilation for explicit Win64 return-PC observations.
//! No entry here is eligible for append-only relocation.
use super::*;
use Operand::Register;

/// Borrows both the compiler and the complete validated placement. All
/// callers (including unknown indirect and tail paths) remain in situ.
pub struct StablePlacement<'p, 'a, 'data> {
    pub(super) index: &'p RangeCompiler<'a, 'data>,
    _file: &'p [u8],
}

pub struct StableBody {
    body: FixedBody<ir::Function>,
    input: ReturnInput,
}
impl StableBody {
    pub fn entry(&self) -> u32 {
        self.body.fragment.begin_rva
    }
    pub fn return_read(&self) -> u32 {
        self.input.site()
    }
    pub fn ssa(&self) -> &ir::Function {
        &self.body.ssa
    }
    /// Inspect the exact selected bytes. No relocatable fragment is exported.
    pub fn bytes(&self) -> &[u8] {
        &self.body.fragment.bytes
    }
    pub fn instruction_count(&self) -> usize {
        self.body.fragment.encoded
    }
}

/// Constructed only after checking a complete, unmodified eight-byte load
/// from entry RSP. Never classify that interval as writable or private.
pub(super) struct ReturnInput(u32);
impl ReturnInput {
    pub(super) fn site(&self) -> u32 {
        self.0
    }
}

impl<'a, 'data> RangeCompiler<'a, 'data> {
    /// Compare the complete PE once per batch. Comparing only known
    /// direct callers would miss alternate entries and tail transfers.
    pub fn stable_placement<'p>(
        &'p self,
        file: &'p [u8],
        base: u64,
    ) -> Result<StablePlacement<'p, 'a, 'data>> {
        let a = self.image_analyzer();
        ensure!(
            base == a.map().headers.preferred_base && a.matches_source_file(file),
            "changed image or base for observable return PC"
        );
        Ok(StablePlacement {
            index: self,
            _file: file,
        })
    }
}

impl StablePlacement<'_, '_, '_> {
    /// Identity-only FH3/FH4 emission. No relocatable fragment escapes.
    pub fn compile_handler(&self, entry: u32) -> Result<(Vec<u8>, usize)> {
        let body = self
            .index
            .compile_eh_regions(entry, super::fixed::ReadCheck::Normal)?;
        Ok((body.fragment.bytes, body.fragment.encoded))
    }
    pub fn compile(&self, entry: u32) -> Result<StableBody> {
        let index = self.index;
        let a = index.image_analyzer();
        let owner = a
            .map()
            .lookup(entry)
            .filter(|r| r.range.begin_rva == entry)
            .context("missing source owner")?;
        let u = owner.unwind.as_ref().context("missing unwind")?;
        ensure!(
            u.chain.is_none()
                && u.handler_rva.is_none()
                && u.frame_register.is_none()
                && !a
                    .map()
                    .lookup(owner.range.end_rva)
                    .and_then(|n| n.unwind.as_ref())
                    .is_some_and(|n| n.chain == Some(owner.range)),
            "requires grouped or handler placement"
        );
        // Respect the ordinary caller and initialization failure gates.
        match index.callers.compile_indexed(entry, Some(index)) {
            Err(e) if !e.is::<Unproved>() => {}
            Err(e) => return Err(e),
            Ok(_) => bail!("requires ordinary compilation"),
        }
        let layout = index.structural_image().fixed_layout(entry)?;
        let g = layout.graph();
        ensure!(
            !layout.has_region_roots()
                && g.unvisited.is_empty()
                && g.blocks.len() == 2
                && g.range.end_rva == owner.range.end_rva,
            "not a single-call source frame"
        );
        let first = &g.blocks[0];
        let exit = &g.blocks[1];
        ensure!(
            first.begin_rva == entry
                && first.end_rva == exit.begin_rva
                && first
                    .instructions
                    .last()
                    .is_some_and(|l| l.instruction.flow == Flow::Call
                        && l.instruction.direct_target().is_some())
                && exit
                    .instructions
                    .last()
                    .is_some_and(|l| l.instruction.flow == Flow::Return)
                && exit.end_rva == owner.range.end_rva,
            "ambiguous source boundary"
        );
        let read = entry_read(first, u)?;
        let body = index.single_layout(layout, u, entry, Some(ReturnInput(read)))?;
        ensure!(
            body.tails.is_empty()
                && body.paired_reads.is_empty()
                && body.paired_call_reads.is_empty()
                && body.fragment.runtime == Some(owner.range),
            "unclosed source obligations"
        );
        let mut defs = body.ssa.blocks[&entry]
            .definitions
            .iter()
            .filter(|d| d.rva == read && matches!(d.op, ir::Op::Load { .. }));
        ensure!(
            defs.next().is_some_and(|d| d.ty == ir::Type::I64
                && matches!(
                    d.op,
                    ir::Op::Load {
                        forwarded_from: None,
                        ..
                    }
                ))
                && defs.next().is_none(),
            "missing explicit return PC load"
        );
        Ok(StableBody {
            body,
            input: ReturnInput(read),
        })
    }
}

// A straight-line allocation followed by register setup has one known
// stack depth. Before the load, exclude stores, calls and implicit effects.
fn entry_read(b: &cfg::Block, u: &UnwindInfo) -> Result<u32> {
    let (alloc, rest) = b.instructions.split_first().context("empty source block")?;
    ensure!(
        alloc.instruction.len == u.prologue_size
            && alloc.instruction.mnemonic == "sub"
            && alloc.instruction.modifier.is_none()
            && u.stack_bytes > 0
            && allocate::stack_adjustment(&alloc.instruction)
                == Some(-i64::try_from(u.stack_bytes)?),
        "unsupported return PC frame"
    );
    let mut read = None;
    for l in rest {
        let i = &l.instruction;
        if i.flow == Flow::Call {
            break;
        }
        ensure!(
            i.modifier.is_none() && i.flow == Flow::Next && matches!(i.mnemonic, "mov" | "lea"),
            "nonlinear wrapper setup"
        );
        match i.operands.as_slice() {
            [
                Register {
                    name: "rax" | "rcx" | "rdx" | "r8" | "r9" | "r10" | "r11",
                    bits: 64,
                },
                base_mem!("rsp", displacement, 64),
            ] if i.mnemonic == "mov" && u64::try_from(*displacement) == Ok(u.stack_bytes) => {
                ensure!(read.replace(l.rva).is_none(), "multiple return reads");
            }
            [
                Register {
                    name,
                    bits: 32 | 64,
                },
                _,
            ] if !matches!(*name, "rsp" | "esp") => {}
            [base_mem!("rsp", _, _), _] if read.is_some() => {}
            _ => bail!("unverified return PC setup"),
        }
    }
    read.context("no verified return PC read")
}

/// A diagnostic recompiled in the original image. The initial return PC,
/// other paired reads and opaque calls must agree in both executions.
/// No fragment or alternative entry address is exported.
pub struct StableDiagnostic {
    bytes: Vec<u8>,
    encoded: usize,
    read: u32,
    ssa: ir::Function,
    reads: Vec<Access>,
    calls: Vec<PairedCallRead>,
}

impl StableDiagnostic {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn instruction_count(&self) -> usize {
        self.encoded
    }
    pub fn return_read(&self) -> u32 {
        self.read
    }
    pub fn ssa(&self) -> &ir::Function {
        &self.ssa
    }
    pub fn paired_reads(&self) -> &[Access] {
        &self.reads
    }
    pub fn paired_calls(&self) -> &[PairedCallRead] {
        &self.calls
    }
}

impl StablePlacement<'_, '_, '_> {
    /// Independently recompile a fast-fail observer at its exact source
    /// address. Unknown incoming transfers remain in the immutable PE.
    pub fn compile_diagnostic(&self, entry: u32) -> Result<StableDiagnostic> {
        let index = self.index;
        let a = index.image_analyzer();
        let row = a
            .map()
            .lookup(entry)
            .filter(|row| row.range.begin_rva == entry)
            .context("missing diagnostic owner")?;
        let u = row.unwind.as_ref().context("missing diagnostic unwind")?;
        ensure!(
            u.chain.is_none()
                && u.handler_rva.is_none()
                && u.frame_register.is_none()
                && !a
                    .map()
                    .lookup(row.range.end_rva)
                    .and_then(|r| r.unwind.as_ref())
                    .is_some_and(|next| next.chain == Some(row.range)),
            "grouped diagnostic"
        );
        let mut layout = index.structural_image().fixed_layout(entry)?;
        layout.relocated_forms = true;
        let g = layout.graph();
        ensure!(
            g.origin == cfg::Origin::Runtime
                && g.range.begin_rva == entry
                && g.range.end_rva == row.range.end_rva
                && g.unvisited.is_empty()
                && g.exception.is_none()
                && !layout.has_region_roots()
                && layout.open_tables.is_empty()
                && layout.terminal_site().is_none(),
            "open diagnostic layout"
        );
        paired_calls::closure_relocated(g, false)?;
        let ssa = fixed::lift_relocated(g)?;
        ssa.verify()?;
        ensure!(
            ssa.blocks.len() == g.blocks.len()
                && g.blocks.iter().any(|b| b
                    .instructions
                    .last()
                    .is_some_and(|l| l.instruction.mnemonic == "int")
                    && fixed::verified_fault(&ssa, b)),
            "missing verified fast fail"
        );
        let (fragment, _, frame) = index.emit_regions(
            &layout,
            &ssa.blocks,
            u,
            (None, None, None, homes::relocated_frame(&layout, u)),
            entry,
            None,
        )?;
        ensure!(
            frame.saved.is_empty()
                && frame.frame_pointer.is_none()
                && frame.valid_call_frame()
                && fragment.runtime == Some(row.range)
                && fragment.retained == 0
                && fragment.encoded == g.instructions().count()
                && fragment.bytes == a.code_bytes(entry, row.range.end_rva)?,
            "diagnostic source replay mismatch"
        );
        partial::verify_links(index, g, &ssa, &frame, true)?;
        let read =
            PinnedReturn::single_read(g, &ssa, &frame).context("unverified diagnostic read")?;
        let mut tails = tail::FixedTransfers::default();
        // The fixed verifier checks the original stack offsets and trap
        // encodings. Only this prevalidated load can read the return slot.
        let (contract, reads, _, calls) = fixed::verify(
            index,
            Some(ReturnInput(read)),
            g,
            &ssa,
            &frame,
            (
                None,
                fixed::ReadCheck::Relocated(&BTreeSet::new()),
                None,
                fixed::Retry::default(),
            ),
            &mut tails,
        )?;
        ensure!(
            tails.calls.is_empty() && contract.is_none(),
            "open diagnostic interface"
        );
        paired_calls::verify(a, g, &ssa, &fragment, &calls, &frame, false)?;
        Ok(StableDiagnostic {
            bytes: fragment.bytes,
            encoded: fragment.encoded,
            read,
            ssa,
            reads,
            calls,
        })
    }
}
