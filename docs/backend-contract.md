# Windows x64 backend contract, v1

Suppose a function calls two helpers. You can [rebuild all three together](#fixed-integer-frames-and-local-calls) or [rebuild just the caller](#independent-function-compilation) and keep the original helpers.

The first part of this guide follows the code through relocation and shows how the compiler checks a stack frame. The [reference](#exception-and-placement-rules) gives the rules for each compiler and instruction.

## Exception-aware independent SSA compilation

When you analyze several functions in one binary, reuse the same [RangeCompiler](../crates/codegen/src/framed/exception.rs). It records which functions call each other. If the binary changes, create a new compiler to rebuild that index.

<p align="center">
  <img src="figures/image-index.svg" width="540" alt="Three function entries share the layout and caller index built from one binary.">
</p>

Each successful call to `compile(entry)` returns a CompiledRange. Even two functions in the same image can have different placement requirements.

```rust
let compiler = RangeCompiler::new(&analyzer)?;
let first = compiler.compile(first_rva)?;
let second = compiler.compile(second_rva)?;
```

### Placement rules

Suppose a function calls a helper. With an Independent result, the linker can adjust the call so it still reaches the helper after the function moves. Check the caller's stack requirements before using the fragment.

With a Fixed result, the function can move as long as each instruction keeps its offset from the start of the function. An Exception result preserves the offsets the handler uses. A Regions result keeps several verified entry points in one fixed layout.

If the result is Joined, move the adjacent ranges together.

Keep the original image mapped. The copy can still refer to the original handlers, external code, tables and unwind records.

### Entry and exception model

A normal return passes the result to the next instruction. If the call throws, the exception dispatcher can transfer control to a landing pad.

<p align="center">
  <img src="figures/exception-paths.svg" width="510" alt="A normal return supplies the result to the next instruction. An exception supplies dispatcher state to a landing pad.">
</p>

[ExceptionSsa](../crates/ir/src/lift/mod.rs) gives the landing pad its own parameters. They describe the state supplied by the dispatcher. The call never produced a return value on this path.

### Selection and placement

A local jump can keep its displacement when the whole function moves. A call to a helper that stays behind needs a new displacement.

<p align="center">
  <img src="figures/external-call.svg" width="570" alt="A call to 0x5000 moves from 0x1000 to 0x3000. Its displacement changes from 0x3ffb to 0x1ffb.">
</p>

The black marks represent five-byte CALL instructions. The processor measures the distance from the end of the instruction. The original call ends at 0x1005, so it must jump forward 0x3ffb bytes to reach 0x5000. The copy ends at 0x3005 and only needs to jump 0x1ffb bytes.

### Disconnected code and inherited frames

A gap between two blocks can hide a switch case or a cleanup routine. A switch table can show where a case begins. A cleanup routine also needs evidence that the caller left the right stack frame in place.

See the [placement rules](#exception-and-placement-rules) for the checks on extra entry points and inherited frames.

## Fixed integer frames and local calls

Function A calls B and C. To rebuild the group with [framed::compile_module](../crates/codegen/src/framed/mod.rs), pass all three entries.

<p align="center">
  <img src="figures/local-calls.svg" width="570" alt="The dashed boundary encloses all three rebuilt functions on the left. On the right only A is rebuilt and its callees stay in place.">
</p>

On the left, A calls the rebuilt copies of B and C. If any function fails to compile, the whole module fails. On the right, [independent compilation](#independent-function-compilation) rebuilds A and keeps the original B and C.

### How the stack frame works

The [test function](../tests/native/offset_frames.s) uses two names for the same stack slot. It writes to `[rsp+16]` and reads from `[rbp-48]`.

<p align="center">
  <img src="figures/stack-offsets.svg" width="640" alt="RSP is 88 bytes below entry. RBP is 24 bytes below entry. Adding 16 to RSP or subtracting 48 from RBP reaches the local at minus 72.">
</p>

Use the stack pointer at entry as zero. Saving RBP costs 8 bytes and reserving space for locals costs another 80. That puts RSP at −88. The function sets RBP 64 bytes above it, at −24. Both addresses land at −72.

### Stack reads after a branch

An eight-byte load needs eight initialized bytes on every path. Here each branch writes eight bytes at a different offset.

<p align="center">
  <img src="figures/definite-writes.svg" width="570" alt="The first path writes bytes 0 through 7. The second writes 4 through 11. Only four bytes are written on both paths.">
</p>

Each × marks a byte written on that path. Only bytes 4 through 7 have a writer on both paths. An eight-byte load would also need proof that the other four bytes were already initialized.

### Where the fifth argument goes

On Windows x64 the first four integer arguments travel in registers. The fifth sits just above the 32 bytes of home space that the caller reserves.

<p align="center">
  <img src="figures/call-stack.svg" width="600" alt="The fifth argument moves from RSP plus 32 to RSP plus 40 because the call pushes an eight-byte return address.">
</p>

The argument stays at the same address. CALL moves RSP down by eight bytes. That is why the caller uses `[rsp+32]` and the callee uses `[rsp+40]`. The callee can overwrite the home space.

### When a function reads an argument buffer

A four-byte store at offset 8 needs a buffer of at least 12 bytes.

<p align="center">
  <img src="figures/argument-buffer.svg" width="570" alt="Writing bytes 8 through 11 of the second argument requires at least twelve accessible bytes.">
</p>

The crosses mark bytes 8 through 11. On Windows x64 the second argument arrives in RDX. Its entry in Body.buffers is 1 because the compiler counts from zero.

### Conditional CRT memory calls

Use [framed::compile_with_memory_contracts](../crates/codegen/src/framed/mod.rs) for supported memset and memcpy calls. Consider a copy of four bytes from the start of a buffer.

<p align="center">
  <img src="figures/copy-overlap.svg" width="570" alt="A copy from bytes 0 through 3 to bytes 4 through 7 is disjoint. Starting the destination at byte 2 would overlap the source.">
</p>

Copy (a) can proceed. Copy (b) would overwrite two source bytes. The compiler rejects it even if a particular runtime happens to copy those bytes in a safe order.

### Check the rebuilt module

The [replay checker](../crates/codegen/src/framed/replay.rs) runs the original and rebuilt functions on the same inputs. Matching return values alone would miss a store to the wrong address.

<p align="center">
  <img src="figures/independent-replay.svg" width="530" alt="The checker compares register values and flags, execution paths and the order of memory operations.">
</p>

The [frame requirements](#frame-and-call-requirements) cover the compiler inputs, buffer limits and linked module test.

## Independent function compilation

Use [framed::compile_independent](../crates/codegen/src/framed/independent.rs) to rebuild a single function while leaving its callees in place. Pass the analyzer, the entry RVA and the declared integer argument count.

<p align="center">
  <img src="figures/call-boundary.svg" width="590" alt="The interpreter compares the original and rebuilt states up to the first external call. Instructions after that call receive structural checks only.">
</p>

If both versions reach the same call with the same inputs, replay has checked the work up to that call. It cannot tell you what the callee returns. A path that avoids the call can be checked all the way to its return.

See the [independent compilation rules](#independent-compilation-rules) for call records, stack arguments and transfers to other functions.

## Whole integer leaves from native binaries

A leaf function makes no calls. [scalar::recompile_leaf](../crates/codegen/src/scalar/leaf.rs) can rebuild one with up to four unsigned 64-bit arguments and a single integer result in RAX. Verify that the caller needs no other outputs.

See [leaf selection and native checks](#leaf-selection-and-native-checks).

## Standalone scalar backend

For a [standalone formula](language.md#compile-a-scalar-formula), the compiler starts at the returned integer and works back through the operations needed to compute it. The caller can rely on the value in RAX. Arithmetic flags may change.

### Optional scalar spills

The compiler needs the same register for two values. It saves A on the stack while B occupies the register.

<p align="center">
  <img src="figures/register-spill.svg" width="515" alt="The compiler saves A in an eight-byte stack slot, uses the register for B and reloads A once B is no longer needed.">
</p>

Once the compiler reloads A, it can reuse the stack slot. Enable this with `--allow-spills` when compiling source code. Fixed-layout image compilation cannot add spills.

See [scalar register allocation](#scalar-register-allocation) for the selection rules and spill limits.

## Local procedures

Use [compile --program](language.md#compile-a-program) for functions with loops, branches or local calls. The compiler checks the generated code against the source program on the supplied inputs.

The [local procedure rules](#local-procedure-rules) cover array layout and call specialization.

## Exception and placement rules

### Choosing a destination

For fixed placement the compiler rounds SizeOfImage up to a multiple of 64 KiB and adds it to the original RVA. Use `compile_exception(entry, destination)` to choose an aligned destination for an exception range.

### Entry verification

The verifier checks that every block belongs to a verified path. It checks types and local dominance at each entry. Ordinary edges must supply every parameter of the next block. The single-entry verifier still rejects detached blocks.

A landing pad tells you where execution could resume. The original handler decides which exception matches and what values the unwinder supplies. The backend keeps that dispatch intact. The ordinary optimization and execution APIs do not apply to ExceptionSsa.

### Instruction selection and unwind data

The fixed-layout compiler checks the code twice.

1. At the original address, it must reproduce every selected instruction byte for byte. Only verified alignment gaps may fall outside selection.
2. At the new address, it decodes the result again. Only the approved displacement fields may change.

With the same incoming state and external environment, the two instruction streams perform the same ordered memory operations. This check alone cannot establish whether the bytes they read were initialized.

Every reached block must fit the original register assignments within the budget of 14 general-purpose registers and 16 XMM registers. The compiler disables copy folding and merging. It preserves even a jump to the next instruction and the NOP at a verified return address after an unwind resume call.

The selected operands and references must match the source. So must the instruction widths and the order of stack adjustments. Both the canonical and anchored encoders must reproduce the source bytes. A retained instruction fails this check.

The compiler checks the prologue against the unwind record. It compares code offsets, register saves, stack allocation and the handler RVA. For relative exception tables, the new runtime record reuses the original unwind RVA. The compiler generates no new language data.

The function-relative call-site table maps each protected interval to its action index and landing offset. An independently verified switch arm or disconnected entry can also start a new path.

An exact COFF function definition can identify a direct destination outside the runtime table. The entry must point to executable bytes backed by the file and decode successfully.

Structural relocation and fixed-layout SSA both preserve the original destination. Look in declared_calls and declared_jumps for the evidence. The symbol tells you where the function starts. It cannot establish callee behavior or resolve an indirect jump.

### Additional entry points

If compact compilation leaves gaps in a range with no language handler, RegionSsa can cover it using additional entry points. Each entry needs independent evidence and starts with fresh machine parameters. The compiler must verify every block and match every emitted instruction to its original slot.

The scanner looks for a RIP-relative table followed by a signed 32-bit load, a base addition and an indirect jump. It checks up to 16,384 consecutive aligned entries in read-only data. No entry may overlap a loader relocation. At least two different destinations must lie inside the function.

After splitting blocks the compiler checks the dispatch again. The open_tables field records the dispatch block and table RVA. The original table still points to the original code. The index bound remains unknown and the jump remains indirect. This table cannot establish a boundary in another range.

A cleanup block with no prologue can inherit a frame from the function that transferred control. [Cold-frame discovery](../crates/codegen/src/structural/cold.rs) follows transfers from verified landing pads. The two unwind records must agree on the handler, allocation and physical save slots.

An interior target must start an instruction in a complete decode between independently verified boundaries. A target in the middle of an instruction fails the check.

A cold fragment can inherit an allocation recorded at offset zero and nonoverlapping register saves. Its caller must supply that frame. A straight-line path can prepare arguments, call another function and end at a fault or a verified resume address. The compiler checks every operation and continuation after encoding.

Calls require an aligned stack with 32 bytes of home space. A path that only faults may use a smaller frame. Neither case allocates a new frame.

### Limits and measurement

The Windows GNU x64 path described here supports version 1 unwind records with both handler flags set. It requires a recognized Rust or GNU C++ personality and supported call-site data. Unsupported selectors, opaque handlers, chained records and ambiguous layouts prevent this path from compiling the range.

The [native tests](../tests/structural.rs) exercise normal returns, local handling and cleanup during propagation. The offline survey counts emitted fragments. It does not install them in the image.

Compare runs using the same image digests and entry ranges. Count each range once and track changes to emitted bytes separately. The [relocation check](analysis.md#check-relocation) measures a different property.

## Frame and call requirements

### Module inputs and results

Pass a map from each function's entry RVA to its integer argument count. Each function can take 0 to 16 arguments. On success you get a Body for each entry.

The fragment holds the code to link. The frame describes the stack allocation and saved registers. The compiler encodes the new prologue's AMD64 UNWIND_INFO in unwind_bytes and lists stack reads and writes in accesses. Each access uses the stack pointer on entry as its origin.

Before linking, verify each signature and check that address constants remain valid at the new location. Bind every local call to the rebuilt function.

### Offsets in the unwind record

The [frame model](../crates/codegen/src/framed/frame.rs) uses two different origins for RBP. In the [stack example](#how-the-stack-frame-works), Frame.frame_offset is 64 because RBP sits 64 bytes above the current RSP. Frame.frame_pointer is negative 24 because that same address sits 24 bytes below the entry RSP.

The frame_offset value must be a multiple of 16 from 0 through 240. The unwind header stores the offset divided by 16 in the upper four bits of the frame register byte. The lower four bits hold register number 5 for RBP.

The frame_pointer value includes earlier pushes and allocations. The original and generated prologues must agree on both offsets. The tests also cover a 240-byte offset across a call and signed 128-byte stack adjustments.

### Stack reads and calls

The prologue can save each nonvolatile general-purpose register once and reserve up to 4,096 bytes in a single allocation. Each byte the function reads must come from a declared stack argument or a write on every path to the read.

At a direct call, the target must belong to the module. The caller aligns RSP and provides 32 bytes of shadow space plus any initialized stack arguments. Before a plain RET the function releases the allocation and pops the saved registers in reverse order.

The [stack analysis](../crates/codegen/src/framed/slots.rs) keeps separate bounds for locals, home space and stack arguments. It rejects accesses that overlap a saved register or the return address.

At a branch join, only bytes written on every incoming path count as initialized. If a loop brings back fewer initialized bytes, the compiler checks the block again. After a call the caller must treat the outgoing argument area as potentially overwritten.

### Instruction selection and padding

The compiler matches lifted SSA to the original operand forms and allocates registers without adding spills. It checks stack adjustments and access order along with local transfers and normal returns. The [independent leaf compiler](#whole-integer-leaves-from-native-binaries) uses a separate selection method and coverage measure.

Signed ADD and SUB immediates use the same calculation for changes to RSP. The emitted instruction preserves the original operation and its effects on flags. A saved RBP can be set with `mov rbp, rsp` or `lea rbp, [rsp+offset]` using a 64-bit base with no index or segment override.

The compiler checks every prologue operation and its end offset against the original version 1 unwind record. It reconstructs the generated prologue and writes the new offsets into the unwind codes. Chained records, exception handlers, incomplete ranges and unsupported frame operations fail this check.

Layout fixes branch displacements in both directions. An empty fallthrough block gets a one-byte NOP so that two block entries keep distinct addresses.

The compiler can omit up to 31 bytes of interior padding only when all of these conditions hold.

- A jump or return immediately precedes the gap.
- The gap ends on a four-byte boundary just before a reached block.
- Every byte belongs to a canonical x64 NOP that round-trips through the encoder.
- No known transfer from another range, export or image entry points into the gap.

The control-flow graph still records the gap. Before moving the code, rule out any additional entry points or data references into those bytes.

Indirect transfers and unresolved references prevent module compilation.

### Argument buffers

The default module compiler rejects memory outside the stack. Use [framed::compile_with_buffers](../crates/codegen/src/framed/mod.rs) when a function accesses memory through one of its first four arguments.

The caller must keep the memory initialized and accessible throughout the call. Buffers must stay outside active stack frames. They may overlap one another unless a [copy operation](#conditional-crt-memory-calls) requires separate regions.

The [pointer analysis](../crates/codegen/src/framed/buffers.rs) follows full-width register copies, constant displacements in ADD, SUB and LEA, and exact eight-byte stack reloads. Overwriting even one byte of a saved pointer invalidates it.

Every path into a join or loop header must agree on the argument and offset. The compiler analyzes local callees first and translates their requirements back to the caller's arguments. It discards volatile register values and outgoing stack bytes after each call.

The check fails for an unknown base, a negative effective offset or a required extent above 4,096 bytes. Indexed addresses and stack pointers that escape the frame also fail.

### Memory call limits

The compiler accepts a direct call to a [recognized import thunk](../crates/codegen/src/framed/library.rs). The thunk must be a six-byte RIP-relative jump to a slot with the exact symbol in a supported CRT module. The compiler checks the declaration without reading the loaded slot. Ordinary lifting still stops at the import boundary.

A constant count can be as large as 4,096 bytes. It must be a literal or its zero extension. A variable count must come from an unchanged entry argument with a recorded upper bound of at most 256 bytes.

The compiler passes these limits back through local calls. It rejects computed counts it cannot track. It never truncates a count to fit.

A nonempty memcpy requires separate source and destination ranges. The compiler checks offsets within a single argument directly. If Body.disjoint_buffers is set, every pair of reported buffer regions must be disjoint. This can exclude callers whose actual copies would be safe.

Before replay, Body::check_arguments checks unsigned lengths, address overflow and required separation. The generated code contains no runtime checks. You must supply valid buffers and bind each call to the correct routine. The model assumes a clear direction flag and a normal return.

- Body.memory_calls identifies each original call site, thunk and slot. It records the declared symbol and routine. A null length denotes a variable count.
- Body.length_limits gives the maximum unsigned length for each count argument.
- Body.buffers reserves the full maximum extent even when a particular call uses fewer bytes.

The [IR model](../crates/ir/src/lift/memory_call.rs) uses three synthetic blocks inside the thunk range. It checks R8 before touching memory. A fill uses the low byte of RDX. A copy reads from the address in RDX. Both return the original destination in RAX.

The other six volatile integer registers and the arithmetic flags become undefined. The model describes the memory visible across the call. It makes no guarantees about the CRT's internal access order, faults or concurrent access.

The native fragment keeps a fixup to the original thunk. A new link must bind the fixup to the matching symbol. Unknown pointers, overlapping copies and unresolved transfers fail compilation.

### Testing a linked module

The [replay checker](../crates/codegen/src/framed/replay.rs) decodes the emitted bytes and lifts the reconstructed graph. It maps the generated blocks, instructions and call return addresses back to their source locations. The interpreter then compares registers, flags, execution paths and ordered memory effects for the inputs you supply.

Run the [Windows integration test](../tests/framed.rs) to check a linked DLL as well.

```text
cargo test --release --locked --test framed -- --nocapture
```

The test compares generated code and unwind bytes with the linked image. It exercises Windows unwinding and compares return values and final buffer contents. These results cover the tested inputs.

The [native caller](../tests/native/framed_caller.c) tests shared and separate buffers. It covers swapped arguments, offset pointers, odd copy lengths and variable counts from 0 through 256. The negative cases include a computed count, overlapping copies and an excessive length.

## Independent compilation rules

### Call records and linking

The result includes a relocatable Independent fragment, frame and unwind data, call records and stack accesses. It also includes the two verified IR functions used for comparison. A leaf can compile before the caller has established its buffer requirements.

#### Call sites

Each call keeps its fallthrough continuation. The record gives the source site and continuation RVAs. It also records the generated instruction and return offsets, stack delta and target operand.

#### Linking

A direct call keeps its image fixup. Bind recursive calls using the original entry identity. A thunk identifies the declared import slot. RIP-relative slots carry image or import fixups. Register and memory calls retain their operands. The symbol alone cannot establish a runtime destination.

#### Frame checks

Calls require a fixed Win64 frame with correct alignment and at least 32 outgoing bytes. The callee may overwrite its home space. Earlier writes to that space cannot justify later reads.

The compiler checks direct stack offsets, returns and local branch targets. It validates the unwind shape and decodes the emitted instructions again. It compares sites, operands, fixups and continuations before translating addresses back to source labels. Unsupported frames, handlers, chained records and unresolved transfers can prevent compilation.

[ir::lift_independent](../crates/ir/src/lift/mod.rs) represents the pre-call state as an UnknownTarget exit with a structural continuation. This applies even to a direct call with a known address. The interpreter never substitutes inputs for unknown outputs.

#### Caller responsibilities

Verify the signatures and outgoing stack arguments beyond home space. Check pointer validity and aliases, including indexed accesses and escaped stack addresses. Verify constants, imports and relocation range.

The [native test](../tests/independent/main.rs) relinks five callers against unchanged external definitions. It checks linked bytes and unwind records before comparing returns and output words.

### Instructions with external effects

If a function fails to decode, fixed relocation can retry it at the original
instruction offsets. A complete retry can confirm which stack arguments
a caller wrote before an existing call. The call sites and destinations
must match the first pass. A newly discovered call supplies no evidence.

The interpreter never touches hardware. A counter read produces one unknown
sample split between EDX and EAX. Port operations and memory fences keep
their order. The interpreter stops at a halt, an interrupt control change
or a processor register write. Replay assumes the same external events
and processor state in both runs.

A leaf that runs CPUID or XGETBV can use RBP to reach local variables.
The compiler checks where the prologue set RBP and verifies each stack
access against the frame.

Streaming stores keep their original store policy. Before writing any lane,
the interpreter checks alignment and write access across all 16, 32 or 64
destination bytes. Relocated streaming stores may use an indexed
address in a closed leaf when neither register is RSP or RBP. The
original scale, displacement and store order must survive replay.

The independent verifier supports unmasked VMOVUPS, VMOVAPS and VMAXPS
with volatile vector destinations. VMOVNTPS and VMOVNTDQ require the
streaming store proof. Exact replay allows VZEROUPPER between the final
POP and RET. Stack verification still checks every restore and SSA
preserves the upper-lane effects.

### Fault exits in independent compilation

UD2 ends a block at its current stack depth. Fixed relocation also recognizes
the Windows fast-fail instruction INT 29h when the block has no successors.
Replay checks the instruction bytes and the trap record at the original
address. A different interrupt vector fails this check.

A call before a fault still needs a continuation. The fault tells us nothing about whether the callee returns.

The stack checker processes all reads before the fault. A paired-memory
certificate requires the same ordered operations, a matching final fault at
the end of both blocks, no outgoing edges and one descriptor per fault.
This proves agreement for matching input memory, including residual bytes.
It does not establish initialization. A fault supplies no normal return
facts. The unwinder can recover saved registers from the live frame.
Returning paths and ordinary tails still need their restores.

### External tails and split ranges

[framed::compile_with_boundaries](../crates/codegen/src/framed/independent.rs) and CallerIndex::compile_with_boundaries extend the independent compiler. The existing compile_with_tails API retains its stricter direct-chain policy. Generated transfers are decoded again before their source coordinates are restored. As with ordinary external calls, the interpreter compares the state before crossing an open edge. No execution target is resolved.

#### Import thunks and leaf functions

A discovered import thunk must start at an exact entry outside the runtime table. Its only instruction is a six-byte RIP-relative jump. The decoded operand and import relocation must agree with the declared slot and symbol. Supply the original slot binding. This leaf has no unwind record.

RangeCompiler can also rebuild a frameless function that ends in a jump.
For example, it can adjust RCX and jump to an import. The compiler checks
the whole function and replays each jump. It rejects stack accesses and
any known stack argument requirement along the chain. The linker still
needs the original import binding.

When a separate function jumps into a leaf or thunk, the compiler follows
the chain within a fixed budget. Its caller must supply every stack argument
byte the chain reads.

#### Destinations in the original image

RangeCompiler checks an exception target's handler table, original prologue and unwind record. Stack analysis must cover the landing blocks. Keep the target and its exception metadata mapped.

A call into a gap in executable code needs a typed COFF entry at the exact destination. The first instruction must decode without overlapping a runtime range, loader field or competing function start. Preserve the call operand and continuation. The declaration says nothing about the callee's effects.

A frameless adapter left in an executable gap also needs an exact COFF entry. It can use up to 16 instructions ending in an indirect jump. Before that jump it can only copy full-width volatile registers or perform unindexed loads derived from Win64 register arguments. Keep the adapter at its original address and record the last operand in open_successors. The target and signature remain unknown.

#### Tail transfers

An indirect tail must restore the frame in both versions and leave RSP at its entry value. The register or address operand must match, including any required slot relocation. Preserve external entry identities, pointer values, stack arguments and the runtime ABI.

A direct tail can reach an import thunk or a chain ending in an indirect jump. The compiler checks the recorded destination or exact discovered thunk and follows direct edges under a bounded analysis of fixed slots. Each entry in open_successors still represents an unresolved transfer. An empty required list covers only known fixed accesses.

A public wrapper can call a helper and then jump to a private function.
If that jump is the only known way in, the compiler checks that the wrapper
restores the stack first. The private function can then read from the caller's
32 bytes of home space. Each byte it reads must match in both versions.
This check gives no guarantee about stack arguments.

#### Branches and fallthrough

A conditional jump across ranges must keep its predicate, destination and local fallthrough. Re-encode the rel32 displacement. If the frame is live, the destination must inherit its unwind state. Keep the destination code and metadata.

A final one-byte NOP after a call needs a recorded fallthrough at the end of the range. The next byte must be executable and backed by the file. Preserve the original stack delta and bind the emitted jump to that byte. Even a call that usually terminates needs its continuation and environment intact.

The [tail checker](../crates/codegen/src/framed/tail.rs) restricts frameless register exits to an incoming Win64 argument or a register loaded from an unindexed memory operand. The shape check cannot prove that an unknown runtime address points outside the fragment. Relinking must preserve the meaning of any original code pointers. General computed dispatch and indexed jump tables lack a relocation proof.

The [continuation checker](../crates/codegen/src/framed/continuation.rs) treats a conditional jump into a cold range as a transfer with the current frame. It requires a recorded entry, no handler or chain, an offset-zero inherited unwind description, matching stack depth, and the same physical saved-register locations.

It compares pushes with explicit saves using offsets relative to the final RSP. Unsupported frame registers, mismatched saves and other unwind operations fail this proof. The native [fixture](../tests/independent/external.rs) exercises equivalent and incompatible unwind descriptions, a returning end-of-range call, and relinked external operands.

### Caller-backed stack arguments

[framed::CallerIndex::build](../crates/codegen/src/arguments/mod.rs) scans the recorded and inferred entry graphs of one immutable image. Use `index.compile(entry)` for a four-register attempt with automatic stack inference on a bounds rejection. A successful ordinary compilation has a fragment alone. A successful extension includes a StackContract. An unsupported contract has evidence and no fragment. Other compilation failures return an error. The explicit-argument API remains available when signatures are known.

The wider diagnostic pass allows up to sixteen Win64 integer positions. It collects the union of directly accessed incoming bytes, including writes and fixed stack operands of memory-indirect calls. The highest byte determines the minimum slot count. Holes do not imply additional reads.

The compiler checks the contract before recompiling with the smallest bound. A four-byte read of the fifth argument requires caller RSP + 32 through +35, which becomes callee entry RSP + 40 through +43 after the return address is pushed.

For each direct site, the caller must have a verified fixed frame, correct alignment, space for the highest slot, and writes covering every required byte on every modeled path. The analysis intersects byte sets at joins and iterates until stable. A prior call clears all outgoing writes.

An unknown destination can invalidate earlier stores. A potentially changed stack base makes the state unusable. The compiler withholds fragments on a missing independent direct caller, a public entry, an observed alternate transfer to the entry, or any failed caller check. A recursive call can contribute evidence only alongside a separate caller.

#### Large callers

The caller analysis also accepts a split prologue with an immediate allocation size loaded in EAX, an exact file-backed MinGW stack probe and an immediate continuation subtracting RAX from RSP. The helper preserves RAX and RSP on normal return. Its complete instruction sequence, continuation and unwind offsets are checked. This authorizes evidence about later calls in the caller. It does not authorize lowering that large frame itself.

#### Switch callers

The [caller walk](../crates/codegen/src/arguments/switches.rs) can add local successors after an unsigned upper bound, proved index extension or copy, and a RIP-relative table of signed dwords. All entries must map to instruction starts inside the original range. Reject writable, executable, truncated or oversized tables and check the guard again after decoding the destinations. These edges are local to the caller analysis. No runtime address is read.

Contract ranges are half-open byte offsets from callee entry RSP. They describe a minimum footprint under the discovered direct calls. They establish neither the source-level signature nor the values supplied. Indirect or undiscovered callers, runtime pointer validity, escaped or indexed accesses, and callee effects remain outside the proof. The [native test](../tests/independent/main.rs) relinks a private six-slot callee with two callers and exercises a branch join, partial-width writes, RBP-relative slots and negative controls.

### Stack aliases and output arguments

If the ordinary fixed-slot check fails in an independent function, the [output analysis](../crates/codegen/src/outputs/mod.rs) tracks pointers relative to entry RSP and the four Win64 register arguments. It handles full-width register copies, fixed LEA displacements and intact eight-byte stack spills. At each join it retains only identical pointer facts. Overlapping or unknown stores invalidate affected pointer reloads. The ordinary byte-level check runs again with any additional proven writes. The generated memory operations stay unchanged.

A direct helper contributes bytes written through an argument on every normal return. The caller maps them back to the actual argument address at the call. The analysis intersects these sets through control flow and unions possible writes when checking whether a saved pointer survives a leaf call.

A missing or unbounded effect summary clears saved pointer facts. Unknown calls never supply output bytes. The work limit is 100,000 instruction and block visits per recovery, at most four active functions including the root and 1,024 argument bytes per summary. Unknown frames, cycles in the active call chain and unmodeled exits cannot establish a helper output.

Each independent fragment can report stack_writes with its instruction RVA, optional callee RVA, entry-relative offset and size. This is structural evidence of a write. It establishes neither a concrete value nor a runtime binding. The model assumes Win64 register preservation, valid frame separation and normal returns. Synthetic replay still stops before the first external call.

#### Bounded writes

Pointer facts survive known 64-bit immediate adjustments. A direct thunk for a recognized CRT memset or memcpy can establish up to 4,096 output bytes given a known length and destination on normal return. This assumes the declared routine contract, valid buffers and nonoverlap for memcpy.

REP MOVSQ and STOSQ can contribute up to 512 elements when RCX is known and the Win64 forward direction holds. These write facts establish coverage only. A write does not prove the source contents. Unknown lengths and partial writes cannot justify a full subsequent read.

#### Stack fences

Locked BTS, BTR and BTC with an immediate bit index inside a single memory word use one paired atomic read and write. CF reflects the original bit. Register-indexed locked bit strings and immediates outside the word remain unsupported. The fixed verifier retains the alias barrier for an unknown destination.

Fixed relocation can replay an implicit atomic `XCHG [base + displacement], RAX` using a 64-bit address with no index or segment prefix. The base must differ from RAX, RSP and RBP. The verifier still checks pointer origins, ordered effects and possible aliasing across the exchange. This grants no stack initialization or callee summary. See the [native exchange tests](../tests/independent/instructions.rs).

LOCK OR qword [RSP], 0 preserves each byte and stays in the ordered access trace. The stack checker can carry the prior definition mask through it when arithmetic flags cannot be consumed before a full overwrite or standard call. It never creates new defined bytes in that case. See the [frame and memory fixtures](../tests/independent/frame_memory.rs).

Fixed relocation also accepts the five-byte `LOCK OR byte [RSP], 0` in an unframed leaf with closed control flow and no other explicit stack operands. The verifier requires an ordered atomic byte read and write, unchanged instruction bytes and dead arithmetic flags. A 32- or 64-bit logical right shift by an immediate from one through width minus one can end this flag check. The operation preserves the return address and grants no stack initialization or caller data. See the [leaf barrier tests](../tests/independent/leaf_barrier.rs).

#### Conditional outputs

When ordinary recovery still leaves a read unresolved, the [conditional analysis](../crates/codegen/src/outputs/conditions.rs) partitions each helper's returning paths by the bytes written and the known return word. It tracks constant RAX results, copies, zero extension, truncation, intact scalar spills and forwarded helper results.

A call replaces the previous pending result. A directly restored tail can forward its target's summary. An unmodeled transfer cannot supply a status or additional bytes. Arguments 5 through 16 are symbolic until the caller supplies an intact eight-byte pointer in its allocated outgoing area.

For a supported compare or self-test and conditional jump, intersect the byte sets of all return cases compatible with the edge. An unknown return participates on both edges. Empty sets of compatible cases provide no evidence. Signed and unsigned comparisons use the instruction width.

A narrower result discards high bits before comparison. A later flag write invalidates the predicate. Unknown stores and overlapping writes invalidate affected spills. Limit each helper to 32 incoming partitions per block and 64 distinct return cases. Budget failures supply no new evidence.

A conditional stack_writes record includes a guard with branch RVA, successor RVA, taken direction, condition, compare and result widths, right operand and compatible returns. A null return denotes an unknown value. The slot checker applies those bytes only on the named edge and intersects definitions at joins.

If replaying the slot proof without conditional records succeeds, omit all guards. The status and pointer analysis adds evidence only. It never folds a call, deletes a branch or changes the generated code on that assumption.

#### Path-sensitive stack reads

When the preceding proofs fail on an independent function, the [path checker](../crates/codegen/src/outputs/paths.rs) starts at entry with the same declared argument bytes. It checks reads before writes, keeps branch-specific definitions separate and follows both successors unless a value, intact equality predicate or known non-null frame pointer rules one out.

An address with a known scaled index can supply individual bytes on each loop iteration. A skipped loop supplies none. Merging intersects facts and schedules the destination again if it lost evidence.

For each exact direct target and register-argument context, the checker keeps the written bytes common to every return with the same result. It maps them back through argument bindings at each call. An unknown result remains possible on both edges. Unknown, recursive or over-budget helpers supply no new writes.

Across calls the checker discards volatile values and outgoing shadow bytes. It relies on Win64 frame ownership to retain spills in a function's own unexposed incoming home area. An overlapping store invalidates a stored pointer. These are initialization proofs under the independent compiler's ABI and memory preconditions. They do not prove buffer contents or validate an external implementation.

Each block has 16 states, or 128 for a block with a self edge. Each invocation has a 4,096-state limit. A root has a shared budget of 75,000 instruction and block visits, up to five active frames including itself, and 32 return cases per helper. A root that exceeds a limit cannot pass. The proof changes eligibility only. Existing lowering, unwind, no-spill and replay checks still apply.

The survey attaches a read_proof to successful candidates and records failed attempts in read_proofs by entry. A closed original read requires completed analysis, a checked site and no missing bytes on any incoming state. The unions seen_defined and missing can overlap.

A later failing read still blocks compilation. Branch, backward-edge, write and callee RVAs describe traversal and may include speculative helper analysis. They do not attribute a gain to an individual feature. See the [native fixtures and rejection controls](../tests/independent/read_proof.rs).

#### Multiple outputs and return-dependent initialization

For entries still blocked after path analysis, a second bounded pass translates known argument pointers into the callee's entry-RSP coordinates. A nested call adds its caller's frame size and the return-address width. The summary cache includes those coordinates, so the same helper with overlapping outputs and with disjoint outputs gets different contexts. An unknown displacement gives no disjointness evidence.

A write through a translated pointer invalidates overlapping spills. A verified leaf's union of possible stores determines which pointer spills may survive a call. Its guaranteed writes are computed separately by intersection over each class of normal returns. Those bytes map back through the argument bindings, including known stack arguments up to position 16. An alias can supply only the bytes it actually covers. The reserved outgoing shadow area never supplies surviving definitions.

At helper joins the pass can retain up to 32 extra states per block for different sets of written bytes and EAX zero tests. The per-invocation state and visit limits still apply. A return can be exact, unknown, or known nonzero in EAX.

A nonzero fact survives intact copies and scalar spill/reload pairs. Truncating EAX to AL loses a full-width nonzero fact. An unconstrained return remains compatible with either branch. Only a complete refinement that preserves every previously proved read is selected.

A direct error helper can also end a path under the Windows CRT contract. This requires a recorded handler-free helper of at most 32 blocks, checked forward successors, and the same declared CRT exit thunk on every path. Mixed returns, cycles and unverified imports cannot justify this exclusion. The call instructions remain in the output. This assumes the declared CRT contract and performs no runtime target resolution.

The optional read_proof.outputs records one-based argument numbers and half-open byte ranges relative to the caller's entry RSP, keyed by call RVA, callee and return case. A null result with nonzero_eax set means the low 32 bits are nonzero. Other null results are unconstrained. These ranges describe individual cases. Only the final read checks establish closure. The terminating_calls field records the caller site and the CRT thunk RVA.

#### Optimized stack and pointer provenance

If a read is still blocked, the [origin analysis](../crates/codegen/src/outputs/paths_origins.rs) can retry with the same per-attempt limits. A successful previous proof is retained. This pass assumes a well-formed Win64 caller with valid external objects disjoint from the callee's private frame. It tracks register values derived from incoming arguments, constants and their supported arithmetic.

A store through such an address can preserve a private pointer spill even when the index is unknown. Loads, unsupported computations and clobbers remove the register fact. Joins retain only facts common to all incoming states. Calls invalidate volatile registers.

A separate proof handles a caller that forms one local address in a volatile scratch register and places it in a stack argument immediately before a direct call. The argument slot can survive a nested call only while the callee has no frame-address escape and has not accessed the slot.

A second address formation, an intervening copy or a possible overlapping access ends the proof. The register convention and stack ownership preconditions matter here. Code that passes extra arguments in scratch registers or fabricates pointers into another frame falls outside this contract.

Possible stores propagate from nested helpers to their callers. A missing binding or unknown footprint invalidates this upper bound. At eight distinct cached contexts for one target the retry may analyze that helper again with unconstrained inputs.

Argument bindings are reapplied at the call. A generic summary cannot inherit writes that depend on a specialized input. The optional disjoint_stores, private_arguments and generic_helpers fields record sites or target RVAs visited during analysis. Several diagnostics may describe the same proof.

A locked zero OR at [RSP] stays in the compiled fragment. Shifts, multiplies and sign extensions can be traversed while looking for the next definite flag overwrite or ABI boundary because they do not consume incoming arithmetic flags. A variable shift alone never discharges the obligation. A byte-preserving fence supplies no newly initialized bytes.

### Compiler-assisted signatures

Compiler declarations from a byte-identical build can supply argument widths when independent callers are unavailable. [StackContract::covered_by_parameters](../crates/codegen/src/arguments/mod.rs) checks every required byte against the declared width in its eight-byte slot. Four bytes of an integer argument cannot cover an eight-byte read. A signature does not override a failed direct site, alternate transfer or public entry. The normal binary-only inventory retains the caller exclusion. This evidence is available only for matched compiler builds.

### Independent SSE2 fragments

The [independent compiler](../crates/codegen/src/framed/independent.rs) accepts legacy XMM transfers, packed integer equality for bytes, words and dwords, low and high unpacking through qwords, UNPCKLPD/UNPCKHPD, PSHUFD/PSHUFLW, SHUFPD, MOVHLPS/MOVHPS, PMOVMSKB, packed bitwise operations, wrapping packed addition and subtraction through qwords, immediate word and dword shifts, logical qword shifts and PSRLDQ. Scalar MOVSS and MOVSD copy bits.

- The [lifter](../crates/ir/src/lift/vector.rs) reads both source halves before writing either destination half. It uses typed extracts and inserts, sign-extended equality bits and 64-bit vector lanes. PMOVMSKB places byte 0’s sign in bit 0 and clears bits 16–63. Legacy encodings preserve upper YMM lanes and flags.
- The frame checker permits writes to XMM0–5. An independent fragment can write XMM6–15 only with a matching UWOP_SAVE_XMM128 record. Check the physical save slot relative to the final RSP, account for any RBP bias, reserve the save area and require a restore on every ordinary return and tail path. Any later clobber invalidates the restore. The encoder regenerates the unwind slots from the selected prologue. Split continuations with vector saves stay excluded. Fixed stack slots must cover the entire operand. A 16-byte write defines all 16 bytes and a partial write cannot justify a later full load. Indexed vector accesses through RSP or the designated frame pointer are excluded. External pointer validity and alignment remain caller obligations.
- For m128 the interpreter checks the required alignment and represents both 64-bit accesses in order. Selection retains the original memory operand and the encoder checks the resulting instruction. [Native tests](../tests/independent/simd.rs) compare lane outputs, masks, carry and stack behavior.

#### Scalar operations

The independent path uses [typed scalar IR](../crates/ir/src/scalar_float.rs) for single and double arithmetic, min/max, comparisons, precision conversions and signed integer conversions with truncation on output. Legacy scalar writes preserve untouched XMM bits. COMI/UCOMI set CF, PF and ZF according to ordering, set all three on unordered inputs and clear OF, AF and SF.

Replay assumes round-to-nearest, gradual underflow and masked exceptions. MXCSR status, unmasked traps and x87 state are outside replay. Selection preserves the original instruction and precision. The general analysis mode retains its existing unsupported-float findings.

#### Legacy packed operations

Independent SSA lifts packed single and double arithmetic and min/max to individual scalar lanes under the same replay assumptions. The eight legacy comparison predicates produce zero or all-ones masks without changing integer flags. Scalar comparisons preserve the rest of XMM.

SSE4.1 replay covers BLENDVPS with the implicit XMM0 mask, INSERTPS with its lane and zero selectors, PACKUSDW with unsigned saturation, and ROUNDPS under the default MXCSR assumptions above. PEXTRW uses the low three selector bits. A memory destination receives exactly two bytes, while a register destination receives a zero-extended word.

PHMINPOSUW chooses the lowest index on unsigned ties. PALIGNR reads both inputs before shifting, and PTEST computes flags from all 128 bits. VCVTDQ2PD reads two or four signed dwords. The EVEX register forms of VPBROADCASTD and VPBROADCASTQ take their input from a general-purpose register. Both conversion and broadcast clear vector lanes above the encoded width.

CVTDQ2PS converts signed dwords, while CVTTPD2DQ and CVTPD2PS clear the upper 64 bits of the destination. Duplicate, interleave, logical and saturating pack operations use integer slices. All input lanes are read before updating the destination. The native SIMD fixture compares the output bytes of both DLLs and checks samples against the interpreter.

#### Independent integer operations

Support accumulator sign extension, the high half of MUL and register BT. For dword and qword DIV, check the selected instructions within the same block for a full high-half zero by MOV, self-XOR or self-SUB without an intervening clobber. IDIV requires an immediately preceding CDQ or CQO of matching width.

Keep the actual faulting operation for a zero divisor or signed overflow. The compact harness keeps its own divide guards. The IR represents a faulting result as undefined and does not establish exception equivalence. The [fixture](../tests/native/simd.c) checks the native exception separately.

#### Repeated memory operations

Canonical REP MOVSQ and REP STOSQ consume RCX and DF and update RDI, plus RSI for copies. Require saved nonvolatile index registers. [Replay](../crates/ir/src/eval.rs) charges the iteration budget before touching memory and checks reads and writes in architectural order, including overlap. A zero count has no memory accesses. A locked qword OR with zero remains a locked read and write with the same stack checks. The oracle is single-threaded. See the [native and IR tests](../tests/independent/instructions.rs).

#### Gaps in independent ranges

The external-boundary mode accepts up to 255 bytes of canonical NOPs after a jump, return or UD2, including terminal padding. Each NOP must re-encode exactly. Any known incoming destination, export or image entry in the span blocks omission. Discovery continues to expose the gap. An adjacent UD2 after a trap can be a separate decode root and must be emitted. The standard alignment check retains its 31-byte limit.

### Cache prefetch hints

The independent compiler preserves memory forms of PREFETCHT0 (`0F 18 /1`) and PREFETCHT1 (`0F 18 /2`). Each hint uses the normal effective address calculation and RIP-relative relocation rules. The m8 encoding describes the operand form. No byte is consumed from a buffer, stack argument or snapshot. Hints preserve all registers, flags and stack facts. Register forms, LOCK and other group selectors remain unsupported.

The optimizer keeps each occurrence and its address dependencies in order, including repeated hints. Replay checks the source RVA, locality, address bits and known mask. Cache residency, timing and whether hardware acted on a hint are outside the model. The [native fixture](../tests/independent/prefetch.rs) exercises carry across hints, repeats, scaled indices, stack addresses and relocation after relinking.

### Direct tail transfers

[framed::compile_with_tails](../crates/codegen/src/framed/independent.rs) adds direct tail jumps to the independent route. Pass the declared Win64 integer argument bound, or use CallerIndex::compile_with_tails to require evidence for fixed incoming bytes beyond the four register positions. Existing compilation methods retain their previous scope.

- Exit. Only an unconditional, unmodified direct JMP to the beginning of another recorded runtime range qualifies. The source and selected block must release the fixed stack allocation and pop every saved register in reverse order. The computed exit RSP must equal entry RSP. A tail-only function needs no local RET. The jump reuses the incoming return address and the caller-provided home area. There is no continuation or extra return address.
- Stack arguments. The [target scan](../crates/codegen/src/framed/tail.rs) checks the fixed frame and collects directly accessed argument bytes relative to entry RSP. It follows direct tail chains with a visited set, up to 32 distinct entries per target and a 65,536-instruction budget shared across the root’s targets. It does not inline ordinary callees. The compiler includes the target ranges in the source function’s argument bound. With automatic inference, all discovered direct callers must cover the union of wrapper and destination requirements. Unsupported frame changes, indexed stack references, unresolved successors and out-of-window arguments block the transfer. Types, escaped pointers, general aliasing and undiscovered entry paths remain outside the proof.
- Relocation. The selector emits a five-byte JMP with an image-relative target and signed rel32 fixup, including when the source used rel8. The [decoder and replay path](../crates/codegen/src/framed/replay.rs) verifies the emitted destination and field before classifying the edge as external. Source labels use the original instruction span. The link client must bind the original RVA to the intended destination within reach.
- Evidence. Each Independent.tails record includes original site and target RVAs, the generated jump offset, exit stack delta and half-open required byte intervals. The IR stops immediately before transfer. A matched boundary checks the machine state and memory effects up to that jump. Execution of the destination needs separate evidence. The [fixture](../tests/independent/tails.rs) relinks a bare jump and an offset-frame wrapper, verifies the replacement bytes, and exercises actual argument forwarding and Windows virtual unwinding.

## Leaf and scalar code generation

### Leaf selection and native checks

[scalar::recompile_leaf](../crates/codegen/src/scalar/leaf.rs) takes one decoded function graph and a declared argument count. It accepts a Win64 signature with up to four unsigned 64-bit arguments and one unsigned 64-bit return in RAX. The caller must establish the signature, position independence of constants and absence of extra live outputs. A successful compilation alone establishes none of those facts.

- Contiguous blocks must cover the entire range. Supported exits are local direct jumps, conditional branches and plain returns. The compiler rejects graph issues, exception handlers, chained frames, disallowed instructions and memory effects before optimization. Dead loads and potential divide faults cannot disappear behind a return-value slice.
- The compiler checks nonvolatile registers and direction flag preservation. Volatile registers and arithmetic flags are scratch under this signature. The original SSA retains the flag definitions. Selection follows branch conditions and each return value. Every live input to those computations must be a declared integer argument.
- The compiler optimizes the lifted function and selects the new body without original instruction slots. It combines eligible address arithmetic into LEA, uses 32-bit XOR for zero, allocates only volatile registers without spills and re-lifts the entire emitted stream. Address calculations stay within the original arithmetic width at the result.
- [Control flow](../crates/codegen/src/scalar/leaf_paths.rs) specializes each reachable acyclic path using simultaneous SSA edge arguments. A join can produce distinct return expressions for different incoming paths. Conditional moves in the return slice can also become branches. Conditions use declared input registers, supported subregister views and encodable immediates. Signed comparisons require matching sign and overflow expressions for the same subtraction. Boolean SETcc returns require proof that every higher bit of RAX is zero.
- Each generated comparison immediately precedes its consumer. The compiler selects a short or near forward branch from the actual length of the skipped arm. Both arms return. The decoder independently reconstructs the emitted blocks, validates destinations and re-lifts the graph. The allocation report for branches retains homes common to both arms. Separate arm selection can duplicate shared calculations and increase code size.
- The optimized graph may visit at most 32 blocks on one active path, with up to eight nested return selects. The compiler rejects remaining cycles and bounds the total to 128 expansion steps and 65,536 cumulative definitions. A rejected function receives no partial body.
- [The Windows integration test](../tests/leaf_recompile.rs) builds a [C DLL and caller](../tests/native/leaf.c) with GCC at O2. The test lifts all 24 declared exports from that DLL. The source build disables jump and label alignment to exercise complete ranges without padding gaps. It gives the linker the generated bodies in reverse order with fresh leaf unwind records. It checks every linked byte against the selected body and lifts the new ranges. The harness runs the same caller twice and compares return streams for 4,096 boundary tuples and 61,440 additional deterministic inputs per function. The linker rebuilds the DLL around these exports. No original PE is patched or relocated by this test.

Run `cargo test --release --locked --test leaf_recompile -- --nocapture` for the fixture.

### Scalar register allocation

[Scalar compilation](language.md#compile-a-scalar-formula) is a separate path from fixed-layout fixture validation. The [selector](../crates/codegen/src/scalar/select.rs) takes a verified, single-block SSA function and follows live dependencies of its RAX return. It never reads an image, original instruction patterns or register hints.

The only accepted non-result outputs are pass-through SSA flag placeholders required by the verifier. The scalar ABI observes only the returned integer. The generated instructions may change arithmetic flags. A caller requiring preserved arithmetic flags or additional outputs must use a different contract.

- Input values are fully defined. Up to four integer arguments use RCX, RDX, R8 and R9 in order. Only low bits are significant for a 32-bit argument. The compiler may overwrite volatile GPRs and arithmetic flags. It preserves DF, all nonvolatile registers and the caller's stack outside the ordinary return. Scalar bodies contain no calls, branches or fixups. By default they use no temporary memory or stack adjustment.
- Constants that fit an immediate use the instruction's sign-extension rules. Others get a register. A narrow view can reuse a register without writing it until a zero-extension consumer needs its high half cleared. A shift must have a known count below the operand width.
- The [allocator](../crates/codegen/src/scalar/allocate.rs) uses the seven volatile GPRs RAX, RCX, RDX and R8 through R11. It coalesces last uses, swaps commutative operands when useful and prefers RAX on the return path. In particular, a subtraction cannot destructively reuse the right operand when it must be read after a copy.
- When allocation fails, it retries with higher-demand subexpressions first. For at most 96 selected steps, a final bounded search works backwards from the return and visits up to 4,096 distinct sets of scheduled definitions. It schedules a value only after placing every consumer. The allocator rechecks the resulting order. The report records rescheduled and searched_states. The latter counts states in a successful bounded search. SpillRequired describes failure within these schedules and budgets. Another legal order might still exist.
- The [compiler](../crates/codegen/src/scalar/mod.rs) round-trips each instruction through the typed decoder. The CLI additionally checks re-lifted return values. The [native integration test](../tests/scalar.rs) links four fixed arithmetic bodies into a local test executable and compares them with [unsigned C++ calculations](../tests/native/scalar.cpp). It accepts no scripts or images from the command line.

### Spill limits

[Bounded spilling](language.md#allow-bounded-spills) applies to source compilation only. After the register-only schedules fail, the allocator pins the current inputs and saves the resident value whose next use is farthest away. A store saves the full parent register. A reload frees its slot for reuse. A separate check replays SSA identities through registers and slots, checks operand order and destructive updates, and requires the result to be resident with no occupied slots left.

A standalone formula reserves at most 32 eight-byte slots starting at adjusted RSP. The frame size includes padding to make it 8 modulo 16 when nonempty. One stack subtraction precedes the body and one matching addition precedes RET. A formula with no spills remains frameless. The [spill tests](../tests/spills.rs) include independent [C++ comparisons](../tests/native/spills.cpp) for a leaf and a program with multiple active frames. The fixed-layout image backend retains its strict no-spill contract.

## Local procedure rules

### Procedure compilation

The [program compiler](../crates/sdk/src/program/mod.rs) composes scalar expressions into branches, loop back edges and direct calls between source functions. The [language guide](language.md#compile-a-program) describes the supported syntax. The default output is a self-contained listing. Optional Windows x64 object export gives the entry function external linkage.

The [internal COFF writer](../src/object/coff.rs) preserves the checked bytes and describes each fixed allocation in .xdata. The .pdata records use section-relative addends and AMD64 ADDR32NB relocations. Specialized frameless leaves use local REL32 references to .rdata when a lookup table is needed.

The [Windows test](../tests/native/build.cpp) asks the OS to unwind both small and large checked allocations. The tuned object uses the GNU compiler’s own frames and unwind metadata. Neither mode installs a PE, emits source-level exception handlers or supports dynamic calls.

- The entry is the start offset of the final function, main. The layout pass fixes local transfers after all statement offsets in a function are known. It decodes each emitted instruction and requires equality with the typed selection, including the relative target.
- Named variables have distinct eight-byte slots in a fixed frame, in parameter and declaration order. A 32-bit argument is zero-extended before its initial store. The compiler allocates every expression before sizing the frame. Fixed arrays follow scalar slots. With optional spilling, the maximum spill area follows the entire local area. Each expression reuses that area without changing RSP. No temporary survives a statement boundary or call. A procedure that cannot allocate an expression fails.
- Arguments use RCX, RDX, R8 and R9. The return is in RAX. Each caller reserves 32 bytes at the bottom of its frame before the local slots. Entry RSP is 8 modulo 16. A nonempty frame is 8 modulo 16, so RSP is aligned at each call. The epilogue reverses the allocation before RET. A leaf with no slots needs no frame. No nonvolatile registers are allocated.
- The [checker](../crates/sdk/src/program/verify.rs) decodes complete function ranges, splits blocks at statement and transfer boundaries, and validates all local targets. The module lifter binds only declared entries and rejects incomplete exits. The IR interpreter checks shadow space, stack alignment and saved return addresses in a 4 KiB guest stack. It has no host memory access through guest addresses.
- The [native test](../tests/program.rs) compares fixed nested calls and optimized loop calculations with an [independent C++ reference](../tests/native/program.cpp). The CLI does not offer a path for native execution.

### Local array layout and checks

Each array occupies a distinct eight-byte-aligned interval. The element stride is four for u32 and eight for u64. A 32-bit load writes EAX and clears the high half of RAX. The combined area for scalar slots and arrays is bounded at 512 bytes per procedure. Call shadow space and optional spills are separate.

A constant index selects a checked displacement. A dynamic access compares the full unsigned index in R10 with the length before scaling. The in-range branch skips a UD2 marker and reaches the indexed MOV. The re-lifter treats UD2 as a terminal trap finding. The [checker](../crates/sdk/src/program/verify.rs) checks the decoded guard, target, addressing mode and element width. It rejects another incoming transfer to that access or to the jump or marker inside the guard.

The optimizer retains array transfers and tracks the address register as an input, including on stores. Array reads enter scalar computations through explicit definitions. The source evaluator supplies independent bounds-check counts and the final initialized elements of the entry frame. The [array tests](../tests/arrays.rs) also exercise invalid inputs directly through the re-lifted IR and compare fixed, in-range programs with [unsigned C++ calculations](../tests/native/arrays.cpp).

### Whole-function optimization

The [optimizer](../crates/sdk/src/program/optimize.rs) runs only on closed source procedures. Its assumptions about private slots, instructions and flags depend on the source emitter. They do not extend to arbitrary lifted binaries.

1. Propagate known constants and available expressions to a fixed point over statement edges. Require agreement on every incoming edge, including loop back edges. Match the complete typed expression and slot identities. Writing any dependency invalidates the match. Local calls cannot access a caller's slots through pointers.
2. Track which registers hold each named slot across the emitted control flow. Intersect register facts at joins and discard them across calls. A write to a 32-bit register invalidates its parent's previous value. Replace an eligible load with a register move or omit it if the destination already holds that value.
3. Propagate demand backwards from returns, control transfers, calls, stack adjustments and spill transfers. Keep all final entry-frame slots observable. Callee slots are private. Every conditional branch consumes an adjacent comparison, so unused arithmetic flags do not require preserving a dead calculation. Keep a statement boundary where merging it with its successor would confuse visit counts.
4. Recompute statement offsets and relative displacements. Check the final stream through decoding, lifting and comparison to the original program. Tests cover both successful reuse and invalidation at joins, loops and calls.

The `--optimize` mode preserves frame layout and branch structure. It can reuse an existing computation from before a loop. It does not move speculative work onto a zero-trip path.

### Bounded call specialization

The [source specializer](../crates/lang/src/program/inline.rs) builds a typed expression graph for one direct call and its nested callees. It substitutes constants known at the call site, tracks assignments in private scalar environments and evaluates only proven control decisions. Arithmetic uses the existing width and wrap rules. Unknown control flow, array access or an exceeded budget cancels the entire expansion. The caller retains the ordinary call.

One expansion allows at most 64 statement visits, eight loop back edges across all nested calls, 256 term construction attempts, expression depth 64 and 48 live result terms. The [program compiler](../crates/sdk/src/program/inline.rs) retries across up to four rounds per procedure so that a constant return can resolve another site.

If strict register allocation fails after specialization, it retries that procedure with the original calls. Ordinary spill policy and frame checks still apply. Shadow space is reserved only for remaining calls.

The [checker](../crates/sdk/src/program/verify.rs) reconstructs each recorded expansion from the original source and checks the actual emitted call targets. For every physical visit to an inlined statement it adds the expansion's complete nested visit trace once. Physical and reconstructed visits together must match every original statement count, call count and branch count. Array guards remain separate. The [native tests](../tests/inline.rs) compare fixed call-free entry bodies with [C++ reference arithmetic](../tests/native/inline.cpp).

## Where the contract applies

Start with the [operation](#operation-contract) or [exit](#exits-and-live-state) where verification stopped.

The inputs are [typed IR](../crates/ir/src/ir.rs) and a verified entry with its bounded, separately numbered callees. RVAs are relative to the identified image. A location is a 64-bit GPR, one of CF/PF/AF/ZF/SF/OF/DF, an image or segment base, or a 64-bit lane of a vector register. Parameters at each block are simultaneous assignments. Preserve distinct incoming values through cycles, including backedges. Check all operand types, exit bindings and source RVAs before accepting the function.

A complete lift accounts for every analyzed path, which can include a trap. A partial lift contains at least one unknown transfer, unsupported float or unsupported memory loop in the expanded tree. Neither status proves that execution reaches a specific site. Discovery failures, missing file bytes, unrecognized encodings and verification failures remain separate errors. Only lifted entries enter pressure statistics.

## Operation contract

These rules define what a future x64 implementation must preserve. Widths are 1, 8, 16, 32 or 64 bits. Truncate to the declared result width. Flags are independent SSA bits. Preserve their known masks and keep hardware flags from silently replacing explicit SSA results. Check feature prerequisites against the intended target. The [Intel instruction reference, volume 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html) describes the machine operations.

### Values and bit fields

Constant supplies a bit pattern masked to the declared width. It can be an immediate or a materialized value. Undefined carries an unknown mask. Never let a guessed bit decide a transfer, address or external effect. Reject the operation if the backend cannot represent which bits are known.

Extract shifts and masks the field at the given low-bit offset. It preserves the field's known bits. Insert clears just that field in the base value and merges the shifted replacement. Extend fills the new bits with zeros or copies of the sign bit. A 32-bit x64 register write also clears its upper half.

Not complements a value at its declared width. On one bit it inverts a predicate. Parity returns one bit for even parity in the low byte and leaves unrelated live flags intact.

### Binary arithmetic

Add and Sub wrap at the result width. Mul keeps the low half of the product. Explicit carry and overflow expressions determine the flags. UMulHigh and SMulHigh return the high half of an unsigned or signed double-width product. Account for the registers that multiplication implicitly overwrites.

Shl, LShr and AShr use the IR count. A count at least as large as the width gives zero or sign fill. The lifter already accounts for instruction-specific masks. Applying the native mask again can change the answer.

And, Or and Xor preserve the IR's width and known bits. Eq tests equality and Ult tests unsigned less-than. Materialize the one-bit result when needed.

Select chooses between two values that have already been evaluated. Keep the earlier effects of both definitions. If the condition is unknown, only bits known to agree in both values survive.

### Counting and division

Count implements LeadingZeros, TrailingZeros and Ones at the source width. Use LZCNT, TZCNT and POPCNT respectively when available or an equivalent implementation. On zero input the first two return the width and Ones returns zero.

Divide joins the high and low halves before computing the quotient or remainder. Signed division truncates toward zero. Guard against a zero divisor and quotient overflow before machine division. Both results are unknown on either error. Reject code that cannot preserve that behavior.

### Reads, writes and ordering

Load reads at the original point with the declared width, address, alignment, byte order and access checks. Even a forwarded value retains its observable load.

Store uses the address evaluated before the write. It writes exactly the source width in order and yields the stored bits. Keep all visibility checks.

Prefetch keeps the original [T0 or T1 hint](#cache-prefetch-hints) and effective address. LFence keeps the load fence at its original position. Neither effect token needs a data register.

For ProgramVisible, preserve program and snapshot accesses in their original order. For VectorStart, check the entire 16-byte span and its alignment before either 64-bit part. For Atomic, keep the matched load and store at one RVA indivisible. The permitted tags are Xchg, Xadd, Cmpxchg, Add, Sub, And, Or, Xor, Inc and Dec.

Require the corresponding atomic memory semantics, including implicit atomicity for memory XCHG. Reject a pair that cannot be represented faithfully. The current interpreter checks only single-threaded effects. Aliasing proofs, unused results and register pressure never authorize deleting a reachable load, reordering effects or forwarding across an atomic operation or unknown call.

## Exits and live state

### Local control flow

Jump keeps every target argument live and assigns the parameters in parallel before transferring control. DirectJump also needs the image base and proof of a local target. Reject a layout that differs from the recorded preferred layout.

Branch keeps the predicate and both sets of successor arguments live. Once the predicate is known, apply only the selected edge's parallel assignments.

### Calls and returns

Call needs the callee parameters, RCX, RDX, R8, R9, RSP and ImageBase as well as any values needed across the call. Honor the recorded target and any preferred-base constraint. The callee has its own frame. Only a normal return supplies fresh outputs to the continuation. A stop retains the active stack.

Return observes all output bindings immediately before the transfer. These include RAX, seven flags and the union of written locations. Restore the caller's nonvolatile state and stack as the ABI requires. The saved return slot must agree with the continuation.

### Stops

UnknownTarget preserves all 90 input locations, the target expression, any predicate and the local arm's arguments. Stop before an unverified transfer. A known false condition takes the local edge or its separate gap marker. A recorded call continuation cannot run after a stop.

Finding also keeps all 90 inputs. Record the site, kind and mnemonic plus any interrupt vector or RCX count. Stop before the instruction. Trap completes the path. UnsupportedFloat and UnsupportedMemoryLoop leave a partial result. Never assume fallthrough, invent a result, dispatch an exception or execute REP iterations.

A future native harness must reserve a distinct stop boundary. Use a harness-recognized marker with a side table keyed by marker RVA. It must capture the pre-transfer state without altering guest flags, registers, stack, memory or prior writes.

The harness records known masks, entry stack, site RVA, transfer or finding kind, any target expression, optional continuation and the saved state, then returns control outside the guest. The marker is never an ordinary guest return. Keep the guest's active return slots intact. Fail the function if a reliable state-preserving boundary is unavailable.

Unknown transfers distinguish IndirectCall, IndirectJump, InferredEntry, CrossRange, DepthLimit and Gap. An import annotation describes a declared slot. No slot read, runtime target lookup, speculative jump or inferred call is permitted. INT, INT3 and UD2 produce Trap markers.

The interpreter records the INT vector without executing the interrupt. FLD, FNINIT, CVTDQ2PD, SUBSD, DIVSD, MULSD and ADDSD mean “float, unsupported by integer IR”. REP STOS and MOVS retain their RCX expression and input DF, RSI and RDI. No memory access is inferred from a stop.

## ABI and failure policy

Use the [Windows x64 calling convention](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention?view=msvc-170). Integer and pointer arguments in positions one through four use RCX, RDX, R8 and R9. Other arguments use their ABI stack positions. The caller reserves 32 bytes of home space even for a callee using fewer registers. RSP is aligned to 16 bytes immediately before a call.

The call stores the return address at caller RSP minus eight. Require the correct return address and a balanced stack. Model the integer result in RAX. Do not infer a prototype from the argument registers. Reject unsupported signatures, including floating-point calls that require semantics outside this IR.

Treat RAX, RCX, RDX, R8–R11, status flags, XMM0–5 and all upper YMM halves as volatile across calls. Preserve RBX, RBP, RSI, RDI, R12–R15, RSP and the low 128 bits of XMM6–15. Require DF clear at ordinary ABI boundaries. Preserve independent SSA observations even when the ABI permits a clobber. See Microsoft's [register usage and conventions](https://learn.microsoft.com/en-us/cpp/build/x64-software-conventions?view=msvc-170) and [caller/callee register rules](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention?view=msvc-170).

No spill means no additional temporary store, reload, push, pop, scratch slot or borrowing of an argument home, caller stack, snapshot or program byte to make values fit. Original memory operations, required return slots, shadow space and ABI-mandated nonvolatile saves and restores retain their own purposes.

If constraints, fixed operands, edge copies or call preservation cannot be satisfied within the register budget, fail the whole function and identify the site and resource. Discard any partial result. A pressure candidate still needs all semantic, ABI, metadata and placement checks.

## Pressure inventory

`volcanica backend-contract <image> --entry <hex-rva-or-export>` always emits JSON with schema volcanica.backend.x64.v1. The root identifies the image digest, entry name, budget, partial status, frontiers, IR findings and function. Each frame includes its entry RVA, blocks, calls, per-resource peaks and spill flags. When present, the callees map uses the call-site RVA as its key. The caller's peak excludes the callee's private frame. The inventory counts each selected entry once, including partial lifts.

The [measurement](../crates/ir/src/pressure.rs) uses verified, as-lifted SSA before folding or scheduling. It shares the optimizer's demand analysis through phi arguments, loops and memory effects. Sweep backwards from demanded edge arguments and exit uses. Union alternatives at branches, remove each definition and add its operands. Count a repeated ID once. A store proof on a forwarded load is metadata. Each peak is a maximum over simultaneous live sets, so the maxima for different resources may occur at different points.

### Register demand

The peak_live_values count includes every live SSA ID. Descriptors, flags, constants and individual vector lanes all count. A full stop can observe 90 values.

The peak_gpr budget is 14. RSP and RBP stay reserved even in a frameless comparison. Block and call-result homes for those registers, ImageBase, FSBase and GSBase cost no extra register. Incoming flags use flag state.

Each computed scalar costs one register, including a flag, address or lane value. Constants, unknown literals and fence tokens need no resident register.

The peak_xmm budget is 16 vector indices. Incoming lanes and call results with the same YMM index share one index. Across a call each live 128-bit half needs its own preserved slot, so demand can exceed 16.

### Values that cross a call

For each entry in calls, start at the continuation and remove fresh results. Count what survives and then add the caller inputs to get the set before the call. A callee that never returns has no survivors.

Report exposed volatile parameter homes and the values that survive. Count the excess above seven preserved general-purpose registers and ten preserved XMM slots. Any flag that survives must be materialized.

The would_spill_14_gpr and would_spill_xmm flags report when the peak exceeds its budget or a call exceeds the preserved capacity. Either sets would_require_spill. The opposite result sets no_spill_candidate.

These are estimates. Scalarizing computed lanes and flags can overstate demand. Rematerialization, fixed context homes, grouping lanes, ignoring temporary copy space and omitting instruction-specific constraints can understate it. The structural graph can include unexecuted continuations. The inventory itself performs no placement. The separate checkpoint measures actual assignments. A candidate with a partial lift still has a semantic boundary.

## Identity lowering checkpoint

### Selection and placement choices

* The input is verified, as-lifted SSA. Each instruction RVA provides an operand-shape hint. The [selector](../crates/codegen/src/select.rs) instantiates the corresponding typed pattern with fresh IDs, binds the actual inputs and checks all output definitions in order. Widths, flags, masks, address computations, memory effects and atomic tags must match. It checks the resulting register state against the exits and edge arguments. A changed or unrecognized group fails. This approach relies on lift provenance and does not accept arbitrary optimized DAGs.
* A single x64 operation can implement several SSA nodes. An implicit shift, multiply, divide, scan, bit test, extension, conditional move or compare consumes its matching expression tree. Internal nodes require no temporary homes. Preserve the original addressing mode and operand constraints. The encoder constructs bytes from typed operations and has no source-byte fallback.
* The [allocator](../crates/codegen/src/allocate.rs) walks backwards from exit and parallel edge requirements. It assigns live values to constrained architectural homes, checks collisions and coalesces compatible copies. It reserves RSP and RBP and groups lanes by physical vector index. Explicit uses of RBP in the source remain fixed. The two bank limits are 14 and 16. A conflicting home or an over-budget live set fails the function. No temporary stack slot, register-save sequence or fallback allocator is available.
* Discard NOPs, dead register-only copies and proven identity copies. A self-copy through a 32-bit register stays unless its upper half is already zero. Coalesce adjacent copies into a final destination when the temporary dies. Fold an EAX load and CDQE into MOVSXD, fold a copied accumulator and load into a commutative memory ADD when the read stays ordered, and reuse logical AND flags for an immediately following identical TEST. Elide jumps to the next block. A zero-pop RET uses the plain one-byte encoding. Never eliminate a memory read.
* Direct calls retain the original frame, stack arguments and shadow space. Check the source and selected stack adjustments in sequence, propagate signed RSP deltas through joins and loops, and require each return to balance against any inherited frame. Existing zero-offset unwind operations or a verified parent chain can describe a frame already established on entry to a split range. A call requires at least 32 bytes and 16-byte alignment after accounting for this inherited frame. Unsupported stack updates and inconsistent parents fail closed.
* The fresh result map of an identity-lifted linked callee includes every location written on its modeled paths. A live volatile home outside this set is valid only for that specific callee. Record those dependencies by source call site in call_preserves. A future binding must preserve them and must honor requires_callee_stops for any partial callee. A generic ABI-compatible replacement is insufficient. Each root is compiled separately. A direct-call fixup never grants permission to compile a skipped callee.
* Both eligible DIV shapes use an unsigned dividend with EDX cleared immediately before division. That proves the quotient fits for a nonzero divisor. For a 32-bit divisor also prove the upper half of RCX clear. Use JRCXZ to a separate INT3 marker off the fallthrough path. Its descriptor gives the operand width and resume offset. The harness must supply unknown quotient, remainder and arithmetic-flag masks and must refuse a concrete use it cannot model. Reject other unproved divide shapes or an unreachable short guard. See the [conditional branch](https://www.felixcloutier.com/x86/jcc) and [division](https://www.felixcloutier.com/x86/div) instruction references. Both added instructions count toward parity.

### Bytes, references and harness boundaries

[Layout](../crates/codegen/src/layout.rs) starts local jumps short and widens out-of-range edges until stable. It rebases RIP-relative data and branch displacements against the end of the selected instruction. Every PC-relative field has a byte offset, signed bit width, end offset and target. Targets distinguish local block, image RVA, declared import slot, external symbol with addend and divide guard. An unresolved symbol can carry a placeholder field. This metadata does not apply PE relocations or read import slots.

The [encoder](../crates/x64/src/encode.rs) builds prefixes, REX, opcode, ModR/M, SIB, displacement and immediates. Decode the entire result at its provisional base. Require typed equality including all operands, lengths and relative targets, then require byte-identical re-encoding and exact stream consumption. Reject any mismatch or a larger instruction count. The instruction table associates each output offset with its contributing RVAs.

An unverified transfer becomes an INT3 with a Frontier descriptor. A guest INT, INT3 or UD2 retains its own opcode and a separate Trap descriptor. A final NOP at a range boundary can be replaced with the frontier marker.

If a range falls through immediately after a real effect, preserve that effect and use an EndOfFragment marker at the exclusive end PC. This marker has no opcode. The future harness must stop before fetching at that PC. The check_end_boundary function rejects an absent or incorrect binding. The bytes alone cannot enforce that stop. The checkpoint validates the metadata and byte stream only. It does not test a native harness.

## Frame and unwind contract

Allow a true leaf with unchanged stack and nonvolatile state, or one fixed, unwindable frame. Save nonvolatile GPRs before reuse, allocate the fixed frame with one stack adjustment, save any required nonvolatile XMM values in aligned frame locations and optionally establish RBP at an encodable fixed offset.

Reject dynamic realignment, probing requirements outside the supported shape and unrepresentable frames. Restore saved vectors before the epilogue. Restore RSP by a fixed addition or the permitted frame-pointer-relative LEA, pop saved GPRs in reverse order and return. Allow no interleaved work in that epilogue. Follow the [Windows x64 prolog and epilog restrictions](https://learn.microsoft.com/en-us/cpp/build/prolog-and-epilog?view=msvc-170).

For every emitted frame requiring unwind metadata, regenerate aligned UNWIND_INFO from the final layout, including prologue length, operation end offsets, save locations, stack size and frame-register information. Publish sorted, nonoverlapping, image-relative RUNTIME_FUNCTION ranges in .pdata pointing at the corresponding unwind data in .xdata.

Validate recovery at each prologue step, in the body and through every epilogue. Preserve existing exception ranges and handler relationships. Reject a change that would move a protected scope, invalidate chained records or require rewriting language-specific metadata. See [x64 exception handling](https://learn.microsoft.com/en-us/cpp/build/exception-handling-x64?view=msvc-170).

## Debug map and provenance

The fixture sidecar schema is volcanica.backend.debug.x64.v1. It binds a native address to one or more original definitions. All ranges are half-open. All RVAs and byte offsets are unsigned 32-bit integers.

Check source_sha256 and native_sha256 against the original and emitted images. Reject the map if either digest differs.

Look up the address in ranges. Each record runs from native_begin_rva up to but excluding native_end_rva. The records are sorted and disjoint. The role distinguishes a body, edge, call, prologue, epilogue or stop.

Each item in origins gives function_rva, source_rva and the offset between them. The call_site_path identifies the SSA frame and value_ids identifies the definitions.

Definitions that lost their last native span appear in elided with a reason. Keep their source RVAs and original IDs through renumbering, folding and dead-code elimination.

Subtract the loaded native image base from the PC, check the image identity and locate the containing range. Return each original function and byte offset. Never attribute a gap to a neighbor. Fused operations retain all contributors. Synthetic edges, stops and frame code use the owning exit or entry and an explicit role. Require complete span coverage and valid source ownership before publishing any map.

## Identity backend exclusions

The identity backend targets Windows x64. It does not regenerate CET or Control Flow Guard metadata or rewrite exception scopes. An unsupported metadata change stops compilation.

## Automatic memory equivalence in indexed independent compilation

A compiler can sometimes show that two versions read the same bytes in the same order even when it cannot determine their values. That proof depends on both versions starting with the same memory.

CallerIndex::compile_with_boundaries first attempts the existing initialization
and incoming-argument checks. If a complete analysis leaves unresolved fixed
stack reads, the compiler automatically retries with a lockstep instruction
schedule. There is no extra command-line option. The lower-level routines
that certify definite initialization, explicit callback proofs and closed
module compilation retain their original guarantees. Where a supplied
callback contract already establishes initialization, the corpus survey
keeps that separate evidence in preference to a paired-state result.

### Selection and partial coverage

RangeCompiler::compile_traced keeps successful whole-range products stable.
A failed layout can request fresh entry and stable partition proofs. These
must have independently verified secondary roots and no open dispatch
tables or terminal resumptions. A failed stack proof can request a fresh
memory analysis. Only the original access sequence plus one consistent
set of inferred writes can discharge the outstanding reads. This retry
cannot introduce conditional reads or unbound tail obligations.

The per-image read-only cache walks at most 32 distinct callees and 2,048
instructions per query. It follows verified direct calls and joins register
uses and overwrites. Missing targets, unsupported effects and budget exhaustion
supply no proof. A read-only result still requires an independent stack
footprint and exact spill evidence. It gives no new initialized bytes.

The compile_partial function uses the reachable graph and requires verified independent
SSA. It emits complete basic blocks at their original addresses, with the
original edges, fixed registers and byte-identical instruction encodings.
It cannot produce a relocatable function, infer a calling convention or
certify the surrounding frame. A failed SSA lift yields no partial credit.
The survey only requests these blocks after whole-range failure.

Use `--blockers --partial-ledger <path>` with the ssa_scale example.
The failure ranking assigns each rejected range to one reason. Attempt
totals overlap because several strategies can reject the same range.
Source-pinned bytes are a subset of rejected bytes and never increase
ordinary or conditional coverage.

### Whole-range composition at the source address

Use `--blockers --composition-ledger <path>` with ssa_scale to check
rejected ranges separately. StablePlacement::compose requires the
original PE and preferred base. It selects every block again using one
verified SSA graph and checks a gapless partition of one runtime range.
It compares the assembled bytes with both the source and fixed-layout
emission, which checks the physical prologue against the unwind record.

The verifier follows local successors from entry. It requires agreement
on stack depth at joins and back edges, a valid frame at each call, a
matching SSA continuation, and balanced returns with recognized epilogues.
Calls retain their original effects and targets. Unresolved transfers,
disconnected blocks, chained frames and handlers are excluded.

The volcanica.composition.x64.v1 ledger records each attempted interval
and either a failure reason or the source digest and block, instruction
and call counts. A successful ComposedBody exposes immutable SSA and
bytes for inspection. It provides no proof of initialized memory or
caller contracts and grants no permission to move or edit the code.
Count these bytes only within rejected ranges.

### Independent relocation check

RangeCompiler::verify_relocation_slots audits a fixed-slot fragment at
the source RVA plus the image size rounded up to 64 KiB. The image stays
mapped. The verifier decodes the result at its new PCs. It checks local
branch targets against the translated SSA leaders and verifies that each
call keeps its original target and returns to the translated continuation.

Indirect operands must keep their original addressing semantics. No
runtime target is inferred. RIP data references retain their image
addresses. Only the corresponding displacement bytes may change. The
runtime row must cover the translated interval with the original unwind RVA.

This check covers slots and runtime ownership only. It assumes the paired
environment described above, including corresponding return PCs at calls.
It does not certify an arbitrary linker placement, external callers, pointer
validity, stack initialization or the fragment's external reference list.
A self-reference through RIP, an intra-range call or an unresolved transfer
outside the allowed call boundaries prevents this proof.

After earlier compilation paths fail, the relocation retry runs the
independent check and replays the fixed memory, caller and alias proofs.
A call through an RSP-relative local must read eight definitely written
bytes before the implicit push. Stack arguments require a caller contract.

RBP as an indirect base requires a
non-frame register and proof that the base cannot be stack-derived.
The original call remains in the SSA and emitted code. Ordinary acceptance
requires a fresh definite replay. Paired obligations remain conditional.
A trace beginning with `relocation obligations` records a successful slot
check followed by a failed obligation and contributes zero coverage.

### Fixed-layout retry

After existing layout choices fail on a memory obligation, the range
compiler can retry an exact fixed layout. The retry requires a closed graph
without a handler, open table, tail transfer, retained instruction or
terminal resumption. It shares byte-interval checks with independent
compilation. Home reads must lie wholly within entry RSP + [8, 40) and
avoid all saved registers. Caller storage requires independent evidence.

When compact compilation reports an unresolved stack read, the fixed
layout may recover a definite write through a stack alias. If the paired
retry produces no paired reads, rerun fixed verification on the same
emitted fragment with fresh transfer evidence and ordinary caller checks.

Require the diagnostic site and every outstanding compact read to appear
as actual read events before adding recovered writes. The fixed dataflow
must establish every read on all incoming paths. Only a result with no
paired local or callee reads, no retained instructions and no unresolved
tail obligations counts as ordinary. Paired results still exclude all tails.

Graph closure and memory effects are checked separately. A terminal INT3
requires a verified trap exit, no outgoing edge, the original one-byte
encoding at its mapped offset and the fixed breakpoint boundary proof.
Execution stops there. No debugger resumption is assumed.

A supported
locked read-modify-write in the outer frame must pass fixed selection and
the atomic alias and ordering checks. The callee walk retains its original
restrictions on locked instructions. A failed retry reports its own blocker
alongside the original rejection.

Every caller must provide the full argument storage extent. A missing byte
can leave the required input mask only when an explicit read covers it and
the read stays in the paired trace. Borrowed arguments, indexed accesses,
stack probes and tail calls cannot use this mask reduction.

Each populated pair in PairedCallRead.path gives the call site and target
RVA of one of up to four additional direct calls. Verification checks the
original callee frames, targets, leaf comparison or locally dead load, and
the relocated outer call. The callee chain must remain unchanged. These
certificates supply no initialization facts. Count both paired_reads
and paired_call_reads as conditional coverage.

### Guarantee and assumptions

This is conditional equivalence of two fragments under a common execution
environment. It does not establish that a program initialized the input bytes
or that reading them is safe. Compare states having identical registers,
flags, memory contents and access permissions, including every byte of stack
backing storage that will be accessed. An unknown byte is one shared arbitrary
value in both executions. It is neither zero nor a fresh value on every load.

The [checker](../crates/codegen/src/framed/equivalence.rs) compares corresponding
blocks after encoding, decoding, validating transfers and re-lifting the output.
Every non-padding instruction must have the same source site, opcode, modifier,
operand views, addressing expression and flow. A branch displacement may
change to reach the corresponding leader, and RIP-relative addressing must
still reference the same image RVA.

A direct jump to the next block may be
elided when fallthrough reaches the paired successor. NOPs have no data effect.
The retry retains register assignments and skips dead-move elimination and
copy coalescing. All normal no-spill, frame, restore, unwind-shape, stack bounds,
call binding, stack argument and CFG checks still apply.

Inductively, the same operation on equal states reads the same bytes or
encounters the same modeled data fault. A write updates the same bytes in both
states. This covers repeated, overlapping and partial accesses without an
alias-disjointness assumption. Matching edges reestablish the relation on
entry to the next block, including loop backedges. No sampled input or bounded
loop unroll supplies this argument.

The guarantee stops at external transfers. Continuation equivalence assumes
a corresponding normal return with paired state, including clobbers, stack
contents and side effects. Code addresses and return PCs are compared through
the validated block and call mapping. It excludes observation of raw code
layout or return-address bytes, self-modification, asynchronous interference,
timing and unpaired external or nondeterministic effects.

Relocated switch
table contents, inherited frames and incomplete stack traversals are excluded
from this retry. Final linking and loader or OS unwind behavior require separate
validation. Do not reuse this result to fold a load or justify a different
frame layout.

### Evidence

A successful retry has Independent.memory_equivalence, separate from
read_proof. The survey serializes the original incomplete initialization
result under memory_equivalence.initialization with the still-unresolved
read sites, alongside a source RVA to generated offset map in reads.
The analysis traversal itself must have completed. Report these fragments
separately from initialized ones. They are eligible for independent compilation
only under the assumptions above.

### Inferred leaves and shared tail destinations

An inferred local leaf needs an exact discovery range, no covering runtime
record, a returning path and a closed local graph. Every instruction must
pass the frame-preservation checks. Its empty frame adds no unwind record.
A tail destination can have further successors. A successful footprint
proof is reusable within the same image index and charges the original
traversal budget. An indirect slot remains a linkage obligation. Fixed
layout rejects obligations it cannot represent.

For indexed stack MOVs in a tail destination, the compiler bounds the
index on every incoming path. It accepts unsigned comparison guards,
including a validated one-based index, and checks scale and access width
against the private allocation below the first XMM save. Exhausting the
search budget leaves the access unproved. A private footprint alone
establishes neither initialization nor the value of a read.

Split stack allocations require a recognized stack probe and a matching
unwind description. MOVAPD saves and restores use the same register and
slot checks as other aligned XMM transfers.

The legacy SIMD path supports CVTTPS2DQ, HADDPS, HADDPD, CVTPS2PD,
PACKSSDW, MOVHPD, MOVLPD, PMINUB and PSLLDQ. Floating point operations
retain the existing masked-exception assumptions and do not model MXCSR
status flags.

RCPSS, RSQRTSS, RCPPS and RSQRTPS use single-precision estimate
operations. Scalar forms preserve the destination's upper 96 bits.
Replay uses the host x64 SSE implementation through safe_arch.
The low bits can vary across processors. The compiler retains the
instruction instead of substituting a division or square root.

### External landing evidence in SSA

Fixed-slot indirect calls and jumps may retain REX.W together with
extension bits for the register, base or index. The emitter checks the
complete source encoding and the decoded result. No runtime target
is inferred from the prefix.

Only after ordinary layout fails on an external landing may the fixed
SSA retry retain a direct destination without a COFF symbol. It records
the original transfer site, destination, first instruction length,
preceding INT3 span and any corroborating edge in
FixedBody.landing_evidence. The 16-byte aligned destination must decode
in file-backed executable bytes outside known owners.

Padding alone
shorter than the maximum x64 instruction length needs either a preceding
runtime boundary, an independently anchored terminating predecessor,
or a direct edge from another recorded range. An INT3 that belongs to
the previous recorded range is excluded from the padding run.

A
destination can also begin at the exact end of an independent recorded
range with unwind data, or after up to 15 bytes of NOPs decoded forward
from a verified endpoint. For a short INT3 run following UD1 or UD2,
the fallback checks every potential instruction start in the preceding
15 bytes.

Every decoded suffix before the INT3 run must end strictly
before the destination. An incomplete decode fails the check. The new
evidence does not authorize overwriting any trap or padding byte.
Conflicting ownership, references and loader fields remain barriers.

At a four-byte aligned destination without 16-byte alignment, the
compiler requires both INT3 padding and a transfer from another owner.
Two owners calling the same verified direct jump stub can supply this
evidence for its unique endpoint. The check follows at most eight
non-overlapping rel32 jumps. The emitted call still names the original
stub. This evidence establishes neither callee effects nor a global
function entry.

For a switch spanning chained unwind ranges, case edges carry the
dispatcher's frame state. They do not create fresh function entries.
After adding edges the compiler repeats the walk and checks the old
instruction starts, resume points, bounds and targets. Interleaved
operations must leave the dispatch slice isolated. Inline relocation
uses the exact base producer identified by the proof.

### Inline image-relative switches

An unsigned image RVA table requires a RIP-relative LEA that computes
the original image base, a zero-extending indexed dword load, a matching
64-bit ADD and a register jump. An unsigned guard may compare a stack
dword when the successor reloads the same bytes immediately. A second
incoming edge or a different slot invalidates this proof.

For a two-stage switch, the byte map immediately follows the dwords.
The guard bounds the byte map. Every byte must select an existing dword,
and every dword must be used. All destinations must be decoded local
blocks outside the table. Moving the range preserves the image base,
adjusts each indexed disp32, and adds the placement delta to every case
RVA. The byte map and all other gap bytes remain identical. The emitter
records image_table and image_case references.

An otherwise unvisited sequence of direct rel32 jumps after a jump
can supply separate roots when a switch is proved. Each jump must lead
to an established local block, with no overlap with a table. The roots
receive no assumed fallthrough state. Stack probes behind direct stubs
still require a complete recognized helper and the original continuation.

The fixed-layout fallback has an image-local index of direct transfers
from independently bounded, read-only switch cases. Its construction
does not consult landing proofs. A second traversal must preserve the
original instruction boundaries and re-establish each bound after all
case leaders are added.

A source cannot corroborate its own destination.
An independently discovered predecessor must end with a decoded
terminator exactly at the padding boundary. A successful retry keeps the original target
in the mapped image and provides no evidence of its effects. The standalone
structural survey retains its prior eligibility rules.

### Memory provenance in fixed SSA

A frame index loaded through an image pointer or a stack spill can use
an incoming value only if every direct predecessor establishes the same
numeric result. The backward walk stops at unknown effects, conflicting
writes, partial overlaps and unverified entries. It has an eight-edge
depth bound and a shared work budget. Taken unsigned guards can narrow
the bound, with the largest incoming bound applied at a join.

For an atomic operation whose destination may alias a residual read,
track every affected byte through the SSA successors. Joins take the
union, including backedges. A definite write can remove just the bytes
it replaces. Partial writes leave the rest open. Unknown calls, variable
stores and read-modify-write operations cannot establish an overwrite.
Any affected byte still present at a residual read blocks compilation.
The proof retains the atomic operation and the paired-read obligation.

For a fixed frame, the verifier first tries the existing initialization
and alias proofs. If those fail, it can replay unconditional stores from
a completed output summary in instruction order. Multiple intervals at
one instruction must all be write-only. A conditional output cannot clear
a barrier merely because a later branch establishes that the call succeeded.

For an ordinary single range with matching unwind depth, the verifier can
also use the register origins computed for joined frames. It credits a
store through a register only at an exact private offset shared by all
incoming paths. It checks the resulting reads again and retains the source
RVA and byte range of each store. A loop with a varying address, a partial
overwrite with a remaining gap, or a read-modify-write cannot supply the
missing bytes.

### Unified failure survey

The optional `ssa_scale --failures FILE` writes one
volcanica.failure.v1 JSON object per blocked range. The entry and
exclusive end are image RVAs. The attempts list retains the actual
compiler path and any pending tail evidence.

The probes field records
every decode issue, unvisited span, exception descriptor and failed
instruction pattern in the independently surveyed graph. A null probe
with a graph error means these checks were unavailable. Instruction
patterns use independent lowering with fresh inputs. They do not certify
whole-block selection, stack safety, reachability or equivalence.

Each range contributes its length once to the group totals. Source bytes
contribute to compilation coverage only after all applicable gates pass.

### Dispatch-only context handlers

Fixed-slot exception SSA also accepts a verified Win64 context forwarder.
This profile requires an unchained dispatch-only owner, a separate
recorded handler, exact control flow, matching cookie references and a
call through the declared Guard CF dispatch slot. The 56-byte frame uses
an inline cookie comparison.

The 72-byte frame must push RSI and allocate
64 bytes at the recorded unwind offsets. It keeps the callback result in
ESI across an out-of-line cookie check. Both its null and callback paths
must reach the same check, which must read the original cookie slot and
have a verified failure transfer.

The optional callback and cookie each occupy a complete mapped data
slot. A zero-filled slot carries no evidence about its runtime value.
This handler passes the exception record and context to an opaque
callback and does not read a language-specific scope table.

All original
handler, metadata and data references remain dependencies. Keep the
frame, all instruction offsets, incoming state and byte-level relocation
checks. Never infer a local cleanup entry or resolve a runtime callback
from this evidence. Ordinary structural discovery remains independent.

### Packed instruction selection

The independent XMM path snapshots both halves before updating a
destination. Saturating byte and word arithmetic uses widened signed
comparisons. Register-count shifts consume the complete low qword and
saturate the count at the element width. Memory sources for widening
moves read only the encoded source width.

Full vector operands retain
their memory effects even when an immediate selects no elements.
Rounded conversions use the existing oracle model of default MXCSR,
nearest-even rounding and masked exceptions. VEX and EVEX forms require
separate upper-lane and encoding proofs.

VEX scalar double arithmetic copies the high qword from the first source.
FMA3 retains the original destination's high qword and rounds the fused result once.
VCOMISD uses the signaling comparison. These forms keep the default MXCSR
assumptions above. A fixed SSA graph that uses the upper half of a vector
register must supply all eight qwords of registers 0 through 15 at each
external frontier. Mask registers, higher registers and linked calls still
require separate proofs. See the [native double tests](../tests/independent/doubles.rs).

### Static caller evidence

A register call can contribute a site when an uninterrupted backward
walk within the same block reaches a 64-bit RIP-relative LEA through
full-width copies. Stop on partial definitions, unknown effects or after
32 instructions. Retain the defining RVA in the caller evidence.

Every
such site must satisfy the same stack allocation and outgoing byte
checks as an ordinary direct call. The frame-only transfer screen can
retain RSP and RBP evidence for decoded operations with proven write
sets. A possible memory write discards affected outgoing evidence.
Neither an address in a data table nor an indirect dispatch slot
establishes an incoming argument contract.

### Pointer origins and call effects

The fixed-frame atomic retry can use verified independent SSA for a
single-block leaf of at most 128 instructions with a normal return,
no exception record and unchanged RSP and nonvolatile GPRs. Cache the
argument-relative effects by entry within the image.

Bind the four
integer argument registers at each call and replay loads and stores in
order, including when arguments alias. Track returned pointers and
values copied through memory. Keep possible writes separate from bytes
definitely initialized across nested calls. Only definite writes can
discharge an initialization obligation.

Invalidate overlapping saved pointer facts on atomic writes and account
for register results such as the accumulator of CMPXCHG and the source
of XADD. Unknown destinations can invalidate all saved facts. Once a
frame pointer escapes, later calls can affect the exposed memory.
Unsupported effects leave the proof open.

### Recovering object and field addresses

After the existing fixed-frame attempts fail, start again from the original
accesses. Keep an argument or the entry stack pointer as the base and a
checked signed byte offset as the field. Extend these facts through register
copies, constant register adjustments, scaled LEA, increments, decrements
and equal alternatives of a conditional move. A spill reload requires an
intact eight-byte value. A partial overwrite invalidates it. Unknown memory
effects invalidate the saved pointer when aliasing cannot be excluded.

For a direct callee, bind an argument-relative RAX result only when every
normal return agrees on its base and offset. A tail transfer cannot supply
the pre-transfer RAX, and a callee-local pointer cannot identify a caller
slot. Terminal UD1, UD2 and one-byte INT3 findings end their paths under
the existing stop-at-trap model. No trap contributes a return value or a
definite output. Resumption after a trap is outside this contract.

For a nested atomic operation, invalidate affected register and memory
facts and include the possible write in the summary. It supplies no
initialization evidence. At the root, use a recovered atomic address only
after convergence, when the whole operation lies inside the usable frame
and misses every residual read. Preserve the original access, paired-read
obligations and all other eligibility checks. A pointer loaded from an
unknown object has no automatic separation from private frame bytes.

### Indexed frame access

When local bounds fail, propagate unsigned 32-bit and 64-bit intervals
and strides over the control-flow graph. Narrow on supported comparison
edges and join incoming progressions using their common stride. Widen
after 256 updates per block. Consume bounds only after convergence.

Budget exhaustion leaves the access unproved. Require the full access
width to stay inside the usable frame. A bounded indexed store alone
does not prove initialization of a particular byte. The existing
paired-read and emission checks still apply.

### Stable partition retries

When an entry computes the same zero-extended or masked selector for
both an unsigned comparison and a table load, the two computations
must use the same unchanged source and agree on the retained bits.
The fixed-layout retry records case evidence by jump RVA.

Each round
checks that the original byte partition still describes every instruction,
including its length, and every prior instruction and root remains present.
An old witness can supply decode roots after a block split. Only a fresh
proof can supply a bound. Conflicting proved tables or changed case sets
fail the retry. The eight-round limit still applies.

### Original switch evidence and region coverage

On a failed table partition, the SSA retry can recover a table extent
from the original graph. It traces register copies, RIP-relative bases
and signed scaled loads.

A write scheduled after a comparison branch
can be skipped only when its explicit destination is disjoint from the
index and it has no implicit write to that index. A narrow comparison
requires matching upper-bit evidence. The verifier checks the read-only
slots, loader fields and destination boundaries before using a case as
a decode root.

The original jump RVA identifies the consumer after a block split. Extra
roots have independent incoming states. A witness from the entry path
does not constrain the index at those roots. The exit stays open unless
an independent dispatch proof closes it. A missing or conflicting witness
leaves the range ineligible for this retry. The standalone structural
survey does not use the retry.

Region SSA checks the exact set of CFG leaders, including the secondary
entries. A non-trap finding terminates reconstruction with a diagnostic
at its source RVA. The independent vector lifter now supports signed
dword-to-double conversion, scalar square roots, horizontal subtraction,
word multiplication and multiply-add, high-word shuffle, signed byte
packing, unsigned byte maximum, unsigned saturating word subtraction and
LDDQU. The existing floating-point environment assumptions apply.

### Single-entry fixed SSA

The fixed emitter checks every selected instruction against its original
form and offset, re-encodes every slot, and compares the result with
independent relocation. Stack dataflow visits all reachable blocks and
intersects defined bytes at joins. When definitions are missing, the checker
tries callee writes and branch guards on a separate event stream. Successful
proofs record their evidence in FixedBody.stack_writes.

A completed proof may resolve only a subset of the original obligations.
The paired-state check receives the remaining sites. A failed analysis
contributes no facts. FixedBody.paired_reads records its source
RVA, entry-relative offset and width. The emitted offset is the source RVA
minus the original range start.

The survey counts these ranges under paired
memory. The common execution assumptions above apply. This fallback is
limited to private frame bytes and excludes caller home slots, saved state,
indirect jumps and open end resumptions.
An unresolved read contributes no definitions. The strict initialization
checks for other compilation modes are unchanged.

The fixed emitter preserves each atomic instruction in its original slot.
The IR verifier checks the matching atomic read and write. A locked operation
or implicit memory exchange bars subsequent paired reads on every reachable
path, including backedges, unless the verifier proves disjointness. It
follows 64-bit register copies and LEAs across bounded predecessor paths.

Every path must identify mapped image bytes or a private interval clear
of all residual reads. Unknown origins, partial writes, calls, unsupported
arithmetic and budget exhaustion prevent that proof. The initialization
pass discards saved aliases and predicates at atomic events and credits no
new definitions to the atomic write. The paired environment must supply
the same atomic observations. This makes no claim about races.

For an indexed RSP access the verifier bounds the entire possible byte
interval, checks the original register effects and excludes saved state.
Only a producer that clears the high half licenses using a 32-bit guard
for a 64-bit address. The original address expression survives emission.
An indexed read requires evidence for the whole interval. A variable
store adds no definite bytes. The verifier disables callee-write recovery
when it cannot represent a variable address in that analysis.

An immutable word can bound an indexed access when the backward slice
proves its address and the complete load lies in read-only image data.
Relocation and import slots are excluded. An image address and a numeric
offset are distinct facts.

An exact stack spill and reload can preserve
a pointer within a block. An overlapping store, unknown writer or call
breaks the chain. Sign-extended negative offsets are outside this proof.
The proof only constrains the address. Generated code retains the load.

Fixed direct tail calls carry the same transitive footprint as compact
tails. Union the required masks with the root's own caller-owned bytes.
An alternate incoming transfer must prove restoration and byte coverage
at every sibling site. Unresolved signatures, continuations and dispatches
remain excluded. The traced compiler exposes PendingFixedTails and the
survey records the obligations in the diagnostic ledger without publishing
an eligible fragment.

For exact encoding the fixed selector may request a base-relative 32-bit
displacement even if the value fits a signed byte. The complete candidate
must match the original instruction before relocation. Compact encoding
still chooses the short form. The structural survey retains its own
encoding inventory.

For an independently validated direct call followed by a terminal one-byte
INT3, the callee may return to that breakpoint. The frame remains active
there, with XMM saves in their unwind slots. The fixed checker requires
restoration on each normal return and tail exit.

The breakpoint contributes
no returning path to a callee summary. Debugger resumption is outside this
model. A terminal UD1 with no outgoing edges can likewise leave its
frame active when the typed trap matches the decoded site and length.

### Frame and control-flow evidence for independent compilation

* A restore from the exact XMM save location recorded by the frame decoder
  is private to that frame. Tail argument inference excludes those loads
  and the checked prologue. The restore check still follows all returning paths.
  A conditional jump with an active frame requires matching stack depth,
  general register saves and XMM register offsets in the destination unwind
  record. The local successor retains the restore obligation.
* A tail callee ending in CALL followed by a single one-byte NOP can expose
  an open continuation. Each tail_sites[].open_continuations[] entry records
  the callee's owner_rva, NOP site_rva, resume_rva and live rsp_delta.
  Its fixed stack footprint covers the inspected ranges only. Code beyond
  the resume address is outside the proof. A root's equivalent range-end
  jump requires its own checked relocation to that precise address.
* A leaf callback target may come from different pointer loads on different
  incoming paths. Validate the last definition along each path and keep the
  actual target unknown. A switch index may use a separate dominating
  unsigned comparison of the full index register. A clobber, competing
  predecessor or larger bound invalidates that evidence.
* A Win64 signature can discharge missing incoming byte coverage alongside a
  paired-read proof only if there is no known caller or alternate transfer,
  each required byte is inside a declared parameter and recompilation with
  the minimum slot count succeeds. This counts as signature-assisted.
* Definite outgoing-byte tracking can survive a fixed-frame instruction
  without proving pointer provenance. An exchange or atomic write that may
  alias outgoing arguments clears the outgoing evidence. Callee output
  summaries continue to require their own pointer and write checks.
* A signed divide can follow CDQ or CQO across moves that leave both halves
  of the dividend intact. The selected sequence retains the native divide.
  Locked 32-bit memory CMPXCHG retains its prefix and accumulator effects.

### Packed status flags in independent compilation

Op::FlagBundle is a pure SSA producer of an I16 status word. Its
operands are the original left and right inputs, the first arithmetic
result and the final result. ADC and SBB can wrap at either step.

The
two results let the evaluator compute carry or borrow at both steps
without reconstructing the operands. The outputs use architectural
bits 0, 2, 4, 6, 7 and 11. Bits outside those positions are unknown,
as is AF for logical operations. The word is not a complete RFLAGS image.

The independent lifter and the selector use the same backward block
walk. Each ALU instruction emits one status word and only the projections
that might be read before a definite overwrite. Unknown operations and
block boundaries demand every flag. INC and DEC leave the existing CF
binding intact.

ADCX and ADOX retain their single-flag handling. Shifts,
rotates and other non-ALU producers retain their existing representation.
The selector matches the typed input and result IDs, not a raw instruction
byte sequence. The status word does not allocate a physical GPR.

For bounded replay, extra_steps accounts for the difference between
the scalar flag formula and the status word plus its projections. This
keeps the same 20,000-step budget at the same loop iterations. It is
interpreter accounting, not an estimate of x64 execution time. The
general analysis lifter retains the expanded representation for symbolic
consumers and differential testing. The bit-level path solver treats
an unfamiliar packed word as opaque.

## Restore obligations at external boundaries

A function that returns or transfers control to a sibling must restore the stack and saved registers. A cleanup block can instead inherit the current frame.

Returns and ordinary sibling calls must release the allocation, pop
saved GPRs in reverse push order and restore saved XMM registers on
all returning paths. The backend checks the selected stream as well.

A relative switch in a tail destination can keep its frame active.
Bounded sites reuse structural target evidence. Decoded arms contribute
their fixed stack accesses and real exits undergo the usual frame checks.

The fallback for adjacent tables checks candidates against independently
decoded instruction boundaries and requires full coverage apart from
validated padding. Each TailCall.open_dispatches item identifies
the owner, jump, table and RSP delta. Its runtime index remains unknown.
The original destination stays mapped. Clients requiring a closed
footprint must reject open dispatches, continuations and successors.

For a split branch, compare the destination unwind allocation and
physical GPR and XMM slots against the active frame. Check paths into
interior targets for partial epilogues. Short fault paths may also be
decoded starting at a verified UD2 boundary. A sibling must start at
a path boundary and end in UD2. A final call with a one-byte NOP
retains its exact resume address and depth. Linkers must preserve
the original continuation and unwind coverage.

RangeCompiler::compile_unbound returns a fragment and blocked
StackContract for a private entry with no observed callers.
Selection runs again at minimum width and checks that the required
bytes match the wide probe. The linker must establish those inputs.
Public entries, alternate transfers and contradicting callers remain
ineligible. The survey lists unbound results in `*.inputs.jsonl` and
excludes them from SSA successes. The `*.dispatch.jsonl` files list
open table sites in successful callers.

### Shared epilogues and switch registers

For a fixed push-and-allocate frame the compiler can verify the release
and pops across local direct edges. The state is a position in the
unwind sequence, including the allocation release. It determines the
current RSP delta and the exact registers restored so far. Every path
to a block must agree.

Once a release starts, only matching restores,
a direct jump or fallthrough to the common suffix, and the final return
or direct tail are eligible. The emitted pop registers and source
addresses must match, as must every stack delta. Frame pointers, vector
saves, indirect jumps and exception entries remain outside this shared
suffix proof. The existing block-local checks still apply there.

The tail-footprint walk propagates RIP-relative bases, signed table
offsets and computed jump targets through full-width copies. An offset
or target fact identifies its table only. Different case indices remain
possible. Unknown writes discard facts, partial writes invalidate their
whole register, and calls clear volatile registers.

Every join keeps
only facts common to all incoming paths. Disconnected roots start with
no register facts. The walk recomputes the fixed point after adding
table edges, including back edges. The jump RVA identifies a site even
when additional case targets split its original block. A lost site,
conflicting decode or exhausted budget cannot certify a dispatch.

A separate exceptional cleanup can inherit saves when the unwind
personality, allocation and physical slots agree and the verified
destination ends in the recorded unwind-resume sequence. Its original
code and metadata must remain mapped. Inspection counts its fixed
argument reads and retains a continuation at the actual stack depth.

### Fixed-slot SSA and switch regions

RangeCompiler::compile tries compact selection first for ordinary
runtime entries. A single-entry CompiledRange::Fixed uses verified
SSA at the original instruction offsets. Each selected instruction must
occupy one source slot. The encoder checks operand and prefix identity,
transfer destinations and decoded widths. Every instruction must be
encoded, with zero retained instructions. The relocated bytes and
runtime record must match the independent structural result.

Ordinary fixed-slot entries require a decoded frame, verified restores,
valid stack depth, call alignment and home space, and checked stack
accesses. No extra incoming stack arguments are assumed. A locked
read-modify-write outside the frame preserves its prefix and position.
An atomic register result still needs a valid save if nonvolatile.
Unproved stack inputs remain outside the measured compilation total.

For switch regions the compiler tries the existing layout first. On
failure it can recover a relative table through register copies across
blocks, checking all incoming paths again after adding cases. A failed
compare guard blocks that retry. Targets must be independently decoded
instruction boundaries.

Unexplained non-padding bytes, metadata conflicts
and unsupported external edges prevent emission. Region SSA uses the
same slot and relocation checks. The original table and image must stay
mapped. An entry in The open_tables field records an unresolved runtime index.
It does not authorize narrowing the index or moving the original cases.

For a failed layout containing an indirect jump, the compiler can retry
with a separate instruction boundary check. It first reconstructs the
ordinary graph, including protected intervals, landing pads, exact call
sites and bounded dispatches.

It decodes each remaining interval from
its left edge to its exact end before reading any speculative table
offsets. An open table stops at the first word that fails the boundary
check. This rule limits discovery only. It cannot prove a table length.

After an open dispatch has supplied at least two distinct destinations,
an interval following a terminal transfer can become an independent
SSA root. It inherits no register facts. The compiler checks the resulting
instruction starts against the same partition, rechecks dispatch proofs
and requires full coverage except for verified padding. These additional
roots cannot certify an incoming transfer from a different range.

### Mixed switch destinations and cold blocks

The fixed-layout retry may use a verified bounded dispatch to anchor
separate regions. The guard proof follows copies scheduled after the
table LEA and before the offset load. A write to the table base breaks
the proof. For a conditional 32-bit index write the earlier definition
must also establish the upper bits.

Guard and table evidence is checked
again when adding case destinations changes the block partition.
An open switch is identified by the jump instruction. If a new case
splits its block, the shortened block must still prove the same table.

The original relative table stays mapped. A bounded table can mix local
cases and inherited cold ranges. Only local cases become roots. Each
external case needs a compatible unwind record with matching stack
allocation, handler and physical save slots. An interior cold case also
requires an independently decoded boundary. The compiler does not use
these mixed tables to infer an independent callee footprint.

After a reached UD2 the compiler can inspect a separate straight-line
path starting immediately after the trap. Frame-preserving instructions
must end at another UD2 or a verified direct call with one trailing NOP
at the original range end. The return site stays live. A branch into
the middle of the path or a partial epilogue cannot establish a sibling
entry. Compact compilation checks the active frame and transfer fixup
against the destination before accepting a split exit.

### Evidence shared across compilation paths

The stack probe recognizer matches the complete executable helper, including
both page touches and the return. The OR and TEST variants keep the original
call. A positive aligned allocation can be smaller than one page because the
final touch still runs. The size loaded into EAX must agree with the allocation
through RAX and the recorded unwind operations. A second incoming edge to that
continuation invalidates the proof.

Compact and fixed single-entry selection use the same incoming byte contract.
The 16-slot window only discovers possible accesses. Every incoming byte
touched at entry RSP + 40 or above needs outgoing space and a definite write
at each indexed direct call. Public and alternate entries, missing callers,
and incomplete writes block this inference. Fixed selection rechecks the
footprint at the minimum proven width and retains the evidence in
FixedBody.input_contract. This is scoped to the indexed image.

Caller analysis starts with an empty outgoing byte mask. A direct jump
back to the entry can reuse that initial state only from a known frame
after the exact allocation release and reverse-order pops. This rule
covers push and allocation prologues. It does not establish that the
caller itself can be compiled.

The cold-path index records boundaries by owning runtime range. After UD2 a
validated direct call can also establish its return site as a sibling root
when the remaining path validates through the next UD2 or the terminal
call and NOP described above. The receiving edge still needs its own frame
and handler checks.

Legacy MOVDDUP reads one low 64-bit lane before writing both lanes, including
when source and destination coincide. MOVLPS loads replace the low lane only
and stores write exactly eight bytes. Both use the original memory event.

The offline `ssa_scale --diagnostics <file>` option writes JSON lines of
`[entry_rva, selection, rejected_attempts, input_contract]`. Each rejected
attempt pairs a stage with its error chain. Only attempted alternatives are
reported. The ordinary fragment ledger remains the coverage authority.

### Fixed-layout saves in the caller home area

The [frame analysis](../crates/codegen/src/framed/homes.rs) checks stores
of nonvolatile GPRs against the unwind record for ordinary single-entry
fixed-layout functions. A push changes RSP by eight bytes. A SAVE_NONVOL
store leaves RSP unchanged. The decoder normalizes both save encodings to
a byte offset from the completed frame.

Subtracting the verified frame
depth gives the entry-relative location, which must be 8, 16, 24 or 32.
Each saved register and each slot must be unique. The compiler checks
the store PC and the order in which unwinding will restore registers
and adjust the stack. It retains the original metadata.

The prologue can capture entry RSP in RAX or R11. It can also establish
a constant local RBP base after pushing RBP without declaring SET_FPREG.
These extra instructions do not add unwind slots. Incoming argument stores
initialize only their written bytes. A direct stack access that overlaps a
saved slot is rejected unless it is a verified restore. Existing external
memory and call assumptions for fixed-layout compilation still apply.

At a join a register counts as restored only if every incoming path
restored it. Subsequent writes invalidate that fact. Return and tail
paths require restoration. A straight-line R11 release requires a local
address definition, unmodified base, matching save offsets, exact stack
delta and the recorded POP order. The fixed emitter verifies the actual
instructions, including the release, at their original offsets.

For delayed nonvolatile saves the compiler tracks the completed save set
at each program counter. Both ends of a local edge must agree. An aligned
eight-byte GPR save inside the allocation reserves that interval just as
an XMM save reserves sixteen bytes.

Ordinary loads and stores must miss
those intervals. The outgoing call area stops at the first reserved slot.
A path returning before the first deferred save must preserve every
pending register and release the common prefix exactly. Partial early
restores remain unsupported.

An XMM save can use an intact entry-RSP capture. The compiler discards
the capture on a control transfer or a write to the alias register.
An XMM restore through R11 needs the exact allocation-end LEA in the
same block. Its displacement must identify the recorded register's
unwind slot. A subsequent write invalidates the restore.

The [Windows oracle](../tests/native/unwind_home.c) checks RIP, RSP, RBX
and RDI recovery at eight fixture PCs each for version 1 and version 2.
It reads compiler output as data and never calls the fragments.

### Resolving derived stack addresses

When the fixed-layout home checks encounter a use of the captured entry
RSP or an exposed home address that they cannot classify locally, the
[origin analysis](../crates/codegen/src/framed/homes_origins.rs) must
account for the use. It follows full-width register copies, constant
offsets, address formation and up to 32 private eight-byte pointer spills.

At a join the same offset must reach every incoming path to establish a
specific stack address. A conflicting origin cannot justify a dereference.
Backedges use the same merge rule and share an instruction budget.

An exact address supplies an analysis-only RSP-relative operand. The
compiler checks its width, saved-slot overlap, frame bounds, incoming
argument requirements and initialized bytes through the existing fixed
checks. A partial spill overwrite, an indexed dereference without a bound,
or a live pointer spill crossing a call can leave a range unresolved.
The original instructions still go through selection and encoding.

The [direct-call check](../crates/codegen/src/framed/homes_calls.rs)
follows register arguments under the Win64 ABI for up to three call levels.
It can prove that a callee discards the pointer or writes within a bounded
part of the caller frame.

It checks each reached use while the origin is
live. Indirect forwarding, unverified callee paths and unmodeled effects
remain blockers. This check supplies no definite initialization evidence,
even when a store is within bounds. The independent must-write checks and
paired-memory restrictions still apply.

### Preserving version 2 unwind records

The fixed-layout emitters reuse the source unwind RVA for ordinary version
2 records. The range length and all end-relative epilogue distances remain
unchanged. Both the implicit final descriptor and explicit distances are
accepted. The descriptor prefix must occupy an even number of slots,
including the zero-distance padding slot when needed.

The [layout check](../crates/codegen/src/structural/unwind_v2.rs) verifies
ordered, nonoverlapping suffixes of consecutive POP instructions followed
by a one-byte RET. It checks their register order against the recorded pushes
and requires every decoded return to be listed. A suffix can cross block
boundaries without crossing a gap.

The frame release can precede the
declared suffix. Emission checks the original bytes of the prologue and
every declared suffix after encoding. SSA independently checks frame
operations, prologue offsets and restoration. Compact emission, missing
descriptors, handlers, chained records, machine frames and other terminator
shapes remain outside this version 2 path.

The [Windows fixture](../tests/native/unwind_v2.c) passes synthetic stack
states and emitted fixture bytes to RtlVirtualUnwind at seven instruction
boundaries for two descriptor forms and two emitters. It checks RIP, RSP
and RBX. The fixture does not execute the fragments or test kernel code.

### Preserving unvisited breakpoints

At final layout validation, fixed-slot emission can retain a span of 1 to
255 consecutive one-byte INT3 instructions after a decoded return or
unconditional jump. The span must end at the next reached block or the
range end.

An incoming transfer, export, or PE entry in the span blocks
this classification. Ordinary discovery and fault-root checks still run.
The emitter compares every retained gap with its original bytes at the
same relative offsets. Compact emission cannot discard breakpoints.

A reached INT3 remains a trap. A possible resumption after a breakpoint
requires its own control-flow proof. Preserving bytes supplies no evidence
for a branch destination, exception handler, or unwind record.

### Exact-layout region reconstruction

The fallback in [regions.rs](../crates/codegen/src/structural/regions.rs)
builds an instruction partition before consulting the proposed targets.
Every gap must start after a terminal instruction and decode exactly to
the next known boundary. New roots must be instruction starts in that
partition. A second CFG walk must agree with it, and every residual gap
must pass the existing alignment checks. A complete linear decode by
itself does not authorize a copy.

For computed jumps, at least one table consumer from the original entry
walk must supply evidence. A table base carried across blocks can witness
an address on the original path. That does not make it a constant at a
new entry. Each detached run, table entry and landing pad starts with
independent register inputs.

Guarded scaled loads must keep their index,
base, flags and destination consistent through the jump. A failed guard
supplies no cases. Open tables retain their original memory references
and indirect exits. The analysis repeats as new leaders split blocks and
rejects an unstable partition after eight rounds.

For external cleanup edges, the owner supplies the partition and exception
intervals. Only its evidence is cached. Each caller must independently
match the handler and physical frame, including saved register locations.
An already reached UD2 after a direct call can be a table destination
when the unchanged owner establishes its boundary and active frame.

These proofs apply to fixed-slot copies with the original image mapped.
They provide no new compact-layout permission or runtime target resolution.
All selected instructions still require matching source positions, stack
effects, transfer references and encoding checks.

### Stack initialization in a verified frame

When ordinary path analysis stops early, the compiler can retry the root
function using the instruction slices already checked by frame validation.
The `frame-local` proof starts from entry facts, keeps byte offsets relative
to entry RSP and checks each reachable load against all incoming states.

A join retains only bytes defined on every merged path. A store to one
half of a slot on one arm and the other half on another arm leaves a
full-width load unproved. Larger graphs merge at each join. Smaller graphs
retain up to three states before merging. Exhaustion leaves an incomplete
proof.

The root publishes no output summary during this retry. Stores still
invalidate aliases, and calls still require independent evidence for
initialized output bytes. A complete traversal with unresolved reads may
only support compilation through the separate memory equivalence checks.
Report such ranges separately from those with every read proved initialized.
For multi-entry code, retain an independently verified fixed layout in
preference to this fallback.

### Independent instruction coverage

The independent compiler represents REP MOVS and STOS as one ordered
RepeatString effect. The element type replaces the former dword flag.
Both memory accesses in a copy use the same element width. Each iteration
reads before writing, including overlapping copies. RCX counts elements,
DF chooses the direction and zero iterations require no memory access.
The ordinary analysis lifter retains its existing memory-loop findings.

Some prologues copy RSP into RAX or R11 to save registers. Fixed relocation
tracks that copy through the function. If a stack address reaches a string
operand, the compiler rejects the operation.

SHLD and SHRD use the low five count bits, or six for 64-bit operands.
An effective zero preserves status flags. A count above 16 on a word
operand leaves the result and status flags undefined.

For other nonzero
counts CF carries the last bit shifted out, AF is undefined and OF is
defined only for one bit. MOVMSKPS and MOVMSKPD pack the sign bits of
four single or two double lanes into the low bits of a cleared GPR.

### Disconnected blocks behind a reloaded index

A comparison followed by a reload can suggest how many read-only table
entries to inspect. The reload can observe a different value. The compiler
therefore keeps the jump indirect and records an open table. It does not
publish a bound or add successors to caller analysis.

For this fallback, the comparison must guard a unique incoming edge.
Every inspected displacement must identify an instruction start in the
same range, with at least two distinct targets and one in a previously
unvisited span. The partition must decode exactly between known endpoints.
The compiler checks the consumer and target set again after introducing
roots. Narrow register comparisons require evidence of extension through
all incoming paths, with a budget of 16 block visits per check.

The same layout check can follow a scheduled table consumer through
unrelated writes. It tracks the registers used by the load, addition
and jump, including byte-register aliases. A nonlocal table entry needs
independent evidence of a compatible cold frame or a verified trap
boundary. Only targets inside the current range become local roots.

### Terminal call padding

A fixed-layout copy can retain a final one-byte NOP that serves as the
return PC of a direct call. Its only incoming edge must be the continuation
of that adjacent call. The NOP cannot be an additional root or have an
external reference. Ordinary returns, traps, unresolved outgoing transfers
and unverified boundaries in the callee prevent this proof.

The structural report records the NOP RVA, examined callees and any import
contracts in terminal_padding. The normal-flow check follows local loops
and requires every external exit to terminate through a separately checked
entry or an exact import thunk with a known non-returning ABI contract.
Interior calls are assumed able to return. The check excludes chained
unwind records and handlers in the callee walk and limits the walk to
eight levels, 32 callees and 8,192 decoded instructions.

This evidence depends on the declared imports honoring their contracts.
It gives no runtime target guarantee. Exception propagation still uses
the original unwind metadata. The independent cleanup-resume check remains
specific to the GNU unwinder.

### Outgoing arguments on exceptional paths

The caller index can use an exception-bearing Windows x64 frame when the
handler index recognizes its personality, the unwind record agrees with
the decoded prologue, and the protected intervals and landing pads are
instruction aligned. The caller graph must retain the earlier instruction
starts and direct jump edges. Rebuilding a bounded switch includes the
landing roots. A landing path that can reach a reconstructed switch
prevents this proof because the handler may bypass the original guard.

Every landing pad starts with an empty set of outgoing writes and no
register aliases. At a join, a byte survives only if every path writes
it. A register alias survives only if every path agrees on the same
offset from post-prologue RSP.

Full-width address calculations, copies
and constant adjustments can carry that offset to a later store. Partial
register writes invalidate the pointer. Unknown memory writes and calls
clear outgoing byte evidence. An unconditional store can establish it
again.

The checked window starts at caller RSP + 32, corresponding to callee
entry RSP + 40. Each direct site must provide enough space and cover
every required byte. The optional handler_rva in caller evidence records
the verified personality address. A missing caller, public entry or
unresolved alternate transfer still requires its own evidence. These
checks establish the presence of writes, without inferring source types
or the concrete values written.

### Joined ranges and relocated scope data

A Joined result is one placement unit. Emit the contiguous code, aligned xdata at the specified RVA and every runtime row together. Child chain trailers refer to the relocated parent. A member byte slice is for coverage accounting only. The supported group has a version 1 primary without a frame register and at most 16 adjacent secondary rows.

The primary may use the verified cookie handler described below. Each secondary record must name an exact earlier runtime triple in the same group. Relocation patches all three fields to the immediate parent's relocated row, including the parent's new unwind RVA for nested chains. Secondary saves must match the unwind description and local edges must agree on stack depth. Unsupported layouts fail closed.

A fragment with pending_unwind requires bind_unwind at an aligned location beyond the code before publishing a runtime row. For recognized C scope tables, relocate the checked protected intervals and local landing addresses. Keep referenced external routines mapped at their original addresses. This path does not translate arbitrary C++ personality data. A successful fragment compilation alone establishes neither image placement nor OS unwinder acceptance.

For statically linked MSVC C handlers the verifier matches the full scope traversal and unwind record. The guarded variants also require the recognized context check, its Guard CF check slot and the matching default return stub. Handler flags alone cannot identify a scope table.

### Single-owner C++ exception handling

The append-only FH4 path accepts one verified owner with a function-relative IP map. The new runtime row points to the original unwind record. Each selected instruction keeps its offset from the start of the function, so decoding the same IP deltas at the new start gives the same state at every corresponding boundary. The image, personality, external cleanup and catch routines and their metadata must stay mapped.

Each catch must supply an explicit list of function-relative continuation offsets. The graph verifier checks each continuation as an instruction boundary with a valid frame state. Reject separated contributions, cleanup targets inside the owner, absolute continuations and addresses returned directly by a catch routine. Source-only compilation remains available under its existing identity checks.

### Returned stack pointers

For fixed frames with saved registers in caller home slots, the bounded direct-call walk carries entry-relative stack origins through RAX on normal returns, including nested calls. A join retains an exact offset only when all returning paths agree.

A conflicting result can be overwritten, but cannot authorize an access. The caller still checks the byte range, saved slots, initialization and escape conditions. Returning a pointer supplies no evidence that its pointee was written. A locked zero OR on the callee's own stack supplies no such evidence either.

For a callee with FH4 cleanup, the normal-return walk requires a verified single owner, no catch or resume paths, and agreement on instruction addresses between the ordinary graph and the exception-aware graph.

### Exact frame and handler replay

A fixed slot can preserve the three-byte near return with an immediate of zero. SSA gives it the same stack effect as a plain return. Selection restores the exact encoding and rejects any nonzero adjustment. For accumulator input, a 32-bit write replaces the previous register origin. An 8-bit or 16-bit write preserves a possible stack dependency in the high bits.

A verified probed allocation can precede scheduled argument moves and delayed vector saves. FH3 cleanup initialization can finish the declared prologue after its last unwind operation. The verifier checks the full store, stack slot, handler and unwind record and retains the store in SSA.

For supported GS wrappers around an imported FH3 handler, the cookie and unwind slots must be distinct. A final cleanup threshold can coincide with the first word of a guarded inline table only when the handler proof and structural replay agree on the table and targets. This threshold cannot create a code entry. Writable FH3 descriptors remain ineligible.

Cleanup-only FH4 placement can also preserve a final state-zero threshold at the first word of a guarded inline switch table. The verifier rereads the immutable IP map and reproduces the switch proof from the decoded code and all case targets. The threshold creates no entry point. Maps with catch handlers remain subject to the ordinary boundary checks.

Runtime switch discovery propagates a table base through the verified control-flow graph. Alternate entries start with unknown registers. Every new case edge triggers another pass, and a conflicting base or an unresolved jump invalidates the propagated proof. A masked EAX index can pass through CDQE when its bound rules out negative values. The entry check covers both the base definition and the mask.

### Nonadjacent runtime rows

After the ordinary compilation paths fail, a primary and up to 16 chained descendants can form one placement unit. The primary can be handler-free or carry a verified version 2 standalone GS cookie. Its read-only descriptor contains a frame-relative slot and no scope ranges. Each child inherits the handler through its parent and cannot supply a separate one. Each child names the complete earlier parent record. Direct flow from the primary must reach every member. An edge into a child must agree with the instruction boundaries, inherited stack depth and active saves at its target. Independent child entries and unresolved transfers prevent placement.

The encoder preserves each member's length and alignment, using up to 15 breakpoint bytes between relocated rows. Intervening source functions stay in the original image. The encoder recomputes direct branches between members and keeps external references directed at their original targets. It rebuilds each child's unwind link using the relocated parent record. Version 2 epilogue offsets remain relative to their own row. Explicit offsets can follow either strict address order. Duplicate, overlapping and mixed-order entries fail validation. When all exits belong to child rows, the complete placement must still account for each return.

A fallthrough between adjacent members can supply evidence that single-row discovery missed. The joint graph must end the predecessor on the exact child boundary and include the sequential edge. An independent entry, alternate recorded transfer or address taken inside the child prevents this inference. The proof never creates a new caller.

Use `Joined::member` for a source row's encoded bytes. Use `Joined::runtime` for the destination addresses. The source distance between rows can change. The survey counts only the original member intervals and excludes inter-row fill and generated metadata.

### Chained save evidence

The joined path validates integer and XMM save slots against the primary frame and the active ancestor saves. A save at a positive offset must match the actual instruction ending at that offset. The decoder checks interleaved instructions separately and retains them in the fixed SSA stream.

A zero-offset secondary rule requires the same register and slot on every incoming edge. The check tracks unwind rules at instruction boundaries. It does not prove that arbitrary memory writes preserve the saved contents.

The joined path tracks known register addresses as byte offsets from the completed primary frame. Entry RSP therefore starts at the recorded frame size. Full-width copies, unindexed 64-bit LEA and supported immediate adjustments propagate offsets. A merge keeps only equal incoming offsets. Loops are revisited when a fact is lost. A partial register write invalidates its full address. Calls invalidate the Win64 volatile GPRs. Unknown effects discard tracked aliases. Dynamic stack changes still require independent depth evidence.

Between unwind saves the verifier checks explicit GPR and XMM destinations against the registers that still need saving. A stack write must have a known byte interval inside the frame or incoming home area. It must miss the return address and recorded save slots.

Unresolved pointer stores are excluded. A release through R11 requires the exact allocation boundary on all incoming paths, the original pop sequence in unwind order and a plain return. The same checked release delta is used for depth propagation and fixed-slot emission.

### Local ownership and scheduled saves

Single-entry fixed SSA checks each local byte interval relative to entry RSP. The interval must fit inside the allocation and miss every 16-byte XMM save. This admits a local between nonadjacent saves. Push slots, the return address, recorded home saves and undeclared stack arguments stay protected. Outgoing calls still require a contiguous area below the first save. The local ownership check supplies bounds only. A load still requires initialization or a separate paired-read proof.

For straight-line frames, body work can start after allocation and before the last vector save. The fixed verifier includes these instructions in the memory and register checks. Only the vector stores already matched to their exact unwind positions are excluded from ordinary local accesses. A full or partial write invalidates a captured base before a later save through that register. A scheduled destination may use a nonvolatile register only after its save is active.

In chained regions, an interior INT3 between saves can terminate a block when the following instruction has a separately established block boundary. The existing reachability and stack-depth checks still apply.

### Optional breakpoint resumes

An INT3 ends normal control flow. The chained decoder can use the following PC as a separate root for an unreferenced gap of at most 255 bytes inside one runtime row. The gap must decode completely. A direct jump can rejoin an existing instruction.

When the far boundary is an existing block start, a nonempty straight-line sequence with at least one non-NOP instruction can also rejoin by adjacency. A plain return or direct external tail jump at that boundary goes through the ordinary exit checks. This path never treats an unknown byte as padding.

The verifier checks the stack depth for a resume with unchanged machine state. The breakpoint retains its trap exit and has no ordinary fallthrough edge. Only the resumed block can fall through into the existing CFG. The resulting fragment must pass the same SSA, relocation and encoding checks as the rest of the group. This analysis makes no prediction about debugger behavior.

## Address-stable return-PC observers

Some callees read the return address itself. Moving the caller changes that address even when every instruction keeps its relative offset.

A return-address observer can consume the actual bits of its caller's continuation. Preserving relative offsets alone cannot prove that this input is unchanged.

[StablePlacement](../crates/codegen/src/framed/stable.rs) compares the complete PE file and preferred base with the analyzer's source once per batch. All callers, indirect transfers, unwind data and entry points remain at their source positions. This proof applies only to that immutable placement under identical entry conditions and the same load base.

It cannot be transferred to an image with edits elsewhere, or a caller relocated within a different image. If the image changes, revalidate placement. No claim is made about the OS choosing a particular runtime base.

The initial recognizer requires a single constant RSP allocation, straight-line setup, one full-width MOV into a volatile GPR from exactly entry RSP, a direct call and a returning continuation. The input must survive as a single unforwarded I64 load in the verified SSA.

Partial reads, repeated observations, overlapping writes, additional entry roots and unknown setup effects do not qualify. Header, frame, slot, caller-contract, selector, register allocation, and unwind checks remain active. The input is a recorded source-site observation. It supplies no initialized private bytes and cannot justify a spill, a store, or a fold.

Every instruction is selected from SSA, re-encoded at its original RVA and decoded again. The final source bytes and runtime row must match exactly. No retained instructions, open tails or residual paired reads qualify. The product provides a read-only view of the emitted bytes and the observed load site. It supplies no relocatable fragment. The ordinary append-only API continues to reject in-image destinations.

The separate source-only count measures how many additional ranges can be recompiled under the original image constraint. Combining that count with ordinary SSA successes measures the union of supported ranges. It does not demonstrate that the entire union can be placed together in a modified image.

### Source diagnostics without a known caller

`StablePlacement::compile_diagnostic` checks a fast-fail routine in the unchanged source image. It validates the return-PC load, control flow, frame, SSA and complete re-encoding at the original address. The result exposes the recompiled bytes for inspection along with the paired read and call obligations. The caller must preserve the entry state and pair these observations. It supplies no movable fragment. The survey reports these results separately through `--diagnostic-ledger` with `--blockers`.

### Conditional relocation with a stationary caller

[PinnedReturn](../crates/codegen/src/framed/return_pc.rs) covers verified fast-fail routines that observe the return PC. A full-width load from entry RSP may feed a RIP-relative store. A frame-pointer diagnostic may also copy two independent reads to distinct private records. Each site in `pin.read_rvas()` must remain a paired eight-byte read. No write, initialization assumption, scratch use or folding of the return slot is permitted.

Only the transfer at `pin.call_rva()` may be redirected. A direct call must retain the original continuation, either a verified epilogue or a terminal breakpoint in the supported shared-caller form. When `pin.is_tail()` is true, the transfer is the final jump from a verified frame-neutral cookie checker. Preserve the incoming RSP, inherited return PC and entry state in both executions. Keep the original callee mapped for all other transfers. A missing caller gives no relocation credit.

A Guard CF table entry alone may coexist with the verified checker jump. Its original indirect destination must stay mapped. Exports, image entry points, code references that materialize a pointer, loader pointers and incomplete relocation evidence cannot use this exception. The new copy must be outside the original image and cannot become an indirect entry.

Keep the image base, caller RVA and all caller bytes except the selected displacement unchanged. Before publishing the linked image, check `pin.matches_caller(base, owner, caller_bytes)` using the complete final caller. Reject a mismatch. Keep the checked code and fragment destination fixed thereafter. Fragment relocation checks alone cannot discharge this obligation. The immutable `StablePlacement` contract above is unchanged.

The paired Win64 context case checks the saved RSP and RIP fields and the exception address. The address just above the return slot can be data in CONTEXT.Rsp during a clear of the disjoint exception record. An imported memset must implement the declared contract. For supported static helpers, the verifier checks the 152-byte footprint on an aligned destination, including all CPU and threshold choices, REP and vector paths, and the reachable read-only dispatch slots. The helper code, tables and dispatch bindings must stay fixed. The verifier checks the argument sequence and sizes, excludes later local reloads of the field and retains the opaque call barrier. This grants no permission to dereference the saved home or assume initialized memory. Indexed private writes require an independent constant-index and frame-bounds proof.

### Paired Win64 output buffers

[Home output analysis](../crates/codegen/src/framed/home_outputs.rs) tracks eight-byte objects in unsaved home space for private routines calling `GetSystemTimeAsFileTime`, `QueryPerformanceCounter` or `QueryPerformanceFrequency` through a verified KERNEL32 import. The address in RCX must identify the object. At joins the verifier keeps only bytes covered on every incoming path. A matching constant-producing read-modify-write immediately before address setup can also qualify. These accesses remain paired and grant no general initialization or guaranteed-write credit.

### Scalar argument stores at entry

Win64 functions may save positional scalar arguments before their first
unwind operation. MOVSS writes four bytes of the home slot and MOVSD
writes eight. The verifier checks the original unwind offsets and excludes
alternate entries into setup. A verified stack probe can resume only at
its recorded allocation.

### Fixed-layout partition recovery

The slot decoder can revisit a guarded jump table after a processor-state instruction stopped the ordinary walk. The verifier replays the bounds proof after adding case leaders, requires each edge to resolve to a decoded block and checks that the new graph preserves the earlier instruction boundaries. An unaligned array of image RVAs must begin immediately after the verified jump. Relocation must also prove that the jump register and arithmetic flags lose any changed values before use.

An STMXCSR instruction can store a fresh, ordered four-byte observation of the processor control and status register through RSP. All four bytes must fit a permitted stack interval. The compiler does not infer a concrete register value.

Interior padding can contain a bounded sequence of complete NOP encodings with repeated operand-size prefixes. A final return can have an isolated breakpoint or a short NOP suffix ending on a 16-byte boundary. The verifier checks incoming references and compares each preserved byte. A row admitted on the strength of return padding must also pass definite memory replay without conditional caller or callee reads. Padding contributes no SSA operations.

Version 2 unwind epilogues can end in a direct jump to a separate runtime entry or a RIP-relative jump through a declared import. The verifier checks the restore sequence, descriptor extent, entire jump and transfer destination. Independent call evidence can also establish the start of a register-save prefix that falls through into a matching runtime record, or a register-based import adapter bounded by other verified functions.

### Handler and landing evidence

The Windows v2 GS verifier checks both a tail helper and a call-and-return helper. The latter requires matching unwind records, a complete cookie comparison and report sequence, consistent cookie references and an independently verified failure transfer. The verifier preserves the return path even if the external failure routine can return.

A supported GS wrapper around a C scope handler needs a verified dispatch target, cookie checker and descriptor. Relocation preserves the descriptor alongside the scope records. A call landing can also be established by a completely decoded relay with a separately proven destination. Unexplained gaps, conflicting references and overlapping entries invalidate the padding evidence.

For legacy native C handlers, verify the normalized code, unwind bytes,
any helper stubs and the import thunk to RtlUnwindEx. An argument adapter
may end in an indirect jump through RCX when the entire gap between runtime
records partitions into checked leaves and padding. This proves an
instruction boundary only. The dispatch target remains unknown. A leaf at
the start of an executable section needs an independent incoming transfer
and a fully decoded return with alignment padding.

### Relocating MSVC FH3 cleanup ranges

The compiler can move a function that uses FH3 for cleanup. It checks the handler, unwind actions and state transitions for a single owner. The original handler and cleanup functions must stay mapped together with the action table. Relocation excludes returning catches, exception specifications and local cleanup targets. A read-only noexcept descriptor with no actions can move when its only IP threshold has the inactive state and passes the instruction boundary checks.

The imported FH3 path can also move an owner with ordered, disjoint try intervals when every interval has a single verified catch-all that rethrows through the same runtime. The catch code, its unwind data, the try table and the action table stay at their original addresses. The new IP map preserves the original thresholds and appends a relocated copy of just the owner's thresholds beyond the original image. A normal return or an unverified transfer from a catch prevents this placement.

In-place compilation also accepts bounded FH3 try tables with verified catch-all or typed reference handlers. The outlined handlers return to the original owner, so these functions retain their original bytes and addresses. They earn no relocation coverage.

Some functions initialize the unwind state before saving the last register. The verifier checks that the store of -2 reaches the slot named in FuncInfo. If the handler also checks a stack cookie, the two slots must be separate. Moving FuncInfo changes its address but leaves the adjacent cookie descriptor intact.

The slot encoder preserves instruction offsets. Each relocated owner IP-to-state entry receives the same delta as the code. The emitted fragment has no ready-made runtime row. Place its pending unwind bytes at exactly pending_unwind_rva in immutable mapped storage, reserve the whole record before placing another fragment and call bind_unwind to obtain the row.

The record contains a copy of the unwind prefix, a private FuncInfo descriptor and its IP-to-state map. A placement conflict requires recompilation or rejection. Coverage records successful fragment compilation only. Windows exception propagation through a linked image requires separate validation.

### Switches and recursive calls in fixed exception regions

The append-only compiler expands bounded dispatches before checking the primary FH3 or FH4 state map. Each round retains catch continuations and rechecks the table, bounds, targets and prior instruction starts against the new block partition.

A changed resume set, a lost edge proof or a target outside the owner stops compilation. State thresholds never create roots. Inline table extents pass the ordinary table verifier and the exception gap checks together. External tables and their original cases remain mapped under the existing append-only contract.

A direct call back to the primary entry must have a verified continuation. The caller provides an aligned call frame with shadow space. Only the continuation receives the post-call stack and register state. The callee starts with the ordinary entry state. A direct call to the middle of a region remains unsupported. When a five-byte direct call targets its own entry, both ends move by the same amount. Replay checks that the bytes stay unchanged and the call lands at the new entry.

### Disconnected blocks with a shared frame

An anchored gap may contribute additional SSA roots after the primary traversal and its bounded switches have been verified. The compiler partitions the gap at exact instruction boundaries. It excludes known tables and padding, rejects incoming references and open dispatches, and replays the switch proofs with the proposed roots.

Every new block must have a path back to established code. The inherited state includes the post-prologue stack depth and no temporary register facts. Ordinary stack joins, unwind checks, call alignment, selection and fixed-slot re-encoding still apply. These roots cannot establish caller evidence.

For an image-relative switch, a guarded selector and a byte-remap destination may use different registers. CDQE is valid between image-base setup and indexing only when the unsigned guard proves a nonnegative value below the table limit. The verifier checks the register used to read the byte map and every byte index before rebasing the table.

A forwarded call to a short-aligned helper can use an independently synchronized predecessor sequence. The verifier decodes forward from a full 15-byte breakpoint run, checks the intervening leaf boundaries, verifies padding and rejects conflicting references. The emitted call keeps the original stub destination. This check supplies no assumptions about the returned value or memory effects.

A direct call can also land on a 16-byte boundary after a mix of breakpoints and NOPs. The relocation pass tries decoding at each of the preceding 15 bytes. Every decode must end within the padding. A conflicting reference rules out that boundary.

### Inline switches after a trap

Fixed-layout dispatch verification can follow a selector backward through at most six unique incoming edges. A direct jump may separate an unsigned guard from the indexed load. Calls, external entries, independent roots, ambiguous predecessors and unknown selector writes stop that proof. Arithmetic after a guard may change flags when its explicit destination is disjoint from the selector. The original comparison and selected edge still have to establish the bound.

A reached, one-byte INT3 may immediately precede the final inline table area. The instruction retains its trap exit. Independently proven tables, with at most 15 bytes of canonical alignment before each, must account for the complete suffix through the owner end. A reference into the gap, partial last table or unknown byte still fails. This provides no debugger resume path.

When an open jump blocks disconnected-region verification, the diagnostic identifies up to 32 sites by original RVA and reports missing address, selector, predecessor or table evidence. It is diagnostic only and does not establish an edge.

## Shared Win64 setup and call contracts

The compiler checks where each register was saved and how the callee can affect the bytes that hold it.

A register store can precede the allocation whose unwind offset records it. For straight-line version 1 setup, the compiler matches each store to an entry-relative slot and checks the final depth, saved register, effective offset and unwind order. A volatile copy of entry RSP may address the store. Re-entry into setup, an unaccounted instruction or a conflict with a saved slot invalidates the proof.

A prologue can continue after the stack allocation. For example, it may load a global value into RAX and save it in a local slot. Fixed relocation checks that store with the rest of the body and preserves the full prologue length in the original unwind record.

Fixed-slot emission retains priority for these saves. Standalone compact emission handles explicit returns and direct or indirect calls whose continuation is the next local block. It verifies all restore paths, pairs the decoded operations with their sources, checks every setup offset and length, and reconstructs the frame from the emitted code. Delayed saves, probes, handlers, chained records and version 2 epilogues retain their specialized requirements.

The range compiler retries these callers after existing placements fail. The retry requires one entry, a valid Win64 call area, a straight-line setup and complete restores on every returning path. It checks call destinations, continuation offsets and stack alignment after encoding. External callees still require compatible signatures and memory behavior. A pointer to the original entry stays bound to the original image.

A pushed RBP can address the frame without a SET_FPREG unwind operation. In that case the unwind base stays RSP. For a captured RSP or a derived address, the verifier translates each resolved memory access to an entry-relative byte interval. It checks saved slots, bounds and initialization before using that interval. The emitted instruction keeps its original base. Indexed stack accesses and split epilogues still require separate proofs. An R11 release must match the allocation, restore slots and pop order, both before and after encoding.

A byte result in AL can leave the upper 56 bits of an entry RSP capture in RAX. The compact verifier tracks the capture through each branch. On paths that retain those bits, it requires a low-byte assignment and rejects intervening uses of the partial register as an address. All 64 bits remain observable. This comparison assumes equal entry stack addresses.

In a relocated frame, an immediately preceding XOR that clears the full index register in the same block proves a fixed LEA address. Both instructions stay in the output. A direct recursive call must target the relocated entry with a verified fresh frame and continuation. The call record refers to the source entry and grants no initialization credit.

Conditional replay can keep a local pointer in an aligned, unsaved eight-byte home. The origin walk rejects overlapping reads reachable from the spill, including reads through a known alias. It unions possible spills at control-flow joins and retains them across opaque calls and loop backedges. A read on a disjoint path can still use the home. A return may carry a choice of individually paired origins. This supplies no unique pointer or write permission. These cases require a recorded opaque call barrier.

A fixed RBP frame can replay a scalar MOV, INC or DEC through an external base while a private pointer spill is live. This proof assumes no disjointness. It checks every reachable block for overlapping stack reads, including partial reads and reads through resolved aliases. Calls with live spills or stack arguments use paired memory barriers in this retry. A vector copy of a pointer spill supplies no callee output facts.

The same no-reload check covers a disputed pointer spill in an aligned unsaved caller home. A byte or word operation with an immediate can keep the register marked as mixed, and a memory comparison with a byte or word register writes only flags. Neither case establishes a usable pointer. The [native fixtures](../tests/independent/home_calls.rs) check comparisons, partial overwrites, home overlaps and pointer escapes.

For a nonpublic fixed frame with a paired call and no independent direct caller, the verifier can pair reads of unsaved home bytes after an AND-zero or OR-all-ones update. A register used by AND must be a nonvolatile register proven zero on every incoming path. The update retains both memory events. When all disputed home operations are reads, a direct call with a paired memory barrier can also witness a later read at the exact home address passed in an argument register. Joins intersect byte coverage and address evidence separately. Neither proof establishes incoming argument capacity or definite initialization.

A caller split across chained unwind records can use a verified stack probe. The verifier checks the helper, allocation and frame depth across the chain. It starts argument tracking after setup and limits capacity to the first saved slot or cookie. A partial store supplies only the bytes it writes. Any remaining input bytes must satisfy the existing paired-read contract.

The [saved-register tests](../tests/independent/home_calls.rs) cover direct and indirect calls, LFENCE placement, immediate bit tests, computed stack bases, R11 releases and full-width observations of byte results. The tests compare native and recompiled callers with independent expected values.

When a redundant prefix changes the size of a push, pop or NOP, relocation can keep it in the original slot. The encoder must reproduce every source byte and decode the same instruction. This also applies to chained ranges and functions with a verified stack cookie.

Outgoing analysis may use the verified frame to locate the body. An early home store supplies no outgoing argument bytes. A tail target using saved home registers needs a separate proof for protected slots and restores along every exit. The ordinary transitive argument footprint still applies.

A tail target can call a stack probe before allocating its frame. The verifier checks the helper and the size in RAX against the unwind record. Only the probe may return to the instruction that subtracts RAX from RSP. The next instruction starts the ordinary stack checks.

A tail target with a C exception handler can return through a landing pad. Each pad starts with the frame still allocated and no registers marked as restored. Every return path must restore the saved registers. A filter must either select the handler unconditionally or match the CRT sequence that reads the exception record without accessing the parent frame.

A relocated caller may end in a direct jump to a function whose exception handlers stay at their original addresses. The [tail check](../crates/codegen/src/framed/joined.rs) starts each catch continuation at the owner’s allocated stack depth and checks that all incoming paths agree. The destination and its exception records must remain mapped. This proof covers the caller alone.

For [FH3 and FH4 catches](../crates/core/src/cfg/fh4/stationary.rs), the verifier checks the saved parent frame, the child’s unwind operations and each access to the parent’s local slots. It follows a supported nested FH4 try through its own state map. An FH3 catch must produce its checked continuation address or throw. An FH4 catch that returns must produce index zero for its sole continuation. A terminal throw must call the verified runtime import. Unknown object sizes, extra exits and unverified cleanup actions fail the check.

For [C functions with a saved jump buffer](../crates/core/src/cfg/local_unwind/jump.rs), the verifier checks the buffer and cookie slots, both paths after the save, and the filter and cleanup instructions. A cleanup that calls `longjmp` must pass the original buffer. The ordinary stack checks still apply to the destination and its other direct tail jumps.

During fixed-frame origin analysis, a direct call may inspect private bytes written by unconditional stores on every incoming path. Each byte of a load or comparison through a tracked argument must be covered. Shadow space, saved registers and outstanding pointer spills cannot supply this evidence.

Joins intersect the byte masks, including at loop headers. Calls invalidate local write evidence. A verified call frame may retain initialization for incoming home bytes at entry RSP + 8 through + 39 when no tracked pointer remains in volatile registers or spills.

A nested indirect call also requires a target operand independent of the tracked pointers. Its runtime destination stays unresolved. The proof does not infer values or claim that a callee initialized an output. A direct tail jump carries all tracked register origins, while a nested call uses the Win64 argument registers. Both share a bounded traversal and fail closed on unresolved transfers.

### Ordered effects and unknown values

`Block::ordered_effects()` enumerates retained accesses, repeated operations,
cache hints, fences and calls in source order. The optimizer checks the
effect sequence of every surviving block after folding and dead-code
elimination. A forwarded load keeps its original access. This check compares
effect shape and source locations. Operand equivalence, addresses, control
flow and relocation still require their existing independent checks.

`Function::read_evidence()` reports each root-frame SSA load and one source
per byte. A missing source leaves the byte open. A reaching store identifies
where a byte came from, even when the stored value is unknown. Neither case
licenses deleting a load or assuming the byte is initialized. Atomic reads
are reported without forwarding. Use the SSA value ID as the key because
one instruction can lift to several reads.

When fixed-frame analysis cannot classify register arithmetic directly,
the selector's SSA pattern supplies the GPR dependencies. An output that
depends on a tracked pointer or an undefined result has an unresolved
origin. A later independent full overwrite can kill this dependency.
Memory operations, stack-pointer updates and unmodeled instructions cannot
use this rule. Actual address uses still need an independent proof.

An unresolved callee read can trigger a new walk from function entry with
independent output evidence. Only unconditional, frame-owned writes matched
to the caller's SSA store or direct call enter the retry. The write becomes
available after that instruction. Joins, clobbers and required byte coverage
remain in force. The failed walk supplies no initialization facts.

### Conditional reads across direct calls

When the initialization retry fails on a callee read, ordinary fixed SSA
can restart the pointer walk from entry with empty supplemental evidence.
The retry can pair a private caller-frame scalar read performed by the
unchanged direct target. It records the caller PC, target, actual read PC,
entry-relative offset and byte width in FixedBody.paired_call_reads.
Local paired_reads keep their original meaning. Either list makes the
survey result conditional. The address-stable return-input path excludes both.

The entry memories must agree, including the residual bytes. External
transfers still require the paired environment described above. The retry
checks equal stack depths at callee joins, protects the return slot, and
requires the emitted call target, instruction length and SSA continuation
to match. The callee stays mapped at its original address. There is no
claim about an independently rewritten callee or raw return-PC observation.

The scalar rule covers flag comparisons and register loads followed by a
local full overwrite. Guarded reloads require the additional evidence below. No read supplies initialization, a constant,
an output guarantee or a pointer identity. Nested calls cannot borrow this
permission. Existing checks on other calls, breakpoints, saves, memory
accesses and exits still apply. Tests in tests/independent/external.rs
cover paths with distinct widths, defined inputs, overlaps with saved
registers, pointer dereferences and direct or displaced return-slot reads.

### Frame checks at nested calls

The shared Win64 call check uses the stack delta relative to the active
entry. A call needs at least 32 bytes and a delta congruent to 8 modulo 16.
When a fixed frame is available, its allocation must also leave 32 bytes
below the first saved register. Pushes count toward depth but cannot supply
outgoing space.

The paired-read retry can cross an indirect call inside an unchanged
direct callee. The callee's unwind prologue must establish the completed
frame, and the stack walk must agree with it at every call. Each call must
have a matching transfer edge and one local continuation at the next PC.

The pointer walk checks the recorded indirect operand on each reached
path. It rejects a target based on a borrowed address, any such address
in a volatile register, and a pending pointer argument on the stack.
This check never resolves a runtime target or establishes a new output.
The paired environment assumption still applies to external transfers.

A paired comparison can establish equivalent flags for equal input bytes.
If a later load uses those bytes as a pointer, it needs its own evidence.
A nonzero comparison alone cannot justify that use.

### Opaque memory effects and guarded reloads

An external call has an ordered MemoryEffect::OpaqueCall even when its RVA
is known. It may read or change memory. Its continuation starts with unknown
bytes. The memory graph retains the call site as the reason for the cut.
The interpreter still stops at an unresolved frontier.

The fixed-offset backend can pair a guarded reload inside an unchanged
direct callee. It records the comparison RVA in opaque_guard. The
nonzero edge identifies a path. It proves neither pointer validity nor
equality between the comparison and the later load. A nested operation
can replace the bytes again. Each reload executes at its original site,
including any fault, under the same paired environment as the original.

The extra certificate requires a full register store to the same aligned
local on every incoming route, with an intervening opaque call on at
least one route. The verifier walks back through joins and loops, checks
the SSA store and call effects, and decodes the emitted store, indirect
operands, direct target RVAs and continuations.

It rejects missing seeds
and unmatched calls. Only a full 64-bit MOV into a volatile integer argument
register may replace its prior binding under this rule. This certificate
supplies no initialization, value, or output-write credit. Clients must
count these fragments as conditional and preserve the external callees.

### Register spills across read-only calls

For the first eight bytes above a verified outgoing argument area, the
frame walk tracks the most recent aligned, full-width register store to a
local. All incoming paths must agree on the slot. An overlapping write,
an unknown store or a call consumes this evidence. An unrelated immediate
store or a callee output cannot stand in for a caller register spill.

For an unexposed local, the compiler can retain the initialized byte mask
across a direct call if the target is a closed leaf and its lifted SSA
contains only reads or pure operations. A discovered frameless leaf also
needs the independent no-stack-access check. The proof does not propagate
the original pointer value or grant an alias exemption. Indirect calls
cannot use it. No target is inferred from the shape of a call operand.

## Win64 handler and probe variants

The handler verifier recognizes two sequences for computing the address of unwind data. They either add the image base into RCX or use an indexed load. Both must read the same frame fields, apply the recorded adjustment, restore RBX and transfer to a checked cookie comparison. The comparison and stack-limit probe may use the supported BND-prefixed branches and return. Each form requires an exact match including its branch displacements, with relative references checked against the mapped image.

These helpers remain at their original addresses. Recognizing exception metadata does not authorize a direct call destination. Each emitted call still needs independent landing evidence, and each probe needs its verified size and unique subtraction continuation.

### Atomic updates through a bounded image address

The callee pointer verifier can preserve stack initialization across a locked CMPXCHG when the entire destination lies in mapped image data. A checked shift and mask bound the word index. The verifier records the address register only on paths that execute the matching LEA. The proof covers at most eight bytes at zero displacement with no segment override or second index.

Retry paths keep separate states for proven and unknown addresses. A register overwrite, call or unsupported intervening operation drops the proof. CMPXCHG can overwrite RAX on failure, so a proof in RAX cannot survive it. The atomic instruction, flags and memory order remain unchanged. This rule establishes no new initialized bytes.

### Recovering writes for fixed-layout memory checks

The pointer-origin pass tracks stack stores in the function being compiled. It builds output summaries for nested callees only. An unrelated store through an incoming argument still invalidates cached aliases in the caller. It does not consume the caller's summary budget for bytes written through arguments.

An XMM computation from the fixed selector's supported set can preserve integer address facts when its destination is an XMM register. The status transfer still runs. Memory destinations and integer results require their own effect checks. For a callee with a handler, the pass requires an exact runtime range, a verified cookie-only handler and a matching unwind prologue. Other handlers provide no output evidence on this path.

### Switches with several unsigned guards

For a shared table dispatch, the verifier can check two to sixteen incoming branches. Each must bound the same selector on the edge that reaches the merge. Accepted edges are the fallthrough of JA or JAE and the taken edge of JB or JBE. An independent entry, an unchecked predecessor or a possible bypass invalidates the proof.

The recorded branch witnesses the widest accepted interval. All slots in that interval still require target validation. A 64-bit MOVSX from a byte or word can supply a dword index only because the small unsigned comparison excludes every negative result. A partial overwrite invalidates that evidence.

### Fixed relocation retries

A discovered five-byte E9 thunk may duplicate a call already recorded through a verified relay. The relocation retry can discharge that jump when the owner and jump site coincide, the forwarding walk ends at the exact runtime entry, and every incoming transfer is covered.

An exported relay, a jump into the relay, or an unproved caller still blocks the contract. At least one independent caller must establish the frame. Every caller must cover the outgoing extent and all required bytes.

For a recognized cleanup-only caller, the verifier can replay outgoing writes on the runtime graph. It excludes resumptions, catch regions, indirect jumps and unvisited gaps. The first reserved cookie or FH3 unwind slot caps the outgoing capacity. A separate RIP-relative 64-bit LEA in another runtime function can witness address-taking for conditional ABI reads. It supplies no outgoing capacity or initialization evidence.

The scalar retry tracks intact entry stack captures in RAX, R10 and R11 across joins with ordinary values. Each incoming path must qualify. A partial write or unknown register effect revokes the evidence. This fact applies only to volatile scratch at a paired call and cannot authorize an address or a store.

An outer locked update can coexist with an opaque call when the fixed trace verifies the atomic instruction and any remaining reads pass its alias checks. Nested callee reads cannot use this exception. If the scalar walk needs no opaque barrier, it still requires a real paired read. Existing barrier-backed proofs have priority.

After the existing compilation paths fail their checks, a separate relocation attempt can use partial register evidence. The paired [register analysis](../crates/codegen/src/framed/scalar_lanes.rs) tracks the two low bytes independently and intersects their evidence at joins. A narrow store or extension can consume just the bytes replaced on every incoming path. A full pointer use still needs a whole-register proof. When a function captures entry RSP in RAX, returning a modified AL also requires evidence that the upper bytes remain paired on every path.

A direct call can discard an uncertain RAX, R10 or R11 only if the checked callee prefix overwrites it before use. The check follows both branch arms and direct nested calls within 64 instructions and the shared provenance budget. A partial write, address use, unknown instruction or unresolved transfer cannot establish the overwrite. The call still acts as a memory barrier.

For relocated functions with no independent direct caller, [conditional call recovery](../crates/codegen/src/arguments/home_calls.rs) can reconstruct a switch inside a GS-protected caller or follow verified chained unwind rows. The call must be direct or go through one exact relative jump. Recovered sites share the smallest usable allocation and the intersection of definite writes. Unknown stack state blocks this evidence. Home bytes remain paired inputs and these sites supply no unconditional contract.

When replaying a known caller with partially written arguments, a plain scalar MOV into a fixed incoming slot can overwrite bytes without reading them. The verifier still requires the full allocation and a separate paired read for every missing byte. Read-modify-write operations remain ineligible for this exception.

For an original Win64 caller with a standalone GS handler, the [caller replay](../crates/codegen/src/arguments/incoming.rs) can check a version 1 RBP record that repeats the header displacement in SET_FPREG. The ordinary unwind decoder still rejects that encoding. Replay verifies each push, frame offset, register save, cookie sequence and direct call site. The caller and its unwind bytes stay in place.

A guarded dynamic allocation inside this caller needs a verified rounding sequence, a known stack probe and a unique continuation. The verifier excludes paths that could repeat the adjustment, drops outgoing writes at the adjustment and counts only stores relative to the current RSP. The lower of the RBP bias and cookie slot limits outgoing capacity. Positional scalar argument homes before a fixed allocation contribute no outgoing bytes.

For a bounded inline image-RVA switch, the verifier rebuilds the graph from the runtime entry with explicit case edges. The instruction partition must agree with the original layout. The audit checks the table load, any byte remap, every relocated case word including duplicates, and the preserved gap bytes. Each arm must discard the relocated jump register and overwrite the arithmetic flags before observing either difference. Detached roots and unbounded dispatches remain ineligible.

The opaque-call retry first tries the original origin analysis. A failed walk can restart with fresh evidence and join individually checked local and unsaved home addresses. When the alternatives are one known stack offset and a non-stack value, a pure read may record the possible stack interval in paired_reads. The final scalar retry can also retain the lowest and highest of multiple local offsets. It checks every byte from the lowest possible address through the end of the highest possible read, including gaps. A saved register, a live pointer spill or a frame boundary prevents that proof. The full interval participates in the atomic alias check.

A full-width LEA can shift a possible stack address within one owned interval. The result remains uncertain, and each subsequent read needs its own bounds check. Within one block, a 64-bit SBB of a register from itself followed immediately by AND with a checked pointer selects that pointer or null. The verifier preserves the flag effects.

The original operand stays in SSA. A choice read requires paired execution even if a store initialized the lowest address. The analysis grants no definite write credit. A scalar MOVQ or MOVD from XMM can replace a stale integer pointer fact only if the walk has no vector load of a tracked pointer spill.

A guarded callee reload requires a prior full store on every incoming path. The replay verifies the frame base, the stored interval and the SSA writes. A 16-byte vector store can cover a whole eight-byte slot in either lane. The verifier checks both lane writes. Intervening calls may replace the value.

Callee pointer analysis accepts an immediate BTS, BTR or BTC within an initialized word. The complete word must already be covered and the bit index must be below the operand width. The update invalidates any known value and supplies no new initialized bytes.
