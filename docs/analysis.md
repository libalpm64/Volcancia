# Analyzing a Windows x64 binary

The loop counter starts at zero and increases by one on each iteration. The loop tests a two-byte value in memory against 256. On the fourth comparison, that value jumps from 2 to 259.

<p align="center">
  <img src="figures/branch-count.svg" width="500" alt="The loop reads 0, 1, 2 and then 259. The fourth read crosses the threshold of 256.">
</p>

Volcanica traces the two bytes separately. The trace identifies the memory-write instruction that supplied each byte and shows where an intervening call can break the chain.

## Build the example

Use the [source checkout](../README.md#usage) on Windows x64 with Rust and MinGW-w64. Run the branch test from the project root.

```text
cargo test --locked --test branches
```

The [test](../tests/branches.rs) builds a [small native program](../tests/native/branch.cpp) that records the CPU's decisions. Volcanica interprets the [assembly](../tests/native/branch.S) independently. The test compares the two results and discards the temporary files.

To generate the static reports on your machine, use the [reproduction steps](#reproduce-the-reports) at the end.

An RVA is an address relative to the image base. Use RVAs from the build you are analyzing. You should also check the image's SHA-256 hash before combining reports.

## Trace the branch

In the Four visits test case the loop executes four times. On the fourth iteration the low byte at [rsp+32] advances from 0x02 to 0x03, and the high byte at [rsp+33] changes from 0x00 to 0x01.

<p align="center">
  <img src="figures/branch-word.svg" width="570" alt="The low byte advances from 02 to 03 while the high byte changes from 00 to 01. The comparison changes from below 256 to above it.">
</p>

When DL equals 3, the CPU executes the conditional one-byte write (mov byte ptr [rsp+33], 1). That written value (0x01) supplies the high byte, contributing 256 to the 16-bit word. The low byte written by mov [rsp+32], dx supplies 0x03.

```asm
mov  [rsp+32], dx
cmp  dl, 3
jne  read_word
mov  byte ptr [rsp+33], 1
read_word:
movzx r9d, word ptr [rsp+32]
cmp   r9w, 0x100
jae   accepted
```

In the Four visits case of word_loop/branch.json, compare events[2].loads[0].bytes with events[3].loads[0].bytes.

Each writer record identifies the memory-write instruction by its RVA and its execution count (visit), which tracks how many times that specific write instruction has run so far. The offset field selects a byte index within the width of that write (offset 0 for the low byte and 1 for the high byte of a two-byte store). On the third iteration, a single two-byte write supplies both bytes. On the fourth iteration, two separate write instructions supply one byte each.

### What the trace establishes

The eight native cases cover 13 branch decisions. The harness records the loaded words, status flags, and branch directions. Volcanica infers the memory-write instructions from the lifted IR, and the CPU trace checks the resulting values and branch decisions.

The comparison field indicates how the static trace compares with dynamic replay. A matched trace agrees on every observation and execution count. A contradiction means a known value, branch direction, or execution count disagreed.

A partial trace leaves a requested flag or load value uncertain. An unobserved trace contains only predictions. If the status is stopped, check the stop field for the missing evidence or analysis limit.

You should try the Bypass and Count Exhausted cases next. Bypass returns before reaching the comparison. Count exhausted reaches it twice and leaves through another exit. A branch can have a predictable outcome whenever it runs and still never execute for a particular input.

### Investigate without a recording

Use `--focus branch:HEX_RVA` for a local conditional branch with two modeled successors. Omit `--branch-cases` for static analysis. Volcanica reads the file offline.

In investigation.json, the path executing the extra one-byte write proves that the high byte alone puts the word at 256 or above. Even if the low byte is unknown, the exit branch still follows.

- Start with cases. Follow flag_sources to the instruction that supplied each input. A null known_condition leaves the choice open.
- Follow byte_sources back to the stores. At a join, match each incoming edge in memory_ssa to control.edges. Two paths can agree on a value even if different stores wrote it.
- Check branch.loop for the innermost loop. An iteration counts visits to its header. A single iteration can cross several blocks. Multiple entry points can leave the header unknown.

A contradiction rules out a path. A path that survives these checks can still be unreachable. See the [investigation guide](investigation.md) for the full path and evidence records.

## Follow the carry flag

CMP sets the carry flag (CF) when the unsigned left operand is smaller than the right operand. JAE jumps when CF is clear. On the fourth visit `259 < 256` is false. That clears CF and takes the exit.

Run investigate with `--focus cf` and open consumers in carry.json.

Look for two readers of `cmp r9w, 0x100`. LAHF saves a snapshot of the flags in AH. JAE reads carry to decide where execution goes. Both name the same producer. Their known_input fields are null because the comparison can give different answers on different visits.

You can identify the instruction that set a flag even when its value varies. The return cases in llm.json describe the flag at function exit. Instructions after the comparison can still change it.

### Read the restores

When a function saves flags, work backward from the instruction that uses them. A temporary carry can have a very different meaning from the carry that survives a restore.

LAHF saves CF in bit 0 of AH and auxiliary carry (AF) in bit 4. Bit 4 of AH is bit 12 of AX. That lets `bt ax, 12` copy the saved AF into CF.

Now `setb [rsp+offset]` writes that temporary carry to memory. As long as AH stays intact, SAHF restores the original CF from bit 0.

In carry.json follow bit_tests to the readers of BT and check restores[].known_cf for the restored value. An exact SETcc writer guarantees that the upper seven bits of its byte are zero. Its low bit can still be unknown.

For a concrete example of a known bit, consider a comparison of two copies of the same RDX. Neither copy can be below the other. SETB saves zero. If that bit reaches SAHF intact, a following ADC receives zero carry even when its sum is unknown.

Use producer.ssa to look up the evidence in cross_block.relations.proofs. Check cross_block.flag_copies when a direct call sits between the save and restore. A call can copy one flag into another. PUSHFQ and POPFQ also depend on any edits to the saved stack word.

## Read the function report

The branch explains one decision. For a view of the whole function, open target/carry/context.json. This is the static characterization report. It includes instructions outside the branch's dependencies.

Find the entry under images[0].functions. In this build word_loop has 24 instructions. One of them saves the flags with LAHF.

Start with status. A complete lift means Volcanica could represent the function in its intermediate representation (IR). Some values can still depend on inputs. A partial lift has gaps. An unlifted function can still have decoded instructions. For an unavailable entry, read the reason before comparing counts.

Start with folded_returns to see RAX at each return. A value such as `param(0x175a,rax)` comes from a block input. For a stack read, look in slots for the access width and signed offset from the entry stack pointer.

If the trace ends early, check frontiers. A memory target gives the address of the slot holding the destination. The classes and gadgets fields describe instruction patterns. They tell you little about the author's intent.

The pressure field estimates register demand before optimization. Look in rewrites to see which rules ran and how many definitions disappeared after cleanup.

Static single assignment (SSA) gives each definition its own ID. IDs are local to a function and can change during optimization. Compare instruction RVAs within the same build. A smaller SSA graph alone tells you neither how fast the program runs nor whether it can be recompiled.

For a standalone report, the [characterization tool](../examples/analysis/characterize.rs) accepts a hexadecimal entry RVA and image digest. Omit `--entry` to include all recorded and inferred entries. Its text output uses hexadecimal addresses. JSON stores numeric RVAs in decimal.

## Trace stack bytes across calls

The loop reserves 40 bytes. Its store at `[rsp+32]` therefore appears at entry RSP minus 8 in the report. Always check which stack pointer a displacement uses. For example, the fifth ordinary Windows x64 integer argument starts at entry RSP plus 40.

Now look at the word_barrier case in the branch test. This version inserts `call r10` between the stores and the reload. The harness never runs this entry natively. Replay stops at the unknown call. Even if the call returns with a balanced stack, the earlier stores alone cannot establish what the next load reads.

### Stack bytes written on both paths

Both branches write eight bytes. One starts at offset 0 and the other at offset 4. After the paths rejoin, the caller can rely on the bytes where the two writes overlap.

<p align="center">
  <img src="figures/write-ranges.svg" width="570" alt="The writes on both branches cover bytes 4 through 7.">
</p>

The black bar runs from offset 4 up to, but excluding, offset 8. Both branches wrote these four bytes. Their values may differ. A saved pointer anywhere in the twelve bytes could have been overwritten.

Within one path a write can supply a later read. At a join the compiler keeps guarantees shared by every normal return. It also tracks possible writes from every path, including those that never return.

When two arguments may point into the same object, the compiler maps their offsets back to the caller before combining effects. Even a one-byte overlap can invalidate an exact pointer. If the order of a read and a possible write is unknown, the read cannot prove that the earlier value survived.

The [frame contracts](../crates/codegen/src/framed/provenance.rs) and [object analysis](../crates/codegen/src/framed/objects.rs) apply these checks during compilation. A survey can explain an individual read even when the compiler still rejects the frame.

## Survey the image

When you don't know which function to inspect, start with the caller. A function might return a value in RAX while the caller only checks a flag. The survey finds those reads across the image.

The commands here use volcanica for the [built CLI](#reproduce-the-reports). Run `volcanica survey target/words.exe --out target/survey`. Choose a fresh output directory each time.

The survey includes runtime library code linked into words.exe. Expect many more entries than the two functions in the example. Use `--sha256` to pin an image. The worker count ranges from 1 to 8. Start with one for large images.

Open survey.txt at "Behavior at selected calls" and choose a call. A repeat means a branch leads back to that call.

Find the same event in behavior.json. Its evidence field points into survey.json where you can check the inputs, guards and memory reads. For counts across the image, use recovery.txt or recovery.json.

### Follow one result into a caller

An evidence pointer like `#/uses/12` means element 12 of the zero-based uses array. Each record describes the first read of one location after a call. A single call can produce several records.

Follow the evidence in this order.

1. Find the demand. Check demands for the registers and flags that callers read. In the selected use, look at the mask. A caller reading CH needs bits 8 through 15 of RCX. A known CH of 0x5a appears as 0x5a00 under mask 0xff00.
2. Read the result at that width. Compare propagation with consumed_bits. The whole register can be unknown even when every bit the caller needs is known.
3. Check the decision. In caller_predicates the name post.rax means RAX immediately after the call. Read taken_if and then outcome. For a conditional move, behavior.selections can identify the chosen operand even when its value is symbolic.
4. Check the conditions. In propagation.choices a null direction keeps both arms open. A caller can select one arm by supplying a known input. Each inner condition applies only within its parent arm.

For example, suppose one path returns 7 and another returns the result of an unresolved call. The survey might show `select(entry.zf, 0x7, after_call(0x1029).rax)`. If the caller sets ZF, you have an answer for that caller. The other path remains open.

### Check the scope of a proof

A result can be valid only from a particular point in the program. Look at uses[].dependency_check before applying it to other calls.

A caller_entry proof covers every path from the caller's entry to this call. A call_block proof starts at the block that contains the call. Registers and memory are fresh inputs on each visit.

An inferred_leaf_block proof starts with the same local inputs but assumes an unverified leaf boundary. If the check is blocked, read the reason before relying on the result.

A survey can pass a known bit from a recorded direct callee back to its callers only when the bit agrees at every modeled normal return and the analysis covers the exits. return_feedback.events shows each round. Check pending for callers still waiting when the work limit was reached.

For a result that crosses several calls, follow composition to the child use_index. Bind the child's inputs at the start of its call block. Check its guards before using the result. An unknown register after a call stays unknown unless there is evidence that the callee preserved it.

### Where a call chain breaks

A nested call can break the chain. In survey.json, follow interprocedural.sites to targets or blocked. Stack offsets here use RSP just before the call. Check interprocedural.conditions for branches that rule out a return path and the order in which they occur.

If a value depends on an earlier call, look at computed_return and its guards. The return_edges field follows uses of RAX across jumps.

For a stack load, behavior.stack.caller_examples shows the caller bindings. The loop_examples field separates the first visit from later iterations. If a copy intervened, check library_effects. Under the declared memcpy contract each destination byte takes its earlier source value. Other bytes stay unchanged.

When replay fails, replay_blocked identifies the first missing dependency on each attempt. Check which function owns that state.

### Bounded scans

Consider a loop that stops at a zero element or when a count runs out. The [scan checker](../crates/ir/src/cross_call/scan.rs) requires separate eight-byte cells for the cursor and remaining count. Elements can be 1, 2, 4 or 8 bytes wide.

At visit i starting from zero, the cursor is `start + i × width` modulo 2⁶⁴. The count is `initial_count - i`. The loop checks the count first. A zero count exits without a load. A zero element also exits. Each continuing visit advances the cursor once and subtracts one from a nonzero count. That gives the same rule for the next visit and bounds the number of advances by the initial count.

Read the element from memory as it exists on that visit. The data can overlap either cell. Updating the cursor or count may change the next element. The final memory in ssa_scan_replay_v1 includes those updates. Any later loads or stores still run in order.

The [forward copy](../crates/ir/src/cross_call/scan_copying.rs) and [indexed search](../crates/ir/src/cross_call/scan_indexed.rs) checks have their own rules. A copy can change a future source byte. An indexed search adds the range start and size at 32 bits before widening the upper bound. Assuming a wider addition can change which keys match.

## Measure recovery

Read survey/recovery.txt first. The strict count includes an entry only if the survey can explain every output a caller reads. A function with no recorded demand stays outside that count. The report also separates functions that only preserve their inputs.

### Recovery grades

An Answered read has a value, expression or direction with no reported limitation. The value may simply be preserved. A Partial answer still depends on an assumption or incomplete analysis. A Fragment explains only some bits or cases.

Open means none of the requested bits have an answer. Unavailable means the survey lacked a projection, summary or return to examine.

The reach counts measure how much the survey can explain about reads in the caller. In one build of words.exe the survey found 336 projected reads.

The survey could explain something about 68 of those reads. Of these, 11 were closed. Replay checked all requested bits along every required route to the call and through a normal return. A closed result can still be symbolic.

The other 268 reads had no value explanation. The survey may still have identified some of their dependencies.

The 11 closed reads are already part of the 68 touched reads. Reads without a projection fall outside this total. Keep these figures separate from the [SSA recompilation benchmark](../README.md#benchmarks), which measures bytes of code.

### Compare two runs

Reuse the exact same image. Rebuilding the fixture can change its digest. After an analysis change, run a fresh survey and compare it with the saved baseline.

```text
volcanica survey target/words.exe --out target/after
volcanica recovery target/after/survey.json --out target/comparison --baseline target/survey/recovery.json --fail-on-regression
```

Open changes.json to inspect lost answers or conflicting bits. You can pass multiple survey.json files to recovery if the baseline covers the same image digests. Rescoring reads the saved evidence. Only a new survey runs the SSA checks again.

## Check relocation

A two-byte jump at 0x1000 skips six bytes to reach 0x1008. Moving the function to 0x3000 puts the target at 0x3008.

<p align="center">
  <img src="figures/relocation.svg" width="570" alt="The original jump reaches 0x1008. After relocation the same displacement reaches 0x3008.">
</p>

The displacement stays the same because the processor still counts six bytes from the end of the jump. A reference to data that stays behind needs a fresh calculation.

Try the structural check on the loop. This check uses the decoded instructions and block graph even when SSA lifting is incomplete.

```text
volcanica structural target/words.exe --entry word_loop --at 0x1000000
```

The example places an extra copy at RVA 0x1000000. For another function choose an RVA beyond SizeOfImage with the same low four bits as the original entry. Keep the original image and its metadata mapped.

In this loop all five direct jumps stay inside the function. Each target moves by the same distance as its branch. The relative displacements still work. That's why changed can be zero even though the fragment has moved.

A local branch moves with its target. Block offsets and instruction lengths stay fixed. An external branch or RIP-relative data reference still points to the original address, so the new displacement must fit the old encoding.

A retained instruction keeps its form even if the displacement changes. An indirect transfer can pass the check while its runtime destination remains unknown.

Look in fragment.runtime for the proposed runtime function record. Inferred frameless functions have no such record.

Volcanica decodes the copy at its new address and checks each instruction against the intended result. It rejects changes outside the allowed displacement fields. The command leaves the executable alone. Installing a copy would also require memory allocation, updates to incoming edges and registration of unwind data.

### When a layout check stops

#### A gap in the graph

Look at ir.disconnected and ir.table_roots. An export, direct transfer or bounded switch can reveal another block. A destination must have independent evidence of an instruction boundary. Two disconnected fragments cannot validate each other.

#### A jump table

Check dispatch_proofs for the index bound and its source. A guard or mask can bound the table without proving which case runs. The copy still reads the original table.

#### Exception handling

Check exception_table.ranges for protected intervals and landing pads. Supported Windows GNU x64 handlers use relative tables and unchanged instruction offsets. The copy reuses the original unwind data. Opaque handlers and chained records fall outside this contract.

The [SDK](architecture.md) exposes the fragment bytes through `Image::new(&analyzer)?.lift(entry)?.relocate(destination)?` in volcanica_sdk::codegen::structural. Use the [backend contract](backend-contract.md) for the separate SSA recompilation checks.

### Comparing layouts

Compare the same image digests and ranges. A different rejection reason alone adds no coverage. Check that previously accepted fragments keep their bytes. Report structural coverage separately from SSA coverage because the two checks make different guarantees.

## Reproduce the reports

Build the CLI and the repository's test program from the project root. The commands above use volcanica as shorthand for `.\target\debug\volcanica.exe`.

```text
cargo build --locked --bin volcanica
g++ -std=c++17 -O2 -static tests/native/branch.cpp tests/native/branch.S -o target/words.exe
.\target\debug\volcanica.exe investigate target/words.exe --entry word_loop --focus cf --out target/carry
```

To replay the loop, run `cargo test --locked --test branches`. The [test harness](../tests/branches.rs) shows how to attach an image digest and submit the recorded cases with `--branch-cases`. For a static investigation, take the branch instruction's RVA from target/carry/carry.json and use it in `--focus branch:HEX_RVA`.

## Reference limits

If analysis stops at one of these limits, the result remains unresolved.

### Branch replay

A case file can hold 16 cases in 1 MiB. Bind it to image_sha256, entry_rva and branch_rva as in the branch test. Each case allows 20,000 steps per IR version and 64 branch visits. Each decision can depend on 64 loads. The overall limit is 100,000 dependency visits per case.

Replay stays in the root function. Entry RSP is 0x10008. Scratch memory covers 4 KiB below it, 32 bytes at RSP + 8 and 512 bytes at 0x20000. Missing inputs start unknown.

### Calls and switches

Borrowed object analysis stops at 128 blocks, 256 binding states or 2,048 instruction visits. Contracts cover up to 1,024 distinct bytes and three nested call edges. Return feedback allows 8,192 caller revisits or two million root instructions.

Switch recovery reads up to 16,384 signed 32-bit entries per read-only table. Rebuilding stops at eight rounds, 512 tables or 65,536 combined roots.

## Inspect incomplete functions

The `ssa_analysis` example reads a PE file offline and writes one JSON object per runtime or inferred range. In PowerShell, replace `example.dll` with the input path and choose a fresh output name for the FH3 report.

```powershell
$image = "example.dll"
$digest = (Get-FileHash -Algorithm SHA256 -LiteralPath $image).Hash.ToLowerInvariant()
cargo run --release --locked --example ssa_analysis -- $image --sha256 $digest --fh3 fh3.json
```

Use `--entry 0x1000 --detail` with an exact entry RVA to inspect one graph. Each byte belongs to a decoded instruction, a recognized instruction with unknown effects, or an unvisited interval. An unknown effect stops that path. Another fragment needs its own entry evidence. On an analysis error the entire range counts as unvisited. Only `ssa_scale` measures recompilation coverage.

The optional FH3 report groups fragments by their shared exception descriptor and checks parent links, table permissions, possible writes and unresolved references. A scan without a direct store cannot establish that writable tables stay unchanged.

Add `--fh3-identity` to check whether Volcanica can re-encode each affected range byte for byte at its original address. The `fh3_identity` field records either an error or a `source_only` result with the byte count, SHA-256 digest, root and descriptor RVAs, and block and instruction counts. This check requires the original image and leaves writable exception tables live. It does not authorize relocation or increase movable coverage.

For a compiled body with `FixedBody.aligned_contract`, offsets in that contract use RSP **after** dynamic alignment. The result requires the same entry RSP and matching external call effects during replay. Check `pointers` for arguments into the private stack area and `paired_reads` for loads whose values must agree after a call. These loads do not establish that the callee initialized the bytes.

Add `--mixed` to inspect rejected reads that could use either a stack address or an external pointer. For a hypothetical external allocation, `--readable 8192` reports the index interval that fits both alternatives. A missing index bound or missing extent leaves the proof open. These options never authorize emission.
