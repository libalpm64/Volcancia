# Analyzing a Windows x64 binary

A loop exits when a word in memory reaches 256. The counter starts at zero and goes up by one. How many times do you expect the loop to run?

<p align="center">
  <img src="figures/branch-count.svg" width="500" alt="The loop reads 0, 1, 2 and then 259. The fourth read crosses the threshold of 256.">
</p>

The loop exits on the fourth comparison. To find out why, we'll follow the two bytes that make up the word. Then we'll see what changes when a call comes between the store and the load.

| Question | Start here |
| --- | --- |
| Why did the loop exit? | [Trace the branch](#trace-the-branch) |
| Which instruction set the carry flag? | [Follow the carry flag](#follow-the-carry-flag) |
| What else happens in this function? | [Read the function report](#read-the-function-report) |
| Which store supplied a byte? | [Trace stack bytes across calls](#trace-stack-bytes-across-calls) |
| Which results do callers use? | [Survey the image](#survey-the-image) |
| How much could Volcanica explain? | [Measure recovery](#measure-recovery) |
| Can the function move without changing its layout? | [Check relocation](#check-relocation) |

## Build the example

Use the [source checkout](../README.md#usage) on Windows x64 with Rust and MinGW-w64. Run the branch test from the project root.

```text
cargo test --locked --test branches
```

The [test](../tests/branches.rs) builds a [small native program](../tests/native/branch.cpp) that records the CPU's decisions. Volcanica interprets the [assembly](../tests/native/branch.S) independently. The test compares the two results and discards the temporary files.

To generate the static reports on your machine, use the [reproduction steps](#reproduce-the-reports) at the end.

An RVA is an address relative to the image base. Use RVAs from the build you're analyzing. Check the image SHA-256 before combining reports.

## Trace the branch

Compare the last two visits in the **Four visits** test. The low byte increases by one as expected. What happened to the high byte?

<p align="center">
  <img src="figures/branch-word.svg" width="570" alt="The low byte advances from 02 to 03 while the high byte changes from 00 to 01. The comparison changes from below 256 to above it.">
</p>

When `DL` equals 3, the processor executes the extra byte store at `[rsp+33]`. That byte contributes 256 to the word. The low byte at `[rsp+32]` still contributes 3.

<details>
<summary>See the instructions and the two writers in the trace</summary>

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

In the **Four visits** case of `word_loop/branch.json`, compare `events[2].loads[0].bytes` with `events[3].loads[0].bytes`.

Each `writer` identifies the store by its RVA and visit number. The `offset` selects a byte within the store. On the third visit one store supplies both bytes. On the fourth visit two stores contribute.

</details>

### What the trace establishes

The eight native cases cover 13 branch decisions. The harness records the words, status flags and branch directions. Volcanica infers the writers from the lifted instructions. The CPU trace checks the resulting values and decisions.

| `comparison` | How to read it |
| --- | --- |
| `matched` | The observations agree with replay, including the number of visits. |
| `partial` | A requested flag or load was unknown or ambiguous. |
| `contradiction` | A known value, direction or visit count disagreed. |
| `unobserved` | Only the interpreter's predictions are available. |
| `stopped` | Read `stop` to see where the interpreter ran out of evidence or reached a limit. |

Try **Bypass** and **Count exhausted** next. The first returns before the comparison. The second reaches it twice and leaves through another exit. A branch can have a predictable outcome whenever it runs and still never run for a particular input.

### Investigate without a recording

Use `--focus branch:HEX_RVA` for a local conditional branch with two modeled successors. Omit `--branch-cases` for static analysis. Volcanica reads the file offline.

In `investigation.json` the path with the extra store proves something useful. The high byte alone puts the word at 256 or above. The low byte can be unknown and the exit still follows.

- Start with `cases`. Follow `flag_sources` to the instruction that supplied each input. A null `known_condition` leaves the choice open.
- Follow `byte_sources` back to the stores. At a join, match each incoming edge in `memory_ssa` to `control.edges`. Two paths can agree on a value even if different stores wrote it.
- Check `branch.loop` for the innermost loop. An iteration counts visits to its header. A single iteration can cross several blocks. Multiple entry points can leave the header unknown.

A contradiction rules out a path. A path that survives these checks can still be unreachable. See the [investigation guide](investigation.md) for the full path and evidence records.

## Follow the carry flag

`CMP` sets the carry flag (CF) when the unsigned left operand is smaller than the right operand. `JAE` jumps when CF is clear. On the fourth visit `259 < 256` is false. That clears CF and takes the exit.

Run `investigate` with `--focus cf` and open `consumers` in `carry.json`.

Look for two readers of `cmp r9w, 0x100`. `LAHF` saves a snapshot of the flags in AH. `JAE` reads carry to decide where execution goes. Both name the same producer. Their `known_input` fields are null because the comparison can give different answers on different visits.

**Knowing who set a flag and knowing its value are separate results.** The return cases in `llm.json` answer a third question about the flag at function exit. Later instructions can change it again.

### Read the restores

When a function saves flags, work backward from the instruction that uses them. A temporary carry can have a very different meaning from the carry that survives a restore.

| Instruction | Where the bit goes |
| --- | --- |
| `lahf` | Saves CF in bit 0 of AH and auxiliary carry (AF) in bit 4 of AH. |
| `bt ax, 12` | Copies the saved AF into CF because bit 12 of AX is bit 4 of AH. |
| `setb [rsp+offset]` | Writes the temporary carry to a byte. |
| `sahf` | Restores CF from bit 0 of AH if the saved byte is intact. |

Here the stored byte represents AF. The restored carry comes from the original CF. In `carry.json` follow `bit_tests` to the readers of `BT` and check `restores[].known_cf` for the restored value. An exact `SETcc` writer guarantees that the upper seven bits of its byte are zero. Its low bit can still be unknown.

For a concrete example of a known bit, consider a comparison of two copies of the same RDX. Neither copy can be below the other. `SETB` saves zero. If that bit reaches `SAHF` intact, a following `ADC` receives zero carry even when its sum is unknown.

Use `producer.ssa` to look up the evidence in `cross_block.relations.proofs`. Check `cross_block.flag_copies` when a direct call sits between the save and restore. A call can copy one flag into another. `PUSHFQ` and `POPFQ` also depend on any edits to the saved stack word.

## Read the function report

The branch explains one decision. For a view of the whole function, open `target/carry/context.json`. This is the static characterization report. It includes instructions outside the branch's dependencies.

Find the entry under `images[0].functions`. In this build `word_loop` has 24 instructions. One of them saves the flags with `LAHF`.

Start with `status`. A complete lift means Volcanica could represent the function in its intermediate representation (IR). Some values can still depend on inputs. A partial lift has gaps. An unlifted function can still have decoded instructions. For an unavailable entry, read the reason before comparing counts.

| Field | What to look for |
| --- | --- |
| `slots` | Stack reads and writes grouped by width and signed offset from the entry stack pointer. |
| `folded_returns` | RAX at each return. A value like `param(0x175a,rax)` comes from a block input. |
| `frontiers` | Where analysis stopped. A memory target gives the address of the slot that holds the target. |
| `classes` and `gadgets` | Instruction patterns. A pattern alone tells you little about the author's intent. |
| `pressure` | Register demand before optimization. |
| `rewrites` | Which rules fired and how many SSA definitions disappeared after cleanup. |

Static single assignment (SSA) gives each definition its own ID. IDs are local to a function and can change during optimization. Compare instruction RVAs within the same build. A smaller SSA graph alone tells you neither how fast the program runs nor whether it can be recompiled.

For a standalone report, the [characterization tool](../examples/analysis/characterize.rs) accepts a hexadecimal entry RVA and image digest. Omit `--entry` to include all recorded and inferred entries. Its text output uses hexadecimal addresses. JSON stores numeric RVAs in decimal.

## Trace stack bytes across calls

The loop reserves 40 bytes. Its store at `[rsp+32]` therefore appears at **entry RSP minus 8** in the report. Always check which stack pointer a displacement uses. For example, the fifth ordinary Windows x64 integer argument starts at entry RSP plus 40.

Now look at the `word_barrier` case in the branch test. This version inserts `call r10` between the stores and the reload. The harness never runs this entry natively. Replay stops at the unknown call. Even if the call returns with a balanced stack, the earlier stores alone cannot establish what the next load reads.

### Which bytes survive a call?

Suppose a function writes eight bytes on either branch. The first branch starts at offset 0 and the second starts at offset 4. Which bytes can the caller safely read after both paths rejoin?

<p align="center">
  <img src="figures/write-ranges.svg" width="570" alt="The writes on both branches cover bytes 4 through 7.">
</p>

The black bar runs from offset 4 up to, but excluding, offset 8. Both branches wrote these four bytes. Their values may differ. A saved pointer anywhere in the twelve bytes could have been overwritten.

Within one path a write can supply a later read. At a join the compiler keeps guarantees shared by every normal return. It also tracks possible writes from every path, including those that never return.

When two arguments may point into the same object, the compiler maps their offsets back to the caller before combining effects. Even a one-byte overlap can invalidate an exact pointer. If the order of a read and a possible write is unknown, the read cannot prove that the earlier value survived.

The [frame contracts](../crates/codegen/src/framed/provenance.rs) and [object analysis](../crates/codegen/src/framed/objects.rs) apply these checks during compilation. A survey can explain an individual read even when the compiler still rejects the frame.

## Survey the image

When you don't know which function to inspect, start with the caller. A function might return a value in RAX while the caller only checks a flag. The survey finds those reads across the image.

The commands here use `volcanica` for the [built CLI](#reproduce-the-reports). Run `volcanica survey target/words.exe --out target/survey`. Choose a fresh output directory each time.

The survey includes runtime library code linked into `words.exe`. Expect many more entries than the two functions in the example. Use `--sha256` to pin an image. The worker count ranges from 1 to 8. Start with one for large images.

| File | Use it to |
| --- | --- |
| `survey.txt` | Find a call under **Behavior at selected calls**. A repeat is a branch back to that call. |
| `behavior.json` | Find a caller event and follow its `evidence` pointer into `survey.json`. |
| `survey.json` | Check the inputs, guards and memory reads behind a result. |
| `recovery.txt` and `recovery.json` | Count the questions the survey could answer. |

### Follow one result into a caller

An evidence pointer like `#/uses/12` means element 12 of the zero-based `uses` array. Each record describes the first read of one location after a call. A single call can produce several records.

Follow the evidence in this order.

1. **Find the demand.** Check `demands` for the registers and flags that callers read. In the selected use, look at the mask. A caller reading CH needs bits 8 through 15 of RCX. A known CH of `0x5a` appears as `0x5a00` under mask `0xff00`.
2. **Read the result at that width.** Compare `propagation` with `consumed_bits`. The whole register can be unknown even when every bit the caller needs is known.
3. **Check the decision.** In `caller_predicates` the name `post.rax` means RAX immediately after the call. Read `taken_if` and then `outcome`. For a conditional move, `behavior.selections` can identify the chosen operand even when its value is symbolic.
4. **Check the conditions.** In `propagation.choices` a null direction keeps both arms open. A caller can select one arm by supplying a known input. Each inner condition applies only within its parent arm.

For example, suppose one path returns 7 and another returns the result of an unresolved call. The survey might show `select(entry.zf, 0x7, after_call(0x1029).rax)`. If the caller sets ZF, you have an answer for that caller. The other path remains open.

### Check the scope of a proof

A result can be valid only from a particular point in the program. Look at `uses[].dependency_check` before applying it to other calls.

| Scope | Starting point |
| --- | --- |
| `caller_entry` | The caller's entry. All paths to this call must be covered. |
| `call_block` | The block containing the call. Incoming registers and memory are fresh inputs on each visit. |
| `inferred_leaf_block` | The same block-local inputs with an assumed leaf boundary. The target is still unverified. |
| `blocked` | A prerequisite failed. Check the reason before following the result further. |

A survey can pass a known bit from a recorded direct callee back to its callers only when the bit agrees at every modeled normal return and the analysis covers the exits. `return_feedback.events` shows each round. Check `pending` for callers still waiting when the work limit was reached.

For a result that crosses several calls, follow `composition` to the child `use_index`. Bind the child's inputs at the start of its call block. Check its guards before using the result. An unknown register after a call stays unknown unless there is evidence that the callee preserved it.

<details>
<summary>Where to look when a call chain breaks</summary>

| Question | Evidence in `survey.json` |
| --- | --- |
| Did a register or stack byte survive a nested call? | Follow `interprocedural.sites` to `targets` or `blocked`. Offsets use the stack pointer immediately before the call. |
| Can the caller exclude one of the callee's return paths? | Check `interprocedural.conditions` for the conflicting branch and the ordered path to the call. |
| Does the result still depend on an earlier call? | Read `computed_return` and its guards. `return_edges` follows RAX uses across jumps. |
| Could a copy have changed a later stack load? | Check `library_effects`. A byte inside the destination range takes the earlier source byte under the declared `memcpy` contract. Other bytes keep their previous value. |
| Which write reached a stack load? | `behavior.stack.caller_examples` shows caller bindings. `loop_examples` separates the first visit from later iterations. |
| Why did replay stop? | `replay_blocked` records the first failed dependency for each attempt. Check whether the missing state belongs to the caller or callee. |

</details>

### Bounded scans

Consider a loop that stops at a zero element or when a count runs out. The [scan checker](../crates/ir/src/cross_call/scan.rs) requires separate eight-byte cells for the cursor and remaining count. Elements can be 1, 2, 4 or 8 bytes wide.

At visit `i` starting from zero, the cursor is `start + i × width` modulo 2⁶⁴. The count is `initial_count - i`. The loop checks the count first. A zero count exits without a load. A zero element also exits. Each continuing visit advances the cursor once and subtracts one from a nonzero count. That gives the same rule for the next visit and bounds the number of advances by the initial count.

**Read the element from memory as it exists on that visit.** The data can overlap either cell. Updating the cursor or count may change the next element. The final memory in `ssa_scan_replay_v1` includes those updates. Any later loads or stores still run in order.

The [forward copy](../crates/ir/src/cross_call/scan_copying.rs) and [indexed search](../crates/ir/src/cross_call/scan_indexed.rs) checks have their own rules. A copy can change a future source byte. An indexed search adds the range start and size at 32 bits before widening the upper bound. Assuming a wider addition can change which keys match.

## Measure recovery

Read `survey/recovery.txt` first. The strict entry count asks whether **every output that a caller reads** has an answer. A function with no recorded demand stays outside that count. The report also separates functions that only preserve their inputs.

For an individual read the grade describes how much of the value is known.

| Grade | What you have |
| --- | --- |
| Answered | A constant, expression, preserved value or direction with no reported limitation for this question. |
| Partial | A candidate answer that depends on an assumption or incomplete analysis. |
| Fragment | A few relevant bits or an answer for only some cases. |
| Open | No answer for the bits the caller uses. |
| Unavailable | The necessary projection, summary or return is missing. |

The separate **reach** counts ask how far the evidence goes for reads projected into the caller. In one build of `words.exe` the survey found 336 projected reads.

| Measure | Example | Interpretation |
| --- | ---: | --- |
| Closed | 11 | Replay checked the requested bits on every required route to the call and through a normal return. The result can still be symbolic. |
| Touched | 68 | Some value explanation exists. **This includes the 11 closed reads.** |
| Unexplained | 268 | No value explanation yet. Some dependencies may be known. |

Here `68 + 268 = 336`. Adding the closed reads again would count them twice. Reads without a projection fall outside this total. Keep these figures separate from the [SSA recompilation benchmark](../README.md#benchmarks), which measures bytes of code.

### Compare two runs

Reuse the exact same image. Rebuilding the fixture can change its digest. After an analysis change, run a fresh survey and compare it with the saved baseline.

```text
volcanica survey target/words.exe --out target/after
volcanica recovery target/after/survey.json --out target/comparison --baseline target/survey/recovery.json --fail-on-regression
```

Open `changes.json` to inspect lost answers or conflicting bits. You can pass multiple `survey.json` files to `recovery` if the baseline covers the same image digests. Rescoring reads the saved evidence. Only a new survey runs the SSA checks again.

## Check relocation

A two-byte jump at `0x1000` skips six bytes. Its target is `0x1008`. If the function moves to `0x3000`, does the jump need a new displacement?

<p align="center">
  <img src="figures/relocation.svg" width="570" alt="The original jump reaches 0x1008. After relocation the same displacement reaches 0x3008.">
</p>

No. The jump and its target move by the same amount. The processor still counts six bytes from the end of the jump. A reference to data that stays behind needs a fresh calculation.

Try the structural check on the loop. This check uses the decoded instructions and block graph even when SSA lifting is incomplete.

```text
volcanica structural target/words.exe --entry word_loop --at 0x1000000
```

The example places an extra copy at RVA `0x1000000`. For another function choose an RVA beyond `SizeOfImage` with the same low four bits as the original entry. Keep the original image and its metadata mapped.

In this loop all five direct jumps stay inside the function. Each target moves by the same distance as its branch. The relative displacements still work. That's why `changed` can be zero even though the fragment has moved.

| Check | What to look for |
| --- | --- |
| Local branches | The target moves with the copied block. Block offsets and instruction lengths stay fixed. |
| External branches and RIP-relative data | The original target stays in place. A new displacement must fit the original encoding. |
| `retained` | The original instruction form was kept. Its displacement may still have changed. |
| `indirect` | The instruction was checked. Its runtime destination remains unknown. |
| `fragment.runtime` | A proposed runtime function record for the new range. Inferred frameless functions have no record. |

Volcanica decodes the copy at its new address and checks each instruction against the intended result. It rejects changes outside the allowed displacement fields. The command leaves the executable alone. Installing a copy would also require memory allocation, updates to incoming edges and registration of unwind data.

### When a layout check stops

- **A gap in the graph.** Look at `ir.disconnected` and `ir.table_roots`. An export, direct transfer or bounded switch can reveal another block. A destination must have independent evidence of an instruction boundary. Two disconnected fragments cannot validate each other.
- **A jump table.** Check `dispatch_proofs` for the index bound and its source. A guard or mask can bound the table without proving which case runs. The copy still reads the original table.
- **Exception handling.** Check `exception_table.ranges` for protected intervals and landing pads. Supported Windows GNU x64 handlers use relative tables and unchanged instruction offsets. The copy reuses the original unwind data. Opaque handlers and chained records fall outside this contract.

The [SDK](architecture.md) exposes the fragment bytes through `Image::new(&analyzer)?.lift(entry)?.relocate(destination)?` in `volcanica_sdk::codegen::structural`. Use the [backend contract](backend-contract.md) for the separate SSA recompilation checks.

### Comparing layouts

Compare the same image digests and ranges. A different rejection reason alone adds no coverage. Check that previously accepted fragments keep their bytes. Report structural coverage separately from SSA coverage because the two checks make different guarantees.

## Reproduce the reports

Build the CLI and the repository's test program from the project root. The commands above use `volcanica` as shorthand for `.\target\debug\volcanica.exe`.

```text
cargo build --locked --bin volcanica
g++ -std=c++17 -O2 -static tests/native/branch.cpp tests/native/branch.S -o target/words.exe
.\target\debug\volcanica.exe investigate target/words.exe --entry word_loop --focus cf --out target/carry
```

To replay the loop, run `cargo test --locked --test branches`. The [test harness](../tests/branches.rs) shows how to attach an image digest and submit the recorded cases with `--branch-cases`. For a static investigation, take the branch instruction's RVA from `target/carry/carry.json` and use it in `--focus branch:HEX_RVA`.

## Reference limits

These limits help explain a stopped analysis. Reaching a limit leaves the question open.

| Check | Limits |
| --- | --- |
| Branch case file | 1 MiB and 16 cases. Bind the file to `image_sha256`, `entry_rva` and `branch_rva` as in the branch test. |
| Branch replay | 20,000 steps per IR version per case. Up to 64 branch visits and 64 dependent loads per decision. The total dependency budget is 100,000 visits per case. |
| Replay memory | Entry RSP is `0x10008`. Scratch covers 4 KiB below it, 32 bytes at RSP + 8 and 512 bytes at `0x20000`. Missing inputs start unknown. Replay stays in the root function. |
| Borrowed objects | 128 blocks, 256 binding states and 2,048 instruction visits. Contracts cover up to 1,024 distinct bytes and three nested call edges. |
| Survey return feedback | 8,192 caller revisits or two million root instructions. |
| Structural switch recovery | 16,384 signed 32-bit entries per read-only table. Rebuilding stops at eight rounds, 512 tables or 65,536 combined roots. |
