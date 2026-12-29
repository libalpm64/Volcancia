# Native differential validation

Run the pilot from a trusted Volcanica checkout on Windows x64 with the GNU Rust toolchain, GCC, G++, Python 3 and the locked Cargo dependencies already cached.

```powershell
py -3 -B examples/benchmarks/execution.py
```

Add `--release` to use Cargo's optimized release profile. The runner takes no image path. It builds and runs the repository's own fixtures in temporary directories. It prints a fresh directory under `target` with a Markdown report, a JSON evidence file, the toolchain and source identity, and the test log. On failure, inspect the log in that directory. Missing, duplicated or contradictory results fail the run. The static corpus is outside this command.

## Per-function view

Open `functions.md` in the run directory for one row per selected function. The pilot invokes the [offline functions command](cli.md#compare-functions-offline) on the original fixture bytes while each temporary image exists. It joins those probes to the observed routes in `functions.json` by source SHA-256 and entry RVA. The file includes the individual functions and each participant in the cross-function programs. Program observations repeat across participants and remain separate from individual-function agreement. The range compiler may choose a different backend path from a focused emission test. A successful static probe does not count as a successful execution.

## Read the five measurements separately

| Measurement | Unit and interpretation |
|---|---|
| Discovery | Selected fixture functions whose entry and control flow were recovered. These are known targets, so this cannot estimate how many unknown functions were missed. |
| Structural | Selected functions for which a structural copy was emitted and linked. The source image stays mapped. A retained instruction is recorded separately. |
| SSA | Verified IR and emitted code are separate stages. A verified loop can still lack an encoding. A paired memory read retains its conditions even when all native comparisons agree. |
| Execution | Targets run, input counts, held-out subset and observed path categories for each route. A category such as outward propagation describes an observable outcome, not every internal edge. |
| Agreement | Matching observations divided by actual comparisons for each route. No execution means no match count. Keep interpreter comparisons separate from linked native runs. |

A single invocation of a target counts once. A loop may produce several branch events. Two callers invoking the same leaf count as two invocations. The large partial-write sweep would dominate a pooled percentage, so inspect the per-function rows.

## Cases and controls

- [Exception frames](../tests/structural.rs) compare the original with independently linked structural and SSA copies of the same selected C++ or Rust frame. Both routes reuse layout information. The test verifies emitted bytes and unwind records, the selected address, returned value, cleanup count and whether handling crossed the outer catch. Modes 0, 1 and 2 exercise normal return, local handling and propagation. The second sequence uses two held-out values, -7 and the maximum signed 32-bit integer. It also repeats exception modes 2, 1 and 2. The language runtimes and callees remain in place.
- [Partial stack write](../tests/independent/partial.rs) uses two callers that prepare the home slot differently. Each crosses all 256 replacement bytes with two deterministic seed streams, one reserved for validation. Both callers invoke each linked target. The interpreter starts at the leaf with the corresponding incoming bytes. The checks compare the return register and the caller's memory independently. The earlier 65,536-input control remains separate.
- [Word loop](../tests/branches.rs) uses three development and six held-out input pairs covering zero iterations, count exhaustion and early exit. It compares all 80 output bytes, including guards, recorded words, six defined flag values per decision and branch directions. Both structural and SSA copies must encode the original `LAHF` and match the native output on all nine inputs.
- **Observation control.** The loop driver also builds a temporary variant with `LAHF` replaced by `NOP`. The test verifies the one-byte difference in the selected function. It compares every output byte between the reduced native and reduced SSA versions. Only the cross-variant comparison excludes the sampled AH byte at each visited record. This diagnostic cannot establish support for the original instruction.
- **Negative controls.** A deliberately altered flag must produce a contradiction. A shifted branch site must fail validation. The unknown indirect call must stop replay before a decision and is never invoked natively. Separate controls change return values, memory, cleanup counts and exception propagation.

## Integer batch and mixed executable

The [batch test](../tests/independent/differential.rs) uses the [integer assembly fixtures](../tests/native/integer.S). The [manifest](../tests/native/pilot.txt) lists the selected functions. All 63 functions must compile and run through SSA. The `|structural` marker pins 12 functions to structural copies in the mixed executable only. This preserves the checkpoint 143 comparison as SSA support expands.

Each function receives the same 16 boundary pairs and 64 held-out pairs from a fixed generator. The interpreter checks original and optimized IR. Native callers record RAX, [defined flag bits](../tests/native/flags.rs) and all 32 bytes of the Win64 home area, initialized to `0xa5`. These checks include unchanged bytes. The observer samples flags after return, outside the selected function. Negative controls change the result, carry bit and last home byte. The same carry change must be ignored when the shift count makes it undefined.

The compact emitter handles register rotates through carry and checks dividend preparation before byte and word division. Locked stack updates require aligned, initialized slots. For signed bit indices the emitter uses a mask and bias in the same block to bound every touched word within initialized home space. A frame release through RBP must restore the expected stack position on every incoming path. The [negative tests](../tests/independent/differential.rs) exercise missing or inconsistent proofs.

The driver links three executables against the original fixture. Before execution it checks each active wrapper's call destination, generated bytes and runtime function record. SSA copies also undergo unwind validation.

| Executable | Function selection |
|---|---|
| Structural | Relocate each selected body into the new section. |
| SSA | Call the independently emitted body for every function. |
| Mixed | Link 51 SSA bodies alongside the 12 designated structural copies. Check the backend per function. |

Mixed runs cover the integer batch only. The driver calls each function separately, so the results cannot establish behavior across calls between rebuilt functions. The same inputs appear on several routes. Avoid adding route totals together or treating a structural copy as successful SSA emission.

## Calls between generated functions

The cross-function report counts one top-level invocation per input and keeps these programs separate from the individual-function totals. Each program has a native reference and two mixed links. The entry function uses SSA in one link and structural relocation in the other. The next function uses the opposite backend. Both links reuse the same inputs, including the held-out partition.

| Program | Inputs per link | Held out | Observations |
|---|---:|---:|---|
| [Nested direct calls](../tests/independent/cross_calls.rs) | 80 | 64 | Three functions exchange a Win64 fifth argument and modify a guarded four-word buffer. The test checks both call destinations, the returned register, each word and the stack contracts. Offline controls shorten each argument write. |
| [Indirect recursion](../tests/independent/cross_indirect.rs) | 68 | 34 | Two functions alternate through a fixed callback table. Four sweeps cover depths 0 through 16. The driver checks the return value, path, guards and 544 indirect targets per link before normalizing addresses. Results depend on the supplied pair of callbacks and valid trace buffer. |
| [C++ exceptions](../tests/structural/cross_eh.rs) | 8 | 4 | Two rebuilt frames exercise normal return, an inner catch, an outer catch and propagation into the native driver. Markers record the actual callers. Both cleanups must run once in the expected order. |

The fixture linkers bind specific calls and check the linked bytes, destinations and unwind records. Original code, runtime helpers and required metadata remain mapped. These tests exercise known source-built programs. They do not establish general indirect target recovery, arbitrary exception support or a production linker. The report rejects disconnected calls, aliased functions, incorrect backend labels and changes to input or observation digests. Inspect `detail.edges` in the JSON for the caller, call site and callee addresses.

## Investigate a failure

Keep the recorded source digest, compiler versions, image hashes, input identity and failing case. First compare native observations with the interpreter, then inspect the first changed trace event or output byte. If the interpreter agrees and a linked copy differs, check its emitted bytes, selected address, bindings and unwind data. If no copy was emitted, record the earliest missing evidence. Never count a stopped case as agreement or use a passing trace to remove an unresolved compiler obligation.
