# Verified scripts in Volcanica

Start with a question about a Windows x64 image. Choose the smallest scope that answers it and record exactly which behavior the tool checked. The same file extension, `.vc`, works for [existing expressions and rules](language.md) and for typed, indented functions. The language has its own parser. It does not execute Python.

## Run the lab

On Windows with PowerShell 7, Rust and x64 MinGW GCC, run this from the workspace root.

```powershell
pwsh -File examples/language/Run-Lab.ps1
```

The script builds the release CLI and a small [test DLL](../examples/language/flags.S). It prints a fresh directory under `target/vc-lab` containing the scripts, input, IR, JSON results and three COFF objects. It reads the DLL as data and checks its digest afterward. The native comparison links the strict and copy objects into a local test harness. The independent model object is kept separate. Use `-SkipBuild` with an up-to-date release CLI.

### How much of the function do you need?

| Question | Script operation | Evidence and limits |
| --- | --- | --- |
| What does this instruction read or write? | `img.decode(name)`, then `inspect(f.at(rva))` or `inspect(f.ops())` | Decoded boundaries and local semantics where available. Look at issues, unvisited bytes and unresolved edges. A local pattern knows nothing about values on preceding paths. |
| Does my own model run correctly on these inputs? | `verify(img.entry(name), model)` | Checks the entry exists and compares the model with its generated code. Original equivalence remains `not_checked`. |
| Does the original agree with my model? | `verify(img.lift(name), model)` or `--strict` on an entry binding | Requires a complete lift and the Win64 scalar leaf contract. Checks the original return against the model. The reported evidence distinguishes bounded comparison from the bitwise proof below. |
| Does this cleanup preserve behavior on the tested cases? | `verify(original, clean)` | Verifies SSA after each step and compares two lifted functions by bounded replay. Individual rewrite rules have their own proof checks. |
| Can I ship a separate object for my source? | `compile file.vc --out name.obj` | Checks the generated code before writing a standalone Win64 COFF object. A model-only object makes no claim about the original. |

Paths inside scripts are relative to the script. Select entries by export string or numeric relative virtual address (RVA). A model may also use `image "flags.dll"` and `@target(export="clear_flags", abi="win64")` or `@target(rva=0x1000, abi="win64")`. Add `--strict` to require the original lift with that syntax. No mode silently falls back from strict to model.

## One unsupported instruction, end to end

The test program clears the bits selected by a mask. Its first function originally decoded as `andn rax, rcx, rdx` followed by `ret`. The original lifter rejected the first instruction. The new semantics take the complement of the first source and intersect it with the second source. The lifter handles 32-bit zero extension and reads both operands before assigning the destination. It derives the sign and zero flags, clears carry and overflow, and leaves parity and auxiliary carry undefined.

The lab's `clear.vc` uses this reference model.

```python
img = Image("flags.dll")

def clear(mask: u64, flags: u64) -> u64:
    return (~mask) & flags

verify(img.lift("clear_flags"), clear)
```

With `$dir` set to the directory printed by the lab, run these from the workspace root.

```powershell
$vc = ".\target\release\volcanica.exe"
& $vc verify "$dir/clear.vc" --args '10,15' --json
& $vc compile "$dir/clear.vc" --strict --out "$dir/another.obj" --json
```

The answer is 5. For a single-block, same-bit expression using only parameters, constants, complement, AND, OR and XOR on both sides, each return bit depends only on the corresponding input bits. Four all-zero/all-one input pairs cover the truth table for each of 64 positions simultaneously. The verifier checks the subset before reporting `target.original_equivalence = all_inputs_bitwise_u64_return`. A deliberately wrong model using `mask & flags` fails even with the coincidentally matching input `0,0`. The lab records a counterexample in `counterexample.json` with a zero mask and all flag bits set. The model returns zero where the original returns all ones.

This proof covers the **lifted original and model return value**. Its assumptions include correct instruction semantics and the declared ABI. It does not prove every machine state, flag, memory effect or emitted byte. The generated code gets structural checks and bounded replay after re-lifting. For the general strict leaf case, look for `bounded_return_replay`. The native harness independently checks 65,536 mask pairs and 13 copy sizes, including the two adjacent sentinel bytes.

### When lifting stops

The second function deliberately retains an unsupported `BZHI`. Start with the [inspection](../examples/language/inspect.vc), then try the [independent model](../examples/language/model.vc).

```python
img = Image("flags.dll")
partial = img.decode("partial_example")
inspect(partial.ops())
```

```powershell
& $vc eval "$dir/inspect.vc" --json
& $vc verify "$dir/model.vc" --args '255,4' --json
& $vc verify "$dir/model.vc" --strict --json
```

Use the RVA from the inspection to narrow the last line to `inspect(partial.at(0x1009))` for the original lab layout. A different build may move the instruction. The model returns 15. The last command must fail while the instruction is unsupported. The lab also tests rejection during compilation and the absence of an output object. A future implementation of this instruction should update the negative fixture.

## Write and transform functions

* [total.vc](../examples/programs/total.vc) uses a helper, fixed array, assertion and contracts. The last function is the entry. Use typed declarations, reassignment, `if / elif / else`, `while`, unsigned `range(end)` or `range(start, end)`, and one final return. Range bounds are captured at entry to the loop. The iterator is read-only.
* [word_sum_indent.vc](../examples/queries/word_sum_indent.vc) shows a scalar `query` with symbolic inputs. Bind values with `eval ... --set a=3 --set b=4`.
* [custom_copy.vc](../examples/programs/custom_copy.vc) and [copy_and_hash.vc](../examples/programs/copy_and_hash.vc) show bounded byte access, widening, and an explicit trap. The latter returns the length and traps if the byte sum is zero. An entry precondition excludes inputs. A failed assertion, trap or postcondition fails verification.
* [compare.vc](../examples/language/compare.vc) applies a sequence of passes to a copy of the lifted function. Change the last line to `inspect(clean.ops())` and use `eval` to view the resulting definitions.

```python
img = Image("flags.dll")

def simplify(fn: Func) -> Func:
    fn.optimize_local_memory()
    fn.apply("cleanup.vc")
    fn.eliminate_dead_code()
    return fn

original = img.lift("clear_flags")
clean = simplify(original)
verify(original, clean)
```

Use `--args` for one scalar tuple or `--trials` for 1 through 4096 deterministic trials (64 by default). Check distinct input counts and precondition exclusions. Replay supplies deterministic guest bytes for buffers. CLI arguments never supply host pointers. Each `buf[u8, n]` uses its own runtime `u64` length. An entry accepts up to two buffers and requires `disjoint(dst, src)` for a pair. The 4096 in the older copy examples is an explicit source contract. See [dynamic_copy.vc](../examples/programs/dynamic_copy.vc) for a copy without that restriction. Native callers must provide live, accessible storage of the declared length. Bounds and address checks cannot validate host allocations.

Strict source comparison currently supports register-only Win64 leaves with up to four `u64` parameters and a `u64` result. Buffer models can be compiled separately. The script interface has no in-place patching, arbitrary external calls, live tracing, general obfuscation generator or relocated DLL emission.

## Dynamic buffer verification

The following program accepts the length at the call site. It checks address overflow, non-overlap and each unsigned subscript. Verification settings do not change the generated function signature or insert length ceilings.

```python
@require(disjoint(dst, src))
@ensure(result == n)
def dynamic_copy(dst: buf[u8, n], src: buf[u8, n], n: u64) -> u64:
    for i in range(n):
        dst[i] = src[i]
    return n
```

Run the examples from the repository root with the release CLI.

```powershell
$vc = ".\target\release\volcanica.exe"
& $vc verify examples/programs/dynamic_copy.vc --args 65536 --memory-budget 131072 --step-budget 1000000 --ir-step-budget 100000000 --json
& $vc verify examples/programs/sparse_byte.vc --args '1099511627776,1099511627775' --memory-budget 1 --json
& $vc compile examples/programs/dynamic_copy.vc --args 8193 --out target/dynamic_copy.obj
```

| Option for verify, compile and build | Default for buffer programs | Unit |
| --- | ---: | --- |
| `--memory-budget` | 1048576 | Distinct external byte addresses touched across all buffers, per interpreter and trial |
| `--step-budget` | 1000000 | Executed source statements per trial, including calls |
| `--ir-step-budget` | 32000000 | Lifted IR work units per execution, including block parameters, definitions and extra operation costs |

The model and IR each get their own sparse memory allowance. Unused bytes cost no entries. A repeated read or overwrite of the same byte counts once in each engine. A copy of N bytes touches 2N distinct addresses. The second example reads the end of a 1 TiB logical span using one byte of this budget. The logical byte budget excludes host data structure overhead and the verifier's fixed scratch stack. Local arrays, stack frames and explicitly populated dense analysis snapshots retain their independent limits. CLI guest addresses must fit in the simulated 64-bit address space.

Both engines begin with the same deterministic byte pattern. The comparison covers every offset the model accessed and every store the emitted code performed. Unwritten bytes retain the initial pattern. Use `--args` to select a specific extent. Generated trials use sample lengths and do not establish correctness for all data or sizes.

### Reading the evidence

`symbolic_bounds.accesses` describes source-level predicates proven on every incoming path. The analysis carries unsigned comparison facts through copies, intersects facts at joins and discards them on reassignment. It can justify a guarded access such as `data[n - 1]` when `n > 0`. The runtime checks remain in place.

`symbolic_bounds.loops` recognizes single-entry counted loops over immutable unsigned 64-bit parameter bounds, including `range(n)` and the equivalent simple `while`. With initialization at zero, the invariant is `0 <= i <= n`. The guard `i < n` ensures the final unit increment stays within range without wrapping. Every back edge decreases `n - i`. More complex control flow, strides or unknown bounds may produce `proven: false`. That means the property remains unproven. Replay may still pass for the sampled inputs. These facts cover the source accesses and induction variables only, independently of return equivalence.

For an explicit tuple, `execution.buffer_bytes`, `execution.model_steps` and `execution.ir_steps` show observed costs. Try `verify examples/programs/dynamic_copy.vc --args 10 --memory-budget 8 --json` to see the stop at `src[4]`. Exhaustion returns exit code 3 and reports `status: incomplete`, `reason: budget_exceeded`, resource, limit and location on stderr with `--json`. No object is published. A semantic mismatch or failed contract is a separate failure. Budget options affect the incremental build cache key.

## Where this helps

| Team or industry | Example question | Starting point |
| --- | --- | --- |
| Compiler and CPU tooling | Does a new lowering preserve operand order, width and flags? | Small assembly fixture, instruction tests, strict model and native checks |
| Binary analysis and legacy software maintenance | What can we recover from a partly understood export? | Decode first, then document inputs and missing semantics in a model |
| Defensive malware analysis and incident response | Which operations can be interpreted offline? | Inspect the decoded view and report unsupported instructions explicitly |
| Deobfuscation research | Does a simplification preserve the observed computation? | Proved local rules on a copy and differential replay |
| Software protection QA | Did an authorized transformation change an observable result? | Compare the same model against both builds and record evidence separately |
| Debugging, graphics and application QA | Which input first makes a result diverge? | Explicit inputs, contracts and a minimized regression fixture |
| Release engineering and supply-chain review | Which exact build and check produced this report? | Archive image and script hashes, CLI version, rule hashes and replay parameters |

## Using an LLM as a research assistant

1. Give it inspection JSON from a local test image. Require a list of observed facts, unsupported RVAs and assumptions about inputs. Keep unknown flags and missing paths explicit.
2. Ask it for a small typed reference function and at least one input that would distinguish two candidate explanations. For ANDN, swapping the operands yields 0 instead of 5 on `10,15`.
3. Run the CLI independently. Parse stdout only on success. With `--json`, runtime failures from `eval`, `verify` and `compile` produce `volcanica.diagnostic.v1` on stderr and a nonzero exit code. Argument parsing errors use the CLI's usual help text.
4. Require the final report to quote the evidence fields, including `whole_function_lifted`, `target.original_equivalence` or `comparison.evidence` as applicable. Never count a model-only success as recovered lift coverage. Save the smallest failing input as a regression test.
