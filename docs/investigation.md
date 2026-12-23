# Reading an investigation

Use `investigate` to answer one question about one function. Start with a return register. If the result contains an unresolved input, follow it back to the instruction that supplied it.

The [CLI walkthrough](cli.md#follow-a-result-through-direct-calls) builds a small example called `nested_sum`. Its first call adds the entry values of RCX and RDX. The next call adds RDX again. The report gives a formula for RAX under the assumption that both calls return normally.

## Choose a focus

| Question | `--focus` |
| --- | --- |
| What reaches the return register? | `rax` or a narrower view such as `eax` |
| What did an instruction read? | `before:HEX_RVA:REGISTER` |
| What did it produce? | `after:HEX_RVA:REGISTER` |
| Why did a branch jump? | [`branch:HEX_RVA`](analysis.md#trace-the-branch) |
| Which instructions used carry? | [`cf`](analysis.md#follow-the-carry-flag) |

Use the instruction RVA from the same build as the report. For a branch or call, inspect the state before the transfer or at the first instruction of the successor you care about.

## Read the evidence

Start with `llm.json`. Read each case's `form` alongside its `guards` and `requires`. A conditional expression is useful only when its prerequisites hold. Check `blockers` for missing evidence.

Open `investigation.json` for the full graph. Follow the selected output ID into `nodes` and work back through `inputs`. A forwarded load lists its writer as the final input. If several paths share a formula, start with `derived.inputs`. Use `origins` to match definitions across paths.

| File | When to open it |
| --- | --- |
| `context.json` | You need [whole-function counts](analysis.md#read-the-function-report) beyond the selected dependencies. |
| `behavior.json` and `behavior.txt` | You want the summary of an indirect transfer or a proved loop result when available. |
| `branch.json` | You supplied replay cases and want to compare individual decisions. |
| `carry.json` | You selected `cf` and want to trace a saved or restored bit. |

The compact view has a size budget. Check `omitted_cases`, `omitted_nodes`, `more_guards` and `more_blockers` before drawing conclusions. Use `--tokens` to adjust the budget from 1,500 to 64,000. The default is 2,000. The exporter estimates two UTF-8 bytes per token.

To reproduce a result, keep the image SHA-256 and entry RVA with the focus, layout and evidence ID. SSA IDs can change across builds.

## Trace a value at an instruction

Choose an instruction boundary in the root function. You can ask for a register, a subregister such as `ah`, a flag or a lane such as `ymm0q1`. The analysis ends at that point. A later branch cannot justify an earlier result.

- `subject.point` identifies the parent register and starting bit. Output bits start at zero even for AH.
- `cases[].lineage.producer` follows copies to the original definition. For a load assembled from several stores, inspect `byte_sources`.
- `value_mask` marks bits that can affect the result. `guard_mask` marks bits that can affect whether execution reaches it. A bit can do both.
- `lineage.inputs` separates function inputs from values at a boundary where tracking stopped. `transfers` lists store and load pairs with the longest gap first. The gap excludes both endpoints and any callee bodies.

The SDK returns a function and a `PointValue` from [`ir::lift_at_point`](../crates/ir/src/lift/point.rs). Keep them together. Asking for a previously unused input can change SSA numbering.

## What does a path prove?

Suppose the low byte of RCX passed an unsigned comparison against 5 and is strictly below 5. A later test of that same byte against 10 cannot take the greater-or-equal arm. The result still holds after a register copy or a reload from a proved stack writer. An intervening store through a pointer that could overlap the byte breaks that link.

Read `cases[].reasoning.checks` in execution order. Each check gives the numeric instruction RVA, the required outcome and the decision **before** adding the current condition. A null `known_condition` leaves the outcome open.

| Basis | Evidence |
|---|---|
| `known_bits` | Ordinary IR bit propagation fixed the result. |
| `identity` | The symbolic expression is constant for all values of its inputs. |
| `prior_conditions` | Earlier decisions rule out the opposite result. |
| `assumption` | The selected outcome becomes a requirement for later steps. |
| `limited` | The symbolic budget ran out. Ordinary bit propagation continues. |
| `after_contradiction` | A previous decision already excluded the path. |

`reasoning.extra_known_bits` is a mask of additional bits proved in `known_bits`. A fully determined result can appear as a constant in `form`. Follow the output node's input to inspect the expression. A conditional move can keep just its selected input and predicate when the predicate follows from the prefix at the move. Later conditions cannot justify that choice. The source IR and memory accesses stay intact.

## Loops and calls

A loop can reach one instruction several times with different values. Follow the incoming edge at the loop header. Separate the value on entry from updates on the back edge. A bound on the number of visits can rule out an exit on one iteration while leaving that exit possible later.

A direct call can have several return paths. Check `control.calls` for the callee's conditions and `cases[].call_conditions` for what the caller must supply. A `select` can combine two possible return values. If the caller rules out one path, only the other can contribute to the result.

An unresolved call can end an investigation even when the graph shows a continuation. Read `control.calls[block].stops` for the guard and nested call path. The [survey guide](analysis.md#follow-one-result-into-a-caller) explains how to check a particular read across a call.

## Interpret the limits

Each result assumes the selected site is reached without a fault. A structural path through the graph can still be impossible at runtime.

| Status | Meaning |
|---|---|
| `symbolic` | The expression is available in terms of inputs or symbolic reads under the stated assumptions. |
| `conditional` | The result is explained after a boundary provided execution reaches its continuation. |
| `unresolved` | A dependency of the selected site or its guards remains unknown. Follow the blocker IDs. |
| `contradicted` | A required condition conflicts with the facts available before it. No output bits are asserted. |
| `bounded` | A structural limit or loop ended exploration. Read `limits.path_limits` before using any result. |

The traversal keeps up to 32 open paths and tries at most 64 paths including contradictions. It stops at 256 predecessor edges, 4,096 pending predecessors or 500,000 units of definition work. Expressions longer than 220 bytes use a node reference. The node retains the inputs.
