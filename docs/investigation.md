# Reading an investigation

Use investigate to trace a return value through a function. Start with the register that holds the result. If the result contains an unresolved input, follow it back to the instruction that supplied it.

The [CLI walkthrough](cli.md#follow-a-result-through-direct-calls) builds a small example called nested_sum. Its first call adds the entry values of RCX and RDX. The next call adds RDX again. The report gives a formula for RAX under the assumption that both calls return normally.

## Choose a focus

Start with `--focus rax` for the return value. Choose eax if you only need the low 32 bits.

To see how one instruction changes a register, compare before:HEX_RVA:REGISTER with after:HEX_RVA:REGISTER. Use branch:HEX_RVA to [trace a decision](analysis.md#trace-the-branch) or cf to [follow the carry flag](analysis.md#follow-the-carry-flag).

Use the instruction RVA from the same build as the report. For a branch or call, inspect the state before the transfer or at the first instruction of the successor you care about.

## Read the evidence

Start with llm.json. Read each case's form alongside its guards and requires. A conditional expression is useful only when its prerequisites hold. Check blockers for missing evidence.

Open investigation.json for the full graph. Follow the selected output ID into nodes and work back through inputs. A forwarded load lists its writer as the final input. If several paths share a formula, start with derived.inputs. Use origins to match definitions across paths.

For [whole-function counts](analysis.md#read-the-function-report), open context.json. The behavior.json and behavior.txt reports summarize indirect transfers and any loop results the analysis could prove.

With replay cases, branch.json lets you compare decisions one at a time. If you chose cf, carry.json shows where the code saved or restored the bit.

The compact view has a size budget. Check omitted_cases, omitted_nodes, more_guards and more_blockers before drawing conclusions. Use `--tokens` to adjust the budget from 1,500 to 64,000. The default is 2,000. The exporter estimates two UTF-8 bytes per token.

To reproduce a result, keep the image SHA-256 and entry RVA with the focus, layout and evidence ID. SSA IDs can change across builds.

## Trace a value at an instruction

Choose an instruction boundary in the root function. You can ask for a register, a subregister such as ah, a flag or a lane such as ymm0q1. The analysis ends at that point. A later branch cannot justify an earlier result.

- subject.point identifies the parent register and starting bit. Output bits start at zero even for AH.
- cases[].lineage.producer follows copies to the original definition. For a load assembled from several stores, inspect byte_sources.
- value_mask marks bits that can affect the result. The guard_mask field marks bits that can affect whether execution reaches it. A bit can do both.
- lineage.inputs separates function inputs from values at a boundary where tracking stopped. The transfers field lists store and load pairs with the longest gap first. The gap excludes both endpoints and any callee bodies.

The SDK returns a function and a PointValue from [ir::lift_at_point](../crates/ir/src/lift/point.rs). Keep them together. Asking for a previously unused input can change SSA numbering.

## Evidence from earlier branches

Suppose the low byte of RCX passed an unsigned comparison against 5 and is strictly below 5. A later test of that same byte against 10 cannot take the greater-or-equal arm. The result still holds after a register copy or a reload from a proved stack writer. An intervening store through a pointer that could overlap the byte breaks that link.

Read cases[].reasoning.checks in execution order. Each check gives the numeric instruction RVA, the required outcome and the decision before adding the current condition. A null known_condition leaves the outcome open.

The basis tells you why a check succeeded. With known_bits, ordinary bit propagation settled the result. An identity holds for every input. With prior_conditions, earlier decisions ruled out the other outcome.

An assumption adds a requirement for the rest of the path. A limited check ran out of symbolic work but still tracks ordinary bits. If you see after_contradiction, an earlier decision already ruled out the path.

The reasoning.extra_known_bits mask identifies additional bits proved in known_bits. A fully determined result can appear as a constant in form. Follow the output node's input to inspect the expression. A conditional move can keep just its selected input and predicate when the predicate follows from the prefix at the move. Later conditions cannot justify that choice. The source IR and memory accesses stay intact.

## Loops and calls

A loop can reach one instruction several times with different values. Follow the incoming edge at the loop header. Separate the value on entry from updates on the back edge. A bound on the number of visits can rule out an exit on one iteration while leaving that exit possible later.

A direct call can have several return paths. Check control.calls for the callee's conditions and cases[].call_conditions for what the caller must supply. A select can combine two possible return values. If the caller rules out one path, only the other can contribute to the result.

An unresolved call can end an investigation even when the graph shows a continuation. Read `control.calls[block].stops` for the guard and nested call path. The [survey guide](analysis.md#follow-one-result-into-a-caller) explains how to check a particular read across a call.

## Interpret the limits

Each result assumes the selected site is reached without a fault. A structural path through the graph can still be impossible at runtime.

A symbolic result expresses the answer in terms of inputs or memory reads. A conditional result also requires execution to reach the continuation after a boundary.

For an unresolved result, follow the blocker IDs to the missing dependency. A contradicted path conflicts with an earlier fact and establishes no output bits. If the result is bounded, check limits.path_limits to see which loop or structural limit stopped the search.

The traversal keeps up to 32 open paths and tries at most 64 paths including contradictions. It stops at 256 predecessor edges, 4,096 pending predecessors or 500,000 units of definition work. Expressions longer than 220 bytes use a node reference. The node retains the inputs.
