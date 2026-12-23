# Volcanica analysis language

Volcanica scripts use the `.vc` extension. You can work with a formula on its own or inspect one function in a Windows x64 binary. Volcanica never runs or modifies the binary.

| Task | Command |
| --- | --- |
| [Evaluate a formula](#evaluate-a-formula) with known or symbolic inputs | `volcanica eval` |
| [Query one function](#start-with-a-question) in verified SSA form | `volcanica query` |
| [Prove a rewrite rule](#prove-and-apply-a-pass) and try it on a copy of the function | `volcanica pass` |
| Generate a checked x64 listing for a [formula](#compile-a-scalar-formula) or [program](#compile-a-program) | `volcanica compile` |

## Evaluate a formula

Run the commands from the repository root. Use `volcanica` on your `PATH` or substitute `.\target\release\volcanica.exe` after [building from source](../README.md#usage).

The [word sum example](../examples/queries/word_sum.vc) declares two 32-bit inputs. You can leave both unknown, bind one, or calculate a concrete result. No target image is needed.

```text
// These symbolic inputs can be supplied together or independently.
fn sum(a: u32, b: u32) -> u32 {
    return (a | b) + (a & b)
}

let a = symbolic<u32>("a")
let b = symbolic<u32>("b")
let original = sum(a, b)
emit { original, reduced: simplify(original) }
```

```text
volcanica eval examples/queries/word_sum.vc --check
volcanica eval examples/queries/word_sum.vc
volcanica eval examples/queries/word_sum.vc --set a=0
volcanica eval examples/queries/word_sum.vc --set a=0xffffffff --set b=2 --json
```

The unbound result shows the original formula and its reduction.

```text
original: u32 = ((a | b) + (a & b))
reduced: u32 = (a + b)
```

With `a=0` the sum simplifies to `b`. The last command adds 2 to the largest `u32`. Both versions wrap to `1`.

### Inputs and outputs

Declare each input at the top level with `symbolic<T>("name")`. Reusing a name refers to the same input and requires the same type. End the script with one `emit` record.

Pass a value with `--set`. You can use a decimal integer, a hex integer starting with `0x` or a boolean. The CLI rejects duplicate bindings, unknown names and values outside the declared range.

### Simplification

Volcanica evaluates constant expressions automatically. Use `simplify` when a value is still symbolic. It recognizes identities such as `a + 0` and the word sum above. It cannot prove arbitrary formulas equivalent.

A division by an unknown input can still fail. The simplifier keeps that division visible. If a logical operator skips the branch containing it, the division never runs.

### Reading the output

The text view uses numbered references for long expressions. Use `--json` to see exact types and shared subexpressions.

In `volcanica.formula.v1` each output has a type and either a value or a node reference. For example, `{"node": 3}` points to the fourth entry in the shared node array. Each operand appears before the node that uses it.

## Reusable functions

Formulas and queries can share the same helpers. Pass query fields as arguments. A helper cannot read the image or capture the loop variable.

Declare helpers before use. Each parameter needs a scalar type. The return type and `return` keyword are optional. The body can use `let` and call earlier helpers. Arguments are evaluated on demand.

Keep `symbolic` declarations at the top level. Helpers cannot call themselves. Expansion stops at 65,536 nodes.

The [read width query](../examples/queries/read_width.vc) uses a helper to calculate how many bytes lack a proven writer.

```text
fn missing(bits: i64, proven: i64) {
    let bytes = bits / 8
    return bytes - proven
}

analysis incomplete_reads(f) {
    for read in f.loads {
        let count = missing(read.bits, provenance(read).proven_bytes)
        where count > 0
        emit { rva: read.rva, count, consumers: uses(read).count }
    }
}
```

## Start with a question

**Which loads have bytes we cannot trace to a single store?**

Start with a [compact query](../examples/queries/missing_bytes.vc). Save it in a `.vc` file.

```text
from loads
where provenance.proven_bytes < bits / 8
select rva, stack_offset, missing: bits / 8 - provenance.proven_bytes, consumers: uses.count
```

Each row represents one load. Divide `bits` by 8 to get its size in bytes. The filter keeps the load if even one byte lacks a known writer. Drop `where` to see every row.

In `select` a field keeps its name. Put a label like `missing:` before a calculation.

Switch to a [named analysis](../examples/queries/missing_bytes_named.vc) when the filter and output share a calculation. Here `missing` does both jobs. The `i64` annotation is optional.

```text
analysis missing_bytes(f) {
    for read in f.loads {
        let origin = provenance(read)
        let missing: i64 = read.bits / 8 - origin.proven_bytes
        let consumers = uses(read).count
        where missing > 0
        emit { rva: read.rva, stack_offset: read.stack_offset, missing, consumers }
    }
}
```

## Try it

Run from the repository root with the Windows toolchain. The build commands below create a local copy of the [checkout fixture](../tests/native/pricing.cpp) from source.

```text
volcanica query examples/queries/missing_bytes.vc --check
g++ -std=c++17 -O2 -static -shared -fno-optimize-sibling-calls tests/native/pricing.cpp -o target/query-pricing.dll
volcanica query examples/queries/missing_bytes.vc target/query-pricing.dll --entry total
volcanica query examples/queries/open_reads.vc target/query-pricing.dll --entry total --optimized
```

Use the [stack query](../examples/queries/stack_dependencies.vc) to trace each byte back to its store and see which definitions use the loaded value. The [open reads query](../examples/queries/open_reads.vc) finds loads with gaps in that history.

To focus on 32-bit stack reads, add both conditions to `where`.

```text
analysis open_stack(function f) {
    for read in f.memory.loads {
        let origin = provenance(read)
        where read.bits == 32 && read.stack == true && origin.confidence != "complete"
        emit {
            rva: read.rva,
            offset: read.stack_offset,
            known: origin.proven_bytes,
            consumers: uses(read)
        }
    }
}
```

In our `-O2` build the last read at `RSP - 16` has two possible writers. Which store ran depends on the discount branch. **An unknown writer alone does not mean the program read uninitialized memory.** Your build may use different offsets or addresses.

## Query rules

For a quick lookup, `from stores select rva, bits` lists the address and width of each store.

| Task | Compact query | Named analysis |
| --- | --- | --- |
| Read from a collection | `from loads` | `for read in f.loads` |
| Get the width | `bits` | `read.bits` |
| Count direct consumers | `uses.count` | `uses(read).count` |
| Count bytes with a known writer | `provenance.proven_bytes` | `provenance(read).proven_bytes` |
| Return a column | `select rva` | `emit { rva: read.rva }` |

Each script contains one query. A named analysis takes one function and has one loop. Write `analysis name(f)` or `analysis name(function f)`.

Inside the loop, put any `let` bindings first. Follow them with an optional `where` and one nonempty `emit` record. For a local named `missing` you can shorten `emit { missing: missing }` to `emit { missing }`.

Start a name with an ASCII letter or underscore. Digits are fine after the first character. Bindings cannot reuse a name already in scope. Use `//` for comments. You can omit the semicolon after a binding and the trailing comma in a record.

### Collections and fields

In a named analysis, prefix collections with the function parameter. You can write `f.loads` for `f.memory.loads`. The same shorthand works for stores and accesses.

| Collection | One row per |
| --- | --- |
| `loads` | Load |
| `stores` | Store |
| `accesses` | Load or store. Fences are excluded. |
| `definitions` | SSA definition in the root frame. Rows follow block RVA order and then definition order. |

Here `item` stands for the loop variable you chose.

| Field | What it tells you |
| --- | --- |
| `item.rva` | Address of the source instruction relative to the image base |
| `item.block` | RVA of the block containing the instruction |
| `item.id` | SSA value number within this frame |
| `item.bits` | Result width in bits |
| `item.op` | IR operation such as `load` or `binary` |
| `item.kind` | Specific binary or count operation. Otherwise the same as `item.op`. |
| `item.expression` or `expression(item)` | [Graph of the definition and its operands](#inspect-a-lifted-expression) |
| `item.stack` | Whether the address is known to be relative to RSP at function entry |
| `item.stack_offset` | Signed byte offset from entry RSP or `null` if unknown |

Only memory collections expose `stack` and `stack_offset`.

### Expressions

In the [read width query](../examples/queries/read_width.vc) you can write `bits / 8 - proven` in one step. Division comes first, so this means `(bits / 8) - proven`.

Prefer `(flags & 1) == 0` over `flags & 1 == 0`. Both test whether the low bit is clear. The parentheses make the mask easier to spot.

#### Operator precedence

Read from highest to lowest precedence. Use parentheses to change the grouping. Binary operators on the same row group from the left, so `a - b - c` means `(a - b) - c`.

| Operation | Operators | Example |
| --- | --- | --- |
| Logical NOT, bitwise complement and negation | `!` `~` `-` | `!ready` · `~mask` · `-offset` |
| Multiply, divide and take the remainder | `*` `/` `%` | `bits / 8` |
| Add and subtract | `+` `-` | `bytes - proven` |
| Shift left or right | `<<` `>>` | `value >> 2` |
| Bitwise AND | `&` | `flags & 1` |
| Bitwise XOR | `^` | `flags ^ mask` |
| Bitwise OR | `\|` | `flags \| mask` |
| Compare integers | `<` `<=` `>` `>=` | `missing > 0` |
| Test equality or inequality | `==` `!=` | `bits == 32` |
| Logical AND | `&&` | `stack && bits == 32` |
| Logical OR | `\|\|` | `bits == 32 \|\| bits == 64` |

#### Types and conversions

Let the compiler infer local types. Add an annotation when you want it to catch a mistake. A binding can also hold a provenance record or a list of consumers.

| Scalar type | Available names |
| --- | --- |
| Boolean or text | `bool` `string` |
| Signed integer | `i8` `i16` `i32` `i64` |
| Unsigned integer | `u8` `u16` `u32` `u64` |

Numeric query fields and ordinary integers default to `i64`. A literal can take another type if it fits. Use hex for unsigned values above the `i64` maximum.

An annotation checks a value. A cast converts it.

| Expression | Result |
| --- | --- |
| `let x: u8 = 255` | Fits in one byte |
| `let x: u8 = 256` | Error because 256 needs more than eight bits |
| `u8(256)` | Keeps the low byte and returns `0` |

Match the width and signedness of both operands before combining integers. Use an explicit cast such as `u32(read.rva)` when needed. Shift counts are the exception.

#### Arithmetic and shifts

Query arithmetic affects only the query result. The default `i64` checks for overflow in arithmetic and conversions. Other integer types wrap at their declared width. Signed values use two's complement.

Division rounds toward zero. Dividing by zero is an error.

Any integer type works for a shift count. Valid counts run from zero to one less than the width of the left operand (0 through 31 for a `u32`). Left shifts follow the usual overflow rules. Right shifts copy the sign bit for signed values and fill with zeros for unsigned values.

#### Filters and missing values

`where` keeps a row only when the condition is `true`. Logical operators take booleans. Use matching scalar types for equality and integers for ordering. Enclose strings in double quotes. Strings have no escape sequences.

If `stack_offset` is unknown, arithmetic and comparisons involving it return `null`. That includes `!=`. Negating the comparison still gives `null`.

| Filter | With an unknown offset |
| --- | --- |
| `where stack_offset != 0` | Drops the row |
| `where !(stack_offset == 0)` | Drops the row |
| `where !stack \|\| stack_offset != 0` | Keeps the row because `!stack` is true |

Logical operators work from left to right and stop as soon as the answer is known. Even with one unknown input, `false` settles an AND and `true` settles an OR.

### Trace a load

Use `provenance(read)` on a load to find the store that wrote each byte. Check `.proven_bytes` for the count or `.confidence` for a quick summary.

| Confidence | Bytes with a known writer |
| --- | --- |
| `complete` | All |
| `partial` | Some |
| `unresolved` | None |

Emit the whole record to see the bytes in address order. Each entry gives the store's SSA value ID, its instruction RVA and the byte offset within the store. An unknown writer appears as `null`. Even when every writer is known, the runtime value can still be unknown.

Use `uses(item)` to look in the other direction. It lists each direct consumer once with its source RVA and definition ID. A null ID marks a block exit, including an edge argument. Use `uses(item).count` if you only need the number of consumers.

## Query results and scope

Choose one function with `--entry`. Supply an exact export name or a hexadecimal RVA. Use `--sha256` to verify the input digest and `--optimized` to run the IR optimizer before the query.

SSA IDs are local to one version of a function. One instruction can produce several definitions. Queries skip expanded callees, which have their own IDs. Row counts measure matches in the code. They cannot tell you how often an instruction runs.

The `volcanica.query.x64.v1` report includes the entry RVA, analysis name and partial lift status. The CLI adds SHA-256 digests for the image and script plus the optimization status.

| Field | Meaning |
| --- | --- |
| `scanned` | Items in the collection |
| `matched` | Items that passed the filter |
| `rows` | Results up to the row limit. The default is 1,000. |
| `truncated` | Whether the row limit left out any results |

Use `--limit 0` to count matches. Volcanica still evaluates the filter but skips the output columns. Otherwise it evaluates columns only for returned rows. Each binding runs at most once per row.

Expression nesting and dependency chains each have a limit of 64 levels. Compile errors point to the line and column starting at 1.

## Compile a scalar formula

The [checkout arithmetic example](../examples/queries/scalar.vc) takes two 32-bit inputs and a 64-bit fee. Each `emit` field can be compiled independently.

```text
let units = symbolic<u32>("units")
let price = symbolic<u32>("price")
let fee = symbolic<u64>("fee")
let subtotal = u64(units) * u64(price)
let total = subtotal + fee
emit { total: 0 + total, half: total >> 1 }
```

```text
volcanica compile examples/queries/scalar.vc --output total --pass examples/passes/cleanup.vc
volcanica compile examples/queries/scalar.vc --output half --json
volcanica compile examples/queries/word_sum.vc --output original
volcanica compile examples/queries/word_sum.vc --output reduced --trials 512
```

`--output` selects one result and is optional for a single field. All declared symbols occupy argument positions in order of first declaration, even when a selected output uses only some of them. Repeated declarations of the same symbol share a position. The first four registers are RCX, RDX, R8 and R9. The result is in RAX with the high half clear for `u32`.

The compiler first evaluates constant subexpressions and explicit `simplify` calls. It lowers the remaining graph to verified integer SSA. `--pass` applies [proven rules](#prove-and-apply-a-pass) before instruction selection. Supported residual operations are wrapping addition, subtraction, multiplication, unary minus, bitwise complement, AND, OR, XOR, constant shifts within width and unsigned conversions between `u32` and `u64`. Use explicit types for a constant-only formula, for example `emit { amount: u64(42) }`. Checked signed arithmetic, dynamic shifts and division with symbolic operands are outside this subset.

The text listing shows arguments, instructions and peak register use. The `volcanica.scalar.x64.v1` JSON includes source and pass digests, the optional pass report, encoded bytes, typed decoded instructions, SSA value IDs, assigned registers and the comparison count. Each instruction's `source` is a synthetic term index in the formula. The terminal return and extension can use the synthetic exit index. Terms eliminated by simplification or register reuse can have no separate instruction.

Every instruction must survive an exact encode/decode comparison. The CLI also lifts the complete emitted stream and compares its return with the formula evaluator and both SSA versions. `--trials` accepts 1 to 4,096 deterministic inputs, defaulting to 64. These checks cover the scalar result on the tested inputs. They do not prove the entire backend correct. The CLI never invokes the bytes, opens an image or writes an executable.

In Rust, use `formula.lower_scalar(Some("total"))?`, optionally pass the resulting function to `pass.apply`, then call `volcanica_sdk::codegen::scalar::compile(&function)?`. Use `body.relift()?` for an independent SSA view of the generated instructions. The [scalar backend contract](backend-contract.md#standalone-scalar-backend) describes the ABI and allocation limits.

## Allow bounded spills

By default, an expression that cannot fit in the seven volatile integer registers fails with `SpillRequired`. Add `--allow-spills` to a formula or program to let the compiler temporarily save live values on the stack. The compiler tries its existing register-only schedules first. If any succeeds, the emitted bytes stay the same.

```text
volcanica compile examples/queries/spill.vc --allow-spills --trials 64 --json
volcanica compile examples/programs/checkout.vc --program --allow-spills --args 5,100,6
```

The [balanced reduction](../examples/queries/spill.vc) uses one eight-byte slot twice. Its JSON reports `body.frame_bytes` of 8 and `body.allocation.spills` of `{"slots":1,"stores":2,"reloads":2}`. The register in `homes` is the initial assignment at entry or definition. A reload can use a different register.

In a program, each function reports `spills` and `spill_offset` relative to RSP after frame allocation. Each frame reserves up to 32 extra eight-byte slots, separate from variables and call space. Statements reuse that area. The slot count is the maximum needed by any one expression. Store and reload counts describe instructions in the listing, so a loop can execute them many times. Compilation fails if the allocator needs a 33rd slot.

In Rust, use `scalar::compile_with_policy(&function, scalar::SpillPolicy::Allow)?` or `program::compile_with_policy(&program, pass, scalar::SpillPolicy::Allow)?`. Both original `compile` entry points keep the strict default.

## Compile a program

Use `--program` for a group of local functions. The [checkout example](../examples/programs/checkout.vc) takes the low four bits of the unit count and discounts every other item by a quarter of the price.

```text
fn discounted(price: u64) -> u64 {
    return price - (price >> 2)
}

fn main(units: u32, price: u64, fee: u64) -> u64 {
    let count = units & 15
    var i: u32 = 0
    var total = fee
    while i < count {
        let odd = i & 1
        if odd == 0 {
            total = total + price
        } else {
            let sale = discounted(price)
            total = total + sale
        }
        i = i + 1
    }
    return total
}
```

```text
volcanica compile examples/programs/checkout.vc --program --args 5,100,6
volcanica compile examples/programs/checkout.vc --program --trials 256 --json
volcanica compile examples/programs/checkout.vc --program --pass examples/passes/cleanup.vc --args 5,0x64,6 --json
```

For five items priced at 100, three cost 100 and two cost 75. Adding the fee of 6 gives **456**. The checker observes five trips through the loop body, six loop tests, five parity tests and two calls to `discounted`.

### Source rules

Declare functions with `fn`. Put helpers before their callers and `main` last. Give each function a return type and finish with one top-level `return`. Programs have no `emit` record.

Each function takes up to four integer parameters. Declare each as `i32`, `i64`, `u32` or `u64`. Programs have no pointers, imports or indirect transfers.

#### Choosing a binding

Prefer `let`. Use `var` for values that change, like `i` and `total` in the checkout loop.

- Initialize every local. Give a bare literal a type as in `var i: u32 = 0`.
- Parameters and `let` bindings are immutable.
- A name stays in scope until the closing brace. Inner blocks cannot reuse it while it is visible.

#### Conditions and calls

Use `if` and `while` with integer comparisons. Comparisons respect signedness. Combine them with `!`, `&&`, `||` and parentheses. Short-circuiting skips both reads and bounds checks in the unused condition.

Use `select(x < 0, a, b)` only when both values are safe to evaluate. It evaluates both alternatives and takes a single comparison. It must fill the entire right-hand side.

Keep call arguments and comparison operands simple. Use a local or a literal that fits. Bind a longer calculation to a local first. A call must stand alone as the value of a binding, assignment or `return`.

#### Integer arithmetic

Each arithmetic expression can use up to four distinct locals. Programs extend the [scalar subset](#compile-a-scalar-formula) with signed integers. Signed arithmetic wraps at the declared width. Right shifts preserve the sign and widening an `i32` extends its sign bit. Signed division and remainder are unsupported.

Use `--pass` to apply verified rules to each expression graph.

#### Program limits

| Resource | Limit |
| --- | ---: |
| Functions | 32 |
| Local storage per function including parameters | 512 bytes |
| Nested blocks | 16 |
| Nested calls | 4 |
| Emitted instructions | 8,192 |

The re-lifter also limits expanded instructions and call sites. Exceeding a limit stops compilation or verification.

### Local arrays

Declare the element width and a fixed positive length. An initializer can list each element or repeat a value. Use `let` for a read-only array and `var` for an array you can update.

```text
fn main(x: u64, i: u32) -> u64 {
    let weights: [u64; 4] = [2, 3, 5, 7]
    var bins: [u64; 4] = [0; 4]
    let j = i & 3
    bins[j] = x * weights[j]
    return bins[j]
}
```

Arrays are local to one invocation. A declaration inside a loop initializes its elements on each visit. Indices start at zero. You can use literal indices, unsigned local variables and computed indices. Reads work in expressions and conditions. To store the result of a call, bind the call result to a local first. Array parameters, nested arrays and references are outside this subset.

The compiler rejects an out-of-range literal. Every dynamic index is checked against the full length before scaling. An invalid input fails the source check and the CLI reports the index and array name. The generated listing has a separate stop marker for each failing check. Use `--args` for a specific valid tuple if a program requires its caller to supply an in-range index. The [histogram example](../examples/programs/histogram.vc) masks its indices so the full trial set is valid.

```text
volcanica compile examples/programs/histogram.vc --program --optimize --args 0x12001123,1 --json
```

This returns 3 and checks all four final counters. The eight iterations read and write one counter each, then a final read brings the number of bounds checks to 17. The loop condition runs nine times. JSON reports `bounds_checks` separately from `branch_checks`, and `array_checks` counts initialized entry-frame elements compared with the source model. The `arrays` list in each function describes the type, length, byte stride and frame offset.

Scalar slots use eight bytes each. Array elements use four or eight bytes, with each array's storage rounded up to eight bytes. The combined 512-byte budget includes compiler-generated locals for embedded reads, index calculations and store expressions. Their names start with `$tmp`. The separate spill area follows the arrays.

### Packed integers

Use `u32x4` or `u64x2` for a 128-bit local vector. Whole-array addition and XOR require equal element widths and lengths. The [vector example](../examples/programs/vector.vc) combines explicit vectors with nine-element arrays. The checked backend uses SSE2 for vectors and groups ordinary arrays into packed operations with `--optimize`. It processes any remaining elements individually. See the [backend contract](backend-contract.md#local-procedures) for object export.

### Optimize across statements

Pass `--optimize` with `--program` to optimize each procedure. You can combine it with `--pass` and `--allow-spills`. The default compilation path stays available for comparison.

```text
volcanica compile examples/programs/reuse.vc --program --args 5,100,6 --json
volcanica compile examples/programs/reuse.vc --program --optimize --args 5,100,6 --json
```

In [reuse.vc](../examples/programs/reuse.vc), both branches set the rate to five. The compiler can substitute that constant in the tax calculation. The surcharge `(amount + fee) * 3` was computed before the loop. Neither input changes inside the loop, so the compiler can use the stored result again. A single path that changes either input blocks this reuse. Both commands return 2408.

Each `body.functions[].optimization` record reports constant inputs substituted, repeated expressions reused, loads removed or converted into register moves, and stores removed. These are static decisions. The instruction counts bracket the frame optimization step, **after** expression substitution. Compare the two complete listings for the total change. For one input, `execution.loads` and `execution.stores` include repeated visits and calls.

In Rust, call `program::compile_optimized(&program, pass, policy)?` and then `body.check(&program)?` against the original source. The compiler keeps control-flow tests and calls. An eliminated assignment can share the next statement's offset when the two must always execute together. The checker compares both source visit counts at that offset.

### Inline and specialize local calls

Use `--inline` with `--program` to include the whole-function optimizations and try replacing local scalar calls with their return expressions. The default and `--optimize` modes keep their call boundaries.

```text
volcanica compile examples/programs/dispatch.vc --program --optimize --args 5 --json
volcanica compile examples/programs/dispatch.vc --program --inline --args 5 --json
```

Both commands return **337**. In [dispatch.vc](../examples/programs/dispatch.vc), `mode()` returns one, so the compiler selects the addition in `adjust`. The call to `repeat` passes three as the iteration count. Its three updates become straight-line arithmetic. The compiler learns these facts from the source. The argument supplied with `--args` is used only for checking.

The compiler can follow nested calls and reuse identical calculations across calls. It requires a known path through each expanded function. It keeps the call if a branch depends on an unknown value, the helper uses arrays or the expansion exceeds its [limits](backend-contract.md#bounded-call-specialization). The original function bodies remain in the module. Check listing size separately from the number of calls removed.

Each `body.functions[].inline_sites` entry records the source statement, callee and either an expansion or a reason for retaining the call. The expansion lists statement visits using zero-based function and statement indices. The counts at the top level accumulate across verified inputs.

| Field | Meaning |
| --- | --- |
| `call_checks`, `branch_checks` | Calls and source branches executed by the re-lifted listing |
| `inlined_calls` | Original call visits accounted for by expansions, including nested calls |
| `folded_branches` | Original condition evaluations resolved during specialization, including the final loop test |
| `unrolled_iterations` | Loop back edges traversed in those expansions |

In Rust, call `program::compile_inlined(&program, pass, policy)?` and then `body.check(&program)?`. The checker verifies the source maps and compares the combined visit counts against the original source.

### Running a check

`--args` supplies one comma-separated tuple in parameter order, in decimal or hexadecimal. Use negative decimal arguments for signed parameters or hexadecimal for raw bits. An argument outside its declared width fails. Signed returns expose both `execution.signed_result` and the raw `execution.result` in JSON. Omit it to check deterministic inputs with `--trials` (default 64, maximum 4,096). The generated set includes large integers, so use bounded loop conditions or explicit inputs. The CLI allows 16,384 source statements and four million IR steps per trial. An exhausted budget produces an error.

The CLI interprets the source, then compares the final machine listing through the re-lifted IR. It never loads or runs the listing as native code. It checks the scalar return, statement visit counts, call and branch totals, initialized final slots in the entry frame, preserved integer registers, the direction flag and stack restoration. Visit counts do not establish the exact order of all effects. Checks cover the supplied trials.

The `volcanica.program.x64.v1` JSON includes the encoded bytes, typed instructions, per-function frame and slot layouts, statement offsets, expression register pressure, rule matches and comparison counts. With `--args`, the `execution` field contains the result and dynamic counts. All offsets are relative to the start of the generated module except stack slots, which are relative to RSP after frame allocation.

```rust
use volcanica_sdk::{lang, program};

fn check(source: &str) -> Result<u64, Box<dyn std::error::Error>> {
    let parsed = lang::compile_program(source)?;
    let body = program::compile(&parsed, None)?;
    let checked = body.check(&parsed)?;
    Ok(checked.compare(&[5, 100, 6], 16_384)?.result)
}
```

Reuse the checked module for multiple input tuples. `checked.function()` exposes the verified multi-block SSA with linked callees for normal analysis queries. See the [local procedure contract](backend-contract.md#local-procedures) for the ABI and frame limitations.

## Inspect a lifted expression

The [expression query](../examples/queries/expressions.vc) selects integer additions and multiplications. Use `kind` to distinguish `add` from `mul` when both have `op == "binary"`.

```text
from definitions
where kind == "add" || kind == "mul"
select rva, id, bits, kind, expression
```

Each `expression` has a root SSA ID and an ordered list of typed definitions. Follow operand IDs to earlier nodes or to `inputs`. Repeated operands share a node. The graph retains source RVAs, constants, memory operations and explicit undefined values. A parameter records its block and location. An entry block can also have a back edge. Call results are separate leaves. A store ID in a load's `forwarded_from` refers to the full frame.

Queries follow data dependencies within the block and include up to 256 definitions per root. A larger graph has `truncated: true` and explicit limit inputs. This flag is independent of the row limit. A complete slice can still depend on unknown memory or unresolved block parameters.

## Prove and apply a pass

A pass is a file of ordered, typed rules. This example removes a zero offset and combines two complementary masks.

```text
rule zero_offset(x: u64) { 0 + x => x }
rule merge_masks(x: u32) { (x & 0xff) | (x & 0xffffff00) => x }
```

Try the [example pass](../examples/passes/cleanup.vc) with the checkout fixture built above. The input bytes describe a cart with subtotal 100, fee 6 and discount 3. The expected low 32 bits of RAX are 103.

```text
volcanica pass examples/passes/cleanup.vc --check
volcanica pass examples/passes/cleanup.vc target/query-pricing.dll --entry total --query examples/queries/expressions.vc --rows 3 --run --set rcx=2000 --set rsp=4808 --bytes 2000=640000000600000003000000 --scratch 4000=4096
```

### Writing a rule

Start with `--check`. It proves every rule before Volcanica opens an image.

1. Declare one to four parameters. Use the same unsigned type (`u8` through `u64`) for all of them.
2. Use every parameter in the pattern. You can combine them with `~`, `&`, `|`, `^`, `+` and `-`. Literals must fit the width. Use hex for large values.
3. Use fewer operations on the right. Return a parameter, a literal or one operation on parameters.

A pass can contain up to 64 rules. Each rule allows up to 64 expression nodes and four additions or subtractions across both sides.

### Matching and testing

**Put specific rules first.** Volcanica visits each definition in the root frame once and takes the first match. Operand order matters. Repeating a parameter requires the same SSA ID in both places.

A match rewrites a pure definition on a copy of the function. Memory effects keep their order. The original function and file stay unchanged.

Use `--query` to inspect the copy and `--rows` to limit the output. Add `--run` to compare the original and rewritten IR on one input.

- Write registers and addresses in hex.
- Supply guest memory with `--bytes`, `--writable` or `--scratch`. Give scratch sizes in decimal.
- Set a step budget for each execution with `--limit`. Missing memory or an exhausted budget fails the command.

### What is verified

A rewrite must preserve unknown bits. For example, `x & ~x => 0` fails because the interpreter keeps unknown bits in `x & ~x`. Repeated SSA operands also get special treatment in XOR and subtraction.

The proof starts at the lowest bit. It checks both sides for every combination of zero, one and unknown input bits. It tracks every possible carry and borrow into the next bit and merges identical states. This covers every input word the rule allows. `lane_cases` counts the transitions checked.

The IR verifier checks the original function, the rewrite and the result after cleanup. Use `--run` to compare execution for one supplied state. The comparison covers exit values and known masks, block and memory traces, written bytes and the stopping point. It ends at a return, finding or frontier. Without `--run` the report omits `comparison`.

#### Reading the pass report

The `volcanica.pass.x64.v1` report includes each proof and the original IDs of changed definitions. Replacement operands use IDs from before cleanup. Queries use the new IDs.

| Field | Root-frame SSA value count |
| --- | --- |
| `values_before` | Original function |
| `cleanup_only` | Original function after copy and dead-code elimination alone |
| `values_after` | Rewritten function after cleanup |

Compare `values_after` with `cleanup_only` to see how much the rules saved. If no rule matches, the function stays unchanged and `cleanup_only` is `null`.

## Use from Rust

Use `lang::lifted::Expressions::new(&function)?.get(value, limit)?` to get a typed slice with a custom definition budget. Compile rules once with `let pass = lang::compile_pass(source)?;` and apply them with `let (after, report) = pass.apply(&function)?;`. The result supports normal queries and `function.run_checked(&after, &inputs, &memory, limit)?`.

For standalone scripts use `lang::compile_formula(source)?`, inspect `formula.inputs()`, then call `formula.evaluate(&bindings)?` with a `BTreeMap<String, serde_json::Value>`. Reuse the compiled formula across input sets.

For queries use `program.columns()` to inspect inferred column names and types before supplying a function. The SDK reports the scalar type of a nullable field even when a particular row contains a null.

```rust
use volcanica_sdk::{ir, lang};

fn count_reads(source: &str, functions: &[ir::Function])
    -> Result<usize, Box<dyn std::error::Error>>
{
    let program = lang::compile(source)?;
    let mut matches = 0;
    for function in functions {
        matches += program.run(function, 0)?.matched;
    }
    Ok(matches)
}
```

[Integration tests](../tests/language.rs) compare the CLI and SDK with direct alias and byte-source queries on both debug and optimized checkout builds.
