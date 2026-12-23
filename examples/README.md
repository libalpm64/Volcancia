# Volcanica examples

Start with [word_sum.vc](queries/word_sum.vc). From the project root run

```text
cargo run --locked --bin volcanica -- eval examples/queries/word_sum.vc
```

The first line shows the bitwise expression. The second shows the same sum as `a + b`.

| Try next | What to look for |
| --- | --- |
| [Missing bytes](queries/missing_bytes.vc) | Find loads with at least one byte whose writer is unknown. |
| [Checkout](programs/checkout.vc) | Compile a loop that discounts every other item. |
| [Cleanup](passes/cleanup.vc) | Check two rewrite rules against the interpreter. |

The [language guide](../docs/language.md) covers the commands and expected results. The [analysis guide](../docs/analysis.md) walks through a Windows x64 function.
