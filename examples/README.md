# Volcanica examples

Start with [word_sum.vc](queries/word_sum.vc). Run this command from the project root.

```text
cargo run --locked --bin volcanica -- eval examples/queries/word_sum.vc
```

The first line shows the bitwise expression. The second shows the same sum as `a + b`.

To find loads with an unknown writer, try [Missing bytes](queries/missing_bytes.vc). [Checkout](programs/checkout.vc) compiles a loop that discounts every other item. [Cleanup](passes/cleanup.vc) checks two rewrite rules against the interpreter.

The [language guide](../docs/language.md) covers the commands and expected results. The [analysis guide](../docs/analysis.md) walks through a Windows x64 function.
