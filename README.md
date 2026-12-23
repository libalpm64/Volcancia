# Volcanica

Volcanica is a Rust toolkit for analyzing and recompiling Windows x64 binaries. Its command-line tools and Rust SDK read PE files offline, so you can inspect a function, trace what it computes, and check whether it can move without running the binary.

Volcanica is a research project. The code and its interfaces may change substantially.

## How it works

The [test program](tests/native/branch.S) exits a loop when a two-byte value reaches 256 or more. The counter supplies only the low byte.

<p align="center">
  <img src="docs/figures/overview.svg" width="610" alt="On visit three the loop reads 2. On visit four the high byte changes from 0 to 1, so the loop reads 259 and exits.">
</p>

Volcanica traces each byte back to the instruction that wrote it. On the fourth pass a second instruction sets the high byte to 1. The counter is still 3, but the processor reads 259 and exits the loop.

The [analysis guide](docs/analysis.md) follows the branch through the loop. The [backend guide](docs/backend-contract.md) explains how Volcanica checks whether the code can move or be recompiled.

## Benchmarks

Across 455 Windows x64 binaries, average SSA recompilation coverage rose from 53.78% at baseline to 71.64% in the previous run and 72.48% in the latest run. Each binary counts equally. The number that met the 90% goal grew from 18 to 49 to 54.

Coverage measures how much eligible code the compiler accepted. Some ranges require [assumptions about callers or memory](docs/backend-contract.md). Counting bytes across the whole corpus gives larger binaries more weight. By that measure coverage rose from 67.39% to 76.64% to 76.93%.

In the latest run, 230 binaries improved and 225 held steady. All previously accepted ranges kept the same output hash and classification.

## Language (in progress)

<p align="center">
  <img src="docs/figures/translation.svg" width="540" alt="The Rust compiler backend accepts .vc programs or supported x64 functions and emits x64 code.">
</p>

Volcanica can compile a .vc program or rebuild a supported x64 function. Both paths produce x64 code. The stem of each T tells you which language the compiler is written in.

Volcanica's .vc language lets you query a function's SSA, simplify symbolic expressions, and test optimization rules. The [word sum example](examples/queries/word_sum.vc) simplifies a bitwise expression for any two unsigned 32-bit inputs.

```text
((a | b) + (a & b))  →  a + b
```

[Language guide](docs/language.md) · [Examples](examples/README.md)

## Usage

Download the [Windows x64 release](https://github.com/libalpm64/Volcancia/releases/tag/v0.1.0) and extract the ZIP. Open PowerShell in the extracted folder and run the bundled example.

```powershell
.\volcanica.exe eval .\examples\queries\word_sum.vc
```

To build from source, install Rust with [rustup](https://rustup.rs/) and add the x64 MinGW-w64 tools to your PATH. From the repository root, run the following commands in PowerShell.

```powershell
cargo build --release --locked --bin volcanica
.\target\release\volcanica.exe inspect .\target\release\volcanica.exe
```

[Analysis guide](docs/analysis.md) · [CLI walkthrough](docs/cli.md) · [Rust SDK](docs/architecture.md)

## License

Volcanica is licensed under the [MIT License](LICENSE).
