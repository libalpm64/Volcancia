# Volcanica

Volcanica is a binary analysis and IR framework for inspecting and recompiling Windows x64 binaries. It reads PE files offline through a CLI or SDK to inspect functions, trace computed values, and check whether code can be moved without running the binary.

> [!WARNING]
> Volcanica is a research project. The code and its interfaces may change substantially.

## Demonstration 

The [test program](tests/native/branch.S) exits a loop when a two-byte value reaches 256 or more. The counter supplies only the low byte.

<p align="center">
  <img src="docs/figures/overview.svg" width="610" alt="On visit three the loop reads 2. On visit four the high byte changes from 0 to 1, so the loop reads 259 and exits.">
</p>

Volcanica traces each byte back to the instruction that wrote it. On the fourth pass a second instruction sets the high byte to 1. The counter is still 3, but the processor reads 259 and exits the loop.

See the [analysis guide](docs/analysis.md) for the full loop trace and the [backend guide](docs/backend-contract.md) for details on code relocation and recompilation checks.

## Benchmarks
Volcanica has been evaluated across 455 Windows x64 binaries. Average SSA recompilation coverage is around 75%, with 54 binaries over 90%. This percentage measures the actual eligible code accepted by the compiler, including ranges that rely on assumptions about callers or memory.

## Language (in progress)

<p align="center">
  <img src="docs/figures/translation.svg" width="540" alt="The Rust compiler backend accepts .vc programs or supported x64 functions and emits x64 code.">
</p>

Volcanica can compile a .vc program or rebuild a supported x64 function. Both paths produce x64 code. The stem of each T tells you which language the compiler is written in.

Volcanica's .vc language lets you query a function's SSA, simplify symbolic expressions, and test optimization rules. The [word sum example](examples/queries/word_sum.vc) simplifies a bitwise expression for any two unsigned 32-bit inputs.

```text
((a | b) + (a & b))  →  a + b
```

The [dynamic copy example](examples/programs/dynamic_copy.vc) shows how Volcanica proves buffer accesses stay in bounds for a runtime length. You can [set verification budgets](docs/verified-scripts.md#dynamic-buffer-verification) independently of that length.

[Language guide](docs/language.md) · [Examples](examples/README.md)

## Usage

Download the [Windows x64 release](https://github.com/libalpm64/Volcancia/releases/tag/v0.1.1) and extract the ZIP. Open PowerShell in the extracted folder and run the bundled example.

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
