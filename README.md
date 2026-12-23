# Volcanica

Volcanica is a Rust toolkit for analyzing and recompiling Windows x64 binaries. Its command-line tools and Rust SDK read PE files offline, so you can inspect a function, trace what it computes, and check whether it can move without running the binary.

> [!WARNING]
> Volcanica is an active research project. The code, APIs, and command-line interface may change substantially as research continues.

## How it works

Volcanica decodes x64 instructions and maps the branches between blocks of code. Two independent views of that graph answer different questions.

```mermaid
flowchart TD
    PE["Windows x64 binary"] --> CFG["Decode instructions and map control flow"]
    CFG --> Layout["Structural IR<br/>Can this code move?"]
    CFG --> Values["Typed SSA<br/>What does this code compute?"]
    Layout --> Checks["Check branch targets, instruction<br/>offsets, and unwind records"]
    Values --> Trace["Trace registers, flags, and memory<br/>through branches, loops, and calls"]
    Checks --> Move["Relocate a function while<br/>preserving its layout"]
    Trace --> Build["Simplify expressions and recompile<br/>supported functions to x64"]
```

[Structural analysis](docs/analysis.md#check-relocation) can still check a function's layout when Volcanica cannot translate it into static single assignment form (SSA). The [analysis reports](docs/investigation.md) show where verification stopped.

## Benchmarks

Volcanica reached **72.48% average SSA recompilation coverage** across 455 Windows x64 binaries from a larger benchmark corpus. The goal is 90%. Each checkpoint below uses the same files and code ranges.

| Checkpoint | Average per binary | Coverage by bytes | Binaries at or above 90% |
| --- | ---: | ---: | ---: |
| Baseline | 53.78% | 67.39% | 18 |
| Previous | 71.64% | 76.64% | 49 |
| Latest | **72.48%** | **76.93%** | **54** |

Coverage measures the share of eligible code bytes the SSA compiler accepted, including code that requires [explicit assumptions about callers or memory](docs/backend-contract.md). The per-binary average gives each file equal weight. Coverage by bytes gives larger files more weight.

In the latest run, 230 binaries improved and 225 held steady. All previously accepted ranges kept the same output hash and classification.

## Language (in progress)

Volcanica's `.vc` language lets you query a function's SSA, simplify symbolic expressions, and test optimization rules. The [word sum example](examples/queries/word_sum.vc) simplifies a bitwise expression for any two unsigned 32-bit inputs.

```text
((a | b) + (a & b))  →  a + b
```

[Language guide](docs/language.md) · [Examples](examples/README.md)

## Usage

Download the [Windows x64 release](https://github.com/libalpm64/Volcanica/releases/tag/v0.1.0) and extract the ZIP. Open PowerShell in the extracted folder and run the bundled example.

```powershell
.\volcanica.exe eval .\examples\queries\word_sum.vc
```

To build from source, install Rust with [rustup](https://rustup.rs/) and add the x64 MinGW-w64 tools to your `PATH`. From the repository root, run the following commands in PowerShell.

```powershell
cargo build --release --locked --bin volcanica
.\target\release\volcanica.exe inspect .\target\release\volcanica.exe
```

[Analysis guide](docs/analysis.md) · [CLI walkthrough](docs/cli.md) · [Rust SDK](docs/architecture.md)

## License

Volcanica is licensed under the [MIT License](LICENSE).
