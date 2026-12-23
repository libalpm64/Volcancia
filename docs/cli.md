# Trace a Windows x64 function

Follow the [Windows setup](../README.md#usage) first. These examples use the repository’s [integer fixture](../tests/native/integer.S). Build it with MinGW-w64 `g++` from the repository root.

```text
cargo build --release --locked --bin volcanica
g++ -std=c++17 -O2 -static tests/native/integer.cpp tests/native/integer.S -o target/integer.exe
```

## Follow alternatives through loops and memory

```text
.\target\release\volcanica.exe ir .\target\integer.exe countdown --run --set rcx=2a --set rdx=3
.\target\release\volcanica.exe ir .\target\integer.exe countdown --flow
```

`--run` interprets the lifted instructions. The register values are hexadecimal. The loop adds 3, 2, and 1 to `0x2a`, giving `rax = 0x30`.

Use the JSON from `--flow` to explore other paths. Start with `flow.control.loops` for the loop header and back edges. At a join, match each index in `flow.control.edges` to the corresponding incoming argument or byte source in `flow.memory.phis`. Different paths can agree on a byte’s value even when they disagree on which store wrote it.

## Follow a result through direct calls

```text
.\target\release\volcanica.exe investigate .\target\integer.exe --entry nested_sum --focus rax --out target/nested-result
```

Choose a new output directory for each run. Open `llm.json` and look at `cases[0].form`. The first call adds the entry values of RCX and RDX. The second adds RDX again, giving `entry.rdx + (entry.rcx + entry.rdx)`.

The result assumes both calls return normally. Use the evidence IDs to find the supporting instructions in `investigation.json`. Check the [investigation guide](investigation.md) for path conditions and unresolved inputs.

See the [analysis guide](analysis.md) to trace individual bytes and check a branch against a recorded run.
