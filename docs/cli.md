# Trace a Windows x64 function

Follow the [Windows setup](../README.md#usage) first. These examples use the repository’s [integer fixture](../tests/native/integer.S). Build it with MinGW-w64 `g++` from the repository root.

```text
cargo build --release --locked --bin volcanica
g++ -std=c++17 -O2 -static tests/native/integer.cpp tests/native/integer.S -o target/integer.exe
```

## Compare functions offline

```powershell
.\target\release\volcanica.exe functions .\target\integer.exe --entry sum64,rcl8,countdown
.\target\release\volcanica.exe functions .\target\integer.exe --all --json > target\functions.json
```

Select exact export names or hexadecimal entry RVAs. Repeated selectors are deduplicated and sorted by RVA. A valid address inside a function appears as missing. Invalid selectors cause a command error. Use `--large` for the large-image survey limits and `--sha256` to pin the input. The command reads the PE offline.

| Column | How to read it |
|---|---|
| Discovery | An exact recorded or inferred entry. JSON includes graph origin, blocks, issue count and unvisited spans. |
| Structural | A relocation attempt at an image-aligned offset. The JSON reports retained instructions, pending unwind data and references. A fragment still needs linking. |
| IR | Independent lifting and verification. A verified partial graph can stop at a call while the range compiler handles that boundary. |
| SSA | The selected range compiler path or its blocker. JSON records rejected alternatives, emitted byte identity and selected caller or memory requirements. |
| Observations | Empty by default. Add `--evidence path\to\functions.json` from a trusted [execution pilot](execution.md) to include reported observations for the exact image hash and entry RVA. |

An observation describes a tested build and its inputs. The CLI recomputes static results and imports only observations. A different build of the same source may have a different hash. Evidence is unsigned. Results marked `program` apply to the whole call chain, so avoid adding counts across its members.

## Follow alternatives through loops and memory

```text
.\target\release\volcanica.exe ir .\target\integer.exe countdown --run --set rcx=2a --set rdx=3
.\target\release\volcanica.exe ir .\target\integer.exe countdown --flow
```

`--run` interprets the lifted instructions. The register values are hexadecimal. The loop adds 3, 2, and 1 to 0x2a, giving `rax = 0x30`.

Use the JSON from `--flow` to explore other paths. Start with flow.control.loops for the loop header and back edges. At a join, match each index in flow.control.edges to the corresponding incoming argument or byte source in flow.memory.phis. Different paths can agree on a byte’s value even when they disagree on which store wrote it.

## Follow a result through direct calls

```text
.\target\release\volcanica.exe investigate .\target\integer.exe --entry nested_sum --focus rax --out target/nested-result
```

Choose a new output directory for each run. Open llm.json and look at cases[0].form. The first call adds the entry values of RCX and RDX. The second adds RDX again, giving `entry.rdx + (entry.rcx + entry.rdx)`.

The result assumes both calls return normally. Use the evidence IDs to find the supporting instructions in investigation.json. Check the [investigation guide](investigation.md) for path conditions and unresolved inputs.

See the [analysis guide](analysis.md) to trace individual bytes and check a branch against a recorded run.
