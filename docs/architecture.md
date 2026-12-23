# Volcanica workspace

The [analysis guide](analysis.md) follows a value through a Windows x64 function. The [backend contract](backend-contract.md) explains when the compiler can emit code.

The root [Cargo manifest](../Cargo.toml) defines the toolchain-facing package, common dependency versions and the workspace-wide prohibition on unsafe Rust. All workspace packages are default members. The CLI binary is `volcanica`. Existing tests and examples use the root library.

## Choose a dependency

| Package | Responsibility | Direct workspace dependencies |
| --- | --- | --- |
| [volcanica-x64](../crates/x64/src/lib.rs) | Typed AMD64 instructions, register views, decoder and encoder | None |
| [volcanica-core](../crates/core/src/lib.rs) | PE reader, identity maps, unwind records, discovery and control-flow graphs | x64 |
| [volcanica-ir](../crates/ir/src/ir.rs) | SSA, lifting, verification, interpretation, optimization and investigation | core, x64 |
| [volcanica-codegen](../crates/codegen/src/lib.rs) | Scalar compilation with optional spills, strict no-spill identity selection, layout and fragment checks | core, x64, ir |
| [volcanica-observe](../crates/observe/src/lib.rs) | Import and validation of saved checkout observations | core, ir |
| [volcanica-lang](../crates/lang/src/lib.rs) | [Analysis language](language.md), typed helpers, symbolic formulas, SSA expression queries and [verified local optimization passes](language.md#prove-and-apply-a-pass) and scalar SSA lowering | core, ir |
| [volcanica-sdk](../crates/sdk/src/lib.rs) | Combined API and local procedure compiler | core, x64, ir, codegen, lang |
| [volcanica](../src/lib.rs) | Original API, [CLI](../src/cli/main.rs), examples and integration tests | sdk, observe |

## Source layout

See the [examples index](../examples/README.md) for runnable programs and the [unit test guide](../tests/unit/README.md) for private test modules.

Each crate keeps its Rust files at the top of `src/` or one directory below it. Each group has one entry point named `mod.rs`. For example, [cfg](../crates/core/src/cfg/mod.rs) builds control-flow graphs and [value_facts](../crates/ir/src/value_facts/mod.rs) tracks known values across branches and loops. Explicit Rust `#[path]` declarations preserve the existing module hierarchy and visibility where the file layout differs.

| Area | Entry points |
| --- | --- |
| IR types and instructions | [IR](../crates/ir/src/ir.rs), [lifting](../crates/ir/src/lift/mod.rs), [verification](../crates/ir/src/verify.rs) |
| Dataflow and control flow | [Shared engine](../crates/ir/src/dataflow.rs), [control graph](../crates/ir/src/flow/mod.rs), [value facts](../crates/ir/src/value_facts/mod.rs) |
| Path and loop analysis | [Paths](../crates/ir/src/paths/mod.rs), [iterations](../crates/ir/src/iteration/mod.rs) |
| Investigation and reporting | [Investigation](../crates/ir/src/investigation/mod.rs), [survey](../crates/ir/src/survey/mod.rs), [cross-call proofs](../crates/ir/src/cross_call/mod.rs) |
| Compilation | [Frames](../crates/codegen/src/framed/mod.rs), [arguments](../crates/codegen/src/arguments/mod.rs), [outputs](../crates/codegen/src/outputs/mod.rs) |
| Instruction selection and layout | [Scalar](../crates/codegen/src/scalar/mod.rs), [structural](../crates/codegen/src/structural/mod.rs), [layout](../crates/codegen/src/layout.rs) |

## Binary and source compilation

The [binary path](backend-contract.md#whole-integer-leaves-from-native-binaries) uses Volcanica IR to lift, transform, verify and emit x64. Its contract comes from the existing machine code and the caller. Track defined flags, ordered memory effects, possible faults, unwind state and original addresses. An architecturally undefined result is distinct from an unknown input and from source-language undefined behavior. A pass must establish which outputs the caller observes before dropping any. A fixed-layout rewrite and an independently linked replacement have different address obligations.

For new C/C++ code, the proposed Windows toolchain is Clang targeting the x64 MSVC ABI. Use a native AMD64 COFF object as the handoff. Validate machine type, sections, symbols, relocations, unwind records and external dependencies before linking. Start with a C ABI and fixed-width integer types across the boundary. The toolchain owns source-language optimization. Volcanica owns compatibility with the destination image.

The proposed Clang path is pending. The [current object backends](../src/object/mod.rs) emit COFF internally or invoke GCC for tuned builds. The existing leaf checker handles a limited set of local references. General object ingestion, C++ runtime integration and placement into arbitrary existing images remain separate work.

## Use the SDK

For a sibling project, point Cargo to the SDK in this checkout. It has no dependency on Clap or the checkout fixture. The crates are local workspace packages and are unpublished.

```toml
[dependencies]
volcanica-sdk = { path = "../Volcanica/crates/sdk" }
```

```rust
use volcanica_sdk::{cfg::Analyzer, ir};

fn inspect(bytes: &[u8], entry: u32) -> Result<(usize, bool), Box<dyn std::error::Error>> {
    let image = Analyzer::new(bytes)?;
    let function = ir::lift_at(&image, entry)?;
    Ok((function.blocks.len(), function.is_partial()))
}
```

The analyzer borrows the supplied bytes. Reuse it across entries so discovery can reuse its index. A successful lift can contain unresolved exits. Inspect `frontier_counts()` and `finding_counts()` before interpreting coverage.

## Where changes belong

- Add CLI options and file output to the matching [command module](../src/cli). Shared image reads and optional digest checks live in the dispatcher.
- Add instruction semantics to the [lifter](../crates/ir/src/lift/mod.rs). Keep the [verifier](../crates/ir/src/verify.rs), [interpreter](../crates/ir/src/eval.rs) and [operand traversal](../crates/ir/src/traverse.rs) consistent. The optimizer and dataflow analysis share internal SSA types and remain in the same package.
- The [procedure compiler](../crates/sdk/src/program/mod.rs) connects typed local functions to the scalar backend. Its [verification pass](../crates/sdk/src/program/verify.rs) reconstructs local edges and compares the source interpreter with the re-lifted IR.
- The [independent scalar selector](../crates/codegen/src/scalar/mod.rs) consumes verified SSA from the language frontend. It uses the shared x64 encoder and decoder.
- The identity selector obtains source graphs and instruction patterns through `volcanica_ir::lowering`. The IR crate has no dependency on code generation. The [backend contract](backend-contract.md) describes the current limits.
- Keep fixture-specific evidence validation in [observe](../crates/observe/src/checkout/mod.rs). The general investigation graph stays in IR. The observation adapter reads saved data and performs no live capture.
- The root package exposes `volcanica::ir::backend` and `volcanica::checkout`. Applications can also use `volcanica_sdk::codegen` and `volcanica_observe::checkout` directly. The compatibility layer re-exports the same Rust types.

## Verify changes

Run from the repository root. The [Windows setup](../README.md#usage) covers native test prerequisites.

```text
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --release --workspace --all-targets
cargo test --locked --workspace --doc
```

For a smaller iteration, use `cargo test --locked -p volcanica-ir --lib` or substitute the package you changed. Root integration tests exercise the compatibility imports and the CLI.
