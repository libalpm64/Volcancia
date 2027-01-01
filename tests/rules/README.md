# Instruction rules

[SIMD dispatch](../../crates/ir/src/simd_rules.rs) groups mnemonics that share a lifting path and proof permissions. Keep the caller, fixed-frame and provenance permissions independent. The lifter and verifier still check each operand and its width.

[Frame verification](../../crates/codegen/src/framed/ops.rs) uses one row per group of mnemonics with the same permissions. Each name on the right selects a proof that can consider the instruction. For example, `"xchg" => Locked` leaves `PairedLocked` disabled. Unlisted names get no permissions from the table. Keep form checks such as the operand count for `imul` at the call site.

When changing a permission, add an accepted and a rejected case to [the proof tests](../unit/codegen/framed_ops.rs). Run `cargo test --locked --release -p volcanica-codegen framed::ops::tests`.

## Integer results and flags

[alu.vc](alu.vc) pairs each result with its status word. For example, `adc` describes the whole RAX after the write and `adc_flags` describes the defined RFLAGS bits. Inputs are RAX (`x`), RCX (`y`), the operand's highest bit index (`top`) and incoming `flags`. The formulas derive carry and overflow from the carry chain. The [test](alu.rs) uses the same flag positions and undefined flag policy as the native fixtures.

Run `cargo test --locked --release --test scalar integer_results_and_flags_match_vc_rules`. It checks scalar and bundled flag evaluation before and after optimization. Missing inputs also exercise agreement on which bits are known. Add both register directions when applicable, and check each supported width. ADCX and ADOX use 32- and 64-bit operands.

## Production packed arithmetic

[Binary rules](../../crates/ir/rules/binary.vc) supply the element width and operation for every mnemonic in the packed reference. Cargo runs the [rule compiler](../../crates/ir/build.rs) when the file changes. It uses the language's formula parser, including type checks, local bindings and helper expansion.

For element arithmetic, use `x` and `y` and an unsigned result cast such as `u16(x - y)`. The compiler emits SSA for constants, negation, complement, addition, subtraction, multiplication, AND, OR and XOR. A shared binding such as `let t = x ^ y` in `u16(t * t)` emits one XOR. Each intermediate must retain at least the result width. Checked signed 64-bit arithmetic cannot use this lowering.

[Specialized operations](../../crates/ir/src/lift/binary_rules.rs) retain explicit patterns. Their input layout through the `pair` binding is fixed. Add reusable bindings after `pair`. These operations include full-width shift counts, cross-element selection, widening, saturation and the distinct packed dword addition encodings. The full compiler executes the VC helper bodies in the [packed test](../images.rs). Maintain [independent formulas](packed.vc) for every output and run `cargo test --locked --release --test images packed_lanes_match_vc_rules`. Operand checks, memory effects and upper-register handling stay in the lifter.

## Packed reference checks

Add a named unsigned output to [packed.vc](packed.vc) for each supported mnemonic. Its type gives the lane width. When two forms share semantics, expose the same expression under both names. For example, `let paddd = u32(x) + u32(y)` defines wrapping dword addition for both `paddd` and `vpaddd`.

Each packed rule receives the current 64-bit words of the two sources as `x` and `y`, shifted right by the current element offset. Register shifts use the unshifted low word of XMM1 for `count`. Immediate shifts, shuffles and blends use the encoded byte for `count`. For cross-lane operations, `x0`, `x1`, `y0` and `y1` hold the source words of the current 128-bit group. The element starts at offset `bit` within that group. Widening uses the next 64-bit source word in `narrow`.

Run `cargo test --locked --release --test images packed_lanes_match_vc_rules`. The test scans legacy and VEX register forms across the supported opcode maps. It checks the original and optimized SSA against the formulas, including distinct sources and destination for VEX, upper clearing at both vector lengths, and boundary counts for the immediate shift groups. Every declared output must match. Instructions that change flags or memory need separate checks.

For native cases, use `asm_cases!` in [independent](../independent/main.rs) to give each input row an assembler label. [Shared frame macros](../native/frames.inc) handle standard prologues and returns. For codegen tests, [unwind_code](../unit/codegen/fixtures.rs) takes the recorded end offset first. It preserves intentionally inconsistent metadata.
