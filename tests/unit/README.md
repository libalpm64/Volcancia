# Unit tests

Each folder corresponds to a workspace crate. Prefix a test file with its source group when needed, for example `ir/flow_memory.rs`.

Keep private unit tests here and declare the test module in the owning source file with `#[cfg(test)]` and `#[path]`. Tests that need to share the exact module scope use a test-only `include!` so their names and visibility stay stable. Keep public integration tests in the [parent directory](../).

Run `cargo test --locked --release --workspace --all-targets` to include the examples. Use `cargo test --locked -p volcanica-ir --lib` for a single crate.
