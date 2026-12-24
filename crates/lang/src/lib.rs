//! Compile an analysis once, then run it on verified SSA functions.
//! Queries inspect one root frame. Value IDs belong to that frame only.
mod expr;
mod formula;
pub mod lifted;
pub use formula::{Argument, Evaluation, Formula, Scalar};
mod parse;
mod pass;
pub mod program;
pub use pass::{Change, Pass, PassReport, Proof};
mod run;

use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeMap;

pub use expr::Type;
use expr::{Id, Node};
pub use parse::script;
pub use parse::{compile, compile_formula, compile_pass, compile_program};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Source {
    Definitions,
    Loads,
    Stores,
    Accesses,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Field {
    Rva,
    Block,
    Id,
    Bits,
    Op,
    Kind,
    Expression,
    Stack,
    StackOffset,
    Provenance,
    Confidence,
    ProvenBytes,
    Uses,
    UseCount,
}

/// A type-checked projection over one collection. Bindings share expression IDs.
#[derive(Debug)]
pub struct Program {
    name: String,
    source: Source,
    nodes: Vec<Node>,
    filter: Option<Id>,
    columns: BTreeMap<String, Id>,
}

impl Program {
    /// Inferred output types in the same order as the JSON row keys.
    pub fn columns(&self) -> impl Iterator<Item = (&str, Type)> {
        self.columns
            .iter()
            .map(|(name, &id)| (name.as_str(), self.nodes[id].ty))
    }

    pub fn name(&self) -> &str {
        &self.name
    }
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub schema: &'static str,
    pub analysis: String,
    pub entry_rva: u32,
    pub partial_lift: bool,
    pub scanned: usize,
    pub matched: usize,
    pub truncated: bool,
    pub rows: Vec<BTreeMap<String, Value>>,
}
