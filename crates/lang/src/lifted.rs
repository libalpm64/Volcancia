//! Bounded, lossless slices of a single verified frame. No expression is
//! evaluated here. In particular, a load never becomes a guessed constant.
use anyhow::{Result, ensure};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use volcanica_ir::{Definition, Exit, Function, Location, Op, Value};

#[derive(Debug, Serialize)]
pub struct Expression {
    pub root: Value,
    pub nodes: Vec<Definition>,
    pub inputs: Vec<Input>,
    pub truncated: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Input {
    pub value: Value,
    pub block: u32,
    pub bits: u8,
    #[serde(flatten)]
    pub source: Source,
}

#[derive(Debug, Clone, Serialize)]
#[serde(tag = "source", rename_all = "snake_case")]
pub enum Source {
    Parameter { location: Location, entry: bool },
    CallResult { location: Location, site_rva: u32 },
    Limit { rva: u32 },
}

pub struct Expressions<'a> {
    definitions: BTreeMap<Value, (u32, &'a Definition)>,
    inputs: BTreeMap<Value, Input>,
}

impl<'a> Expressions<'a> {
    pub fn new(f: &'a Function) -> Result<Self> {
        f.verify()?;
        Ok(Self::verified(f))
    }

    pub(crate) fn verified(f: &'a Function) -> Self {
        let mut definitions = BTreeMap::new();
        let mut inputs = BTreeMap::new();
        for (&block, b) in &f.blocks {
            for d in &b.definitions {
                definitions.insert(d.value, (block, d));
            }
            for (&location, &value) in &b.params {
                inputs.insert(
                    value,
                    Input {
                        value,
                        block,
                        bits: location.ty().bits(),
                        source: Source::Parameter {
                            location,
                            entry: block == f.range.begin_rva,
                        },
                    },
                );
            }
            if let Exit::Call { site } = &b.exit {
                for (&location, &value) in &site.outputs {
                    inputs.insert(
                        value,
                        Input {
                            value,
                            block,
                            bits: location.ty().bits(),
                            source: Source::CallResult {
                                location,
                                site_rva: b.exit_rva,
                            },
                        },
                    );
                }
            }
        }
        Self {
            definitions,
            inputs,
        }
    }

    /// Follow data operands only, in operand order. Forwarding annotations
    /// reference the original frame and are not additional data dependencies.
    pub fn get(&self, root: Value, limit: usize) -> Result<Expression> {
        ensure!(
            self.definitions.contains_key(&root) || self.inputs.contains_key(&root),
            "unknown SSA value {root}"
        );
        Ok(self.slice(root, limit))
    }
    pub(crate) fn slice(&self, root: Value, limit: usize) -> Expression {
        let mut result = Expression {
            root,
            nodes: vec![],
            inputs: vec![],
            truncated: false,
        };
        let mut stack = vec![(root, false)];
        let mut seen = BTreeSet::new();
        let mut remaining = limit;
        while let Some((value, done)) = stack.pop() {
            if done {
                result.nodes.push(self.definitions[&value].1.clone());
            } else if seen.insert(value) {
                if let Some(input) = self.inputs.get(&value) {
                    result.inputs.push(input.clone());
                    continue;
                }
                let (block, d) = self.definitions[&value];
                if remaining == 0 {
                    result.truncated = true;
                    result.inputs.push(Input {
                        value,
                        block,
                        bits: d.ty.bits(),
                        source: Source::Limit { rva: d.rva },
                    });
                    continue;
                }
                remaining -= 1;
                stack.push((value, true));
                let start = stack.len();
                let mut op = d.op;
                op.operands(|v| stack.push((*v, false)));
                stack[start..].reverse();
            }
        }
        result
    }
}

pub(crate) fn kind(op: Op) -> serde_json::Value {
    let mut row = serde_json::json!(op);
    if row.get("kind").is_some() {
        row["kind"].take()
    } else {
        row["op"].take()
    }
}
