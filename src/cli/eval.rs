use anyhow::{Context, Result, ensure};
use clap::Args;
use serde_json::Value;
use std::{collections::BTreeMap, fs, path::PathBuf};
use volcanica::lang;

#[derive(Args)]
pub(super) struct Options {
    /// Standalone formula in UTF-8.
    script: PathBuf,
    /// Supply an integer or boolean. Repeat to bind more inputs.
    #[arg(long, value_name = "NAME=VALUE")]
    set: Vec<String>,
    /// Print the typed residual graph and output values as JSON.
    #[arg(long)]
    pub(super) json: bool,
    /// Check types without evaluating the formula.
    #[arg(long,conflicts_with_all=["set","json"])]
    check: bool,
}

pub(super) fn run(options: Options) -> Result<()> {
    let path = &options.script;
    let source = fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    if lang::script::kind(&source) == Some(lang::script::Kind::Analysis) {
        ensure!(
            options.set.is_empty(),
            "inspection scripts have no symbolic inputs"
        );
        return super::script::inspect(path, &source, options.check, None);
    }
    let formula = lang::compile_formula(source.trim_start_matches('\u{feff}'))
        .map_err(|e| anyhow::anyhow!("{}:{e}", path.display()))?;
    if options.check {
        println!("OK ({} symbolic inputs)", formula.inputs().len());
        return Ok(());
    }
    let mut bindings = BTreeMap::new();
    for arg in options.set {
        let (name, raw) = arg.split_once('=').context("expected NAME=VALUE")?;
        let value = if let Some(hex) = raw.strip_prefix("0x") {
            Value::from(u64::from_str_radix(hex, 16).context("invalid hexadecimal input")?)
        } else {
            serde_json::from_str(raw).context("expected an integer or boolean")?
        };
        ensure!(
            bindings.insert(name.to_owned(), value).is_none(),
            "duplicate input {name}"
        );
    }
    let result = formula.evaluate(&bindings)?;
    if options.json {
        println!("{}", serde_json::to_string_pretty(&result)?);
    } else {
        display(&result);
    }
    Ok(())
}

// Render from the shared graph once per node. Bound inlining even when a
// repeated subexpression would expand exponentially as a printed tree.
fn display(result: &lang::Evaluation) {
    let mut text = Vec::<String>::new();
    for (i, node) in result.nodes.iter().enumerate() {
        let arg = |key: &str| &text[node[key].as_u64().unwrap() as usize];
        let ty = node["type"].as_str().unwrap();
        let mut line = match node["op"].as_str().unwrap() {
            "symbol" => node["name"].as_str().unwrap().to_owned(),
            "literal" => node["value"].to_string(),
            "cast" => format!("{ty}({})", arg("input")),
            "negate" => format!("-{}", arg("input")),
            "not" => format!("!{}", arg("input")),
            "complement" => format!("~{}", arg("input")),
            op => {
                let symbol = match op {
                    "add" => "+",
                    "sub" => "-",
                    "mul" => "*",
                    "div" => "/",
                    "rem" => "%",
                    "shl" => "<<",
                    "shr" => ">>",
                    "bit_or" => "|",
                    "bit_and" => "&",
                    "bit_xor" => "^",
                    "and" => "&&",
                    "or" => "||",
                    "equal" => "==",
                    "different" => "!=",
                    "less" => "<",
                    "greater" => ">",
                    "at_most" => "<=",
                    "at_least" => ">=",
                    _ => op,
                };
                format!("({} {symbol} {})", arg("left"), arg("right"))
            }
        };
        if line.len() > 160 {
            println!("#{i}: {ty} = {line}");
            line = format!("#{i}");
        }
        text.push(line);
    }
    for (name, v) in &result.outputs {
        let ty = &result.types[name];
        let line = if let Some(id) = v.get("node").and_then(Value::as_u64) {
            text[id as usize].clone()
        } else {
            v.to_string()
        };
        println!("{name}: {ty} = {line}");
    }
}
