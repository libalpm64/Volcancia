//! Compile the checked-in rules using the same typed VC frontend as the
//! language crate. Only the syntax modules are shared: lang depends on IR.

use std::{collections::BTreeMap, fmt::Write};

#[allow(dead_code)]
#[path = "../lang/src/expr.rs"]
mod expr;
#[allow(dead_code)] // Array state is used only by the procedure parser.
#[path = "../lang/src/parse/shared.rs"]
mod parse;
use expr::{Binary, Expr, Field, Formula, Id, Source, Type, Unary};

// For wrapping arithmetic the low N bits depend only on the low N bits
// of each operand. Emit each live term once, at the output lane width.
// Signed i64 arithmetic can trap in VC, so it cannot use this shortcut.
struct Lane<'a> {
    formula: &'a Formula,
    width: u8,
    vex: bool,
    values: BTreeMap<Id, String>,
    code: String,
}

impl Lane<'_> {
    fn emit(&mut self, id: Id) -> Option<String> {
        if let Some(value) = self.values.get(&id) {
            return Some(value.clone());
        }
        let node = &self.formula.nodes[id];
        let w = self.width;
        if node.ty.bits()? < w {
            return None;
        }
        let op = match &node.expr {
            Expr::Symbol(key) if matches!(key.as_str(), "x" | "y") => return Some(key.clone()),
            Expr::Cast(input) => return self.emit(*input),
            Expr::Literal(n) => {
                let bits = n.as_u64().or_else(|| n.as_i64().map(|v| v as u64))?;
                format!("b.constant(I{w}, {bits})")
            }
            _ if node.ty == Type::I64 => return None,
            Expr::Unary(Unary::Complement, input) => {
                let x = self.emit(*input)?;
                if self.vex {
                    format!("b.emit(I{w}, Op::Not {{ source: {x} }})")
                } else {
                    writeln!(self.code, "let mask = b.constant(I{w}, u64::MAX);").ok()?;
                    format!("b.binary(I{w}, Binary::Xor, {x}, mask)")
                }
            }
            Expr::Unary(Unary::Negate, input) => {
                let x = self.emit(*input)?;
                writeln!(self.code, "let zero = b.constant(I{w}, 0);").ok()?;
                format!("b.binary(I{w}, Binary::Sub, zero, {x})")
            }
            Expr::Binary(kind, lhs, rhs) => {
                let kind = match kind {
                    Binary::Add => "Add",
                    Binary::Sub => "Sub",
                    Binary::Mul => "Mul",
                    Binary::BitAnd => "And",
                    Binary::BitOr => "Or",
                    Binary::BitXor => "Xor",
                    _ => return None,
                };
                let x = self.emit(*lhs)?;
                let y = self.emit(*rhs)?;
                format!("b.binary(I{w}, Binary::{kind}, {x}, {y})")
            }
            _ => return None,
        };
        let value = format!("v{id}");
        writeln!(self.code, "let {value} = {op};").ok()?;
        self.values.insert(id, value.clone());
        Some(value)
    }
}

fn compile(formula: &Formula, name: &str, id: Id) -> Option<String> {
    let width = formula.nodes[id].ty.bits()?;
    // Packed dword addition has distinct legacy and wide representations.
    if width == 32
        && let Expr::Cast(input) = formula.nodes[id].expr
        && let Expr::Binary(Binary::Add, x, y) = formula.nodes[input].expr
        && matches!(&formula.nodes[x].expr, Expr::Symbol(key) if key == "x")
        && matches!(&formula.nodes[y].expr, Expr::Symbol(key) if key == "y")
    {
        return Some("AddDwords".into());
    }
    let mut lane = Lane {
        formula,
        width,
        vex: name.starts_with('v'),
        values: BTreeMap::new(),
        code: String::new(),
    };
    let value = lane.emit(id)?;
    Some(format!(
        "Expression(I{width}, |b, x, y| {{ {} {value} }})",
        lane.code
    ))
}

#[cfg(not(test))]
fn main() -> anyhow::Result<()> {
    use anyhow::{Context, ensure};
    use std::{env, fs, path::PathBuf};
    const RULES: &str = "rules/binary.vc";
    for path in [RULES, "../lang/src/expr.rs", "../lang/src/parse/shared.rs"] {
        println!("cargo:rerun-if-changed={path}");
    }
    let source = fs::read_to_string(RULES)?;
    let mut rows = BTreeMap::new();
    let formula = parse::parse_formula(&source, |key, row| {
        rows.insert(key.to_owned(), row);
    })
    .context(RULES)?;
    // Intrinsic patterns refer to the fixed input layout by name. Reject
    // incompatible layouts before any of those patterns can be selected.
    let mut code = format!("binary_rules!(@inputs {source}\n);\n");
    code.push_str(
        "#[allow(unused_variables)]\npub(super) fn binary_rule(name: &str) -> Option<Rule> {\nmatch name {\n",
    );
    for (name, &id) in &formula.columns {
        ensure!(
            matches!(
                formula.nodes[id].ty,
                Type::U8 | Type::U16 | Type::U32 | Type::U64
            ),
            "{RULES}: {name} must return an unsigned lane"
        );
        let rule = compile(&formula, name, id)
            .unwrap_or_else(|| format!("binary_rules!({}\n)", rows[name]));
        writeln!(code, "{name:?} => Some({rule}),")?;
    }
    code.push_str("_ => None,\n}\n}\n");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(out.join("binary_rules.rs"), code)?;
    Ok(())
}

#[cfg(test)]
#[path = "../../tests/unit/ir/rule_compiler.rs"]
mod tests;
