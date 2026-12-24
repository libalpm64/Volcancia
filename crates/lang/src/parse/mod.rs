//! Resolve names and check field types before examining any image.
use super::{
    Field, Program, Source, Type,
    expr::{Binary, Expr, Id, Node, Unary},
};
use anyhow::{Result, bail, ensure};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

mod program;
pub mod script;
pub use program::compile_program;

struct Helper {
    signature: Vec<Type>,
    output: Id,
    nodes: Vec<Node>,
}

const MAX_DEPTH: usize = 64;
struct Parser<'a> {
    source: Source,
    arrays: program::Arrays<'a>,
    helpers: BTreeMap<&'a str, Helper>,
    symbols: BTreeMap<&'a str, Id>,
    flexible: BTreeSet<Id>,
    in_helper: bool,
    expanded: usize,
    standalone: bool,
    short: bool,
    nodes: Vec<Node>,
    script: &'a str,
    rest: &'a str,
    function: &'a str,
    item: &'a str,
    bindings: BTreeMap<&'a str, Id>,
}

fn initial(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

impl<'a> Parser<'a> {
    fn skip(&mut self) {
        self.rest = self.rest.trim_start();
        while self.rest.starts_with("//") {
            self.rest = self
                .rest
                .split_once('\n')
                .map_or("", |(_, s)| s.trim_start());
        }
    }

    // Never advance past a bad token. Diagnostics refer to its start.
    fn peek(&mut self) -> &'a str {
        self.skip();
        let s = self.rest;
        let Some(first) = s.chars().next() else {
            return "";
        };
        if first == '"' {
            return s[1..].find(['"', '\n']).map_or(s, |i| &s[..i + 2]);
        }
        if first.is_ascii_alphanumeric() || first == '_' {
            let len = 1 + s[1..]
                .bytes()
                .take_while(|&b| initial(b) || b.is_ascii_digit())
                .count();
            return &s[..len];
        }
        if ["==", "!=", "&&", "||", "<=", ">=", "<<", ">>"]
            .iter()
            .any(|op| s.starts_with(op))
        {
            return &s[..2];
        }
        &s[..first.len_utf8()]
    }

    fn take(&mut self, token: &str) -> bool {
        if self.peek() != token {
            return false;
        }
        self.rest = &self.rest[token.len()..];
        true
    }

    fn expect(&mut self, token: &str) -> Result<()> {
        ensure!(self.take(token), "expected {token:?}");
        Ok(())
    }

    fn ident(&mut self) -> Result<&'a str> {
        let name = self.peek();
        ensure!(
            name.bytes().next().is_some_and(initial),
            "expected an identifier"
        );
        ensure!(
            !matches!(
                name,
                "analysis"
                    | "function"
                    | "for"
                    | "in"
                    | "where"
                    | "let"
                    | "emit"
                    | "true"
                    | "false"
                    | "uses"
                    | "provenance"
            ),
            "reserved name {name:?}"
        );
        self.rest = &self.rest[name.len()..];
        Ok(name)
    }

    fn collection(&mut self) -> Result<Source> {
        if !self.short || self.peek() == "f" {
            self.expect(self.function)?;
            self.expect(".")?;
        }
        if self.take("definitions") {
            return Ok(Source::Definitions);
        }
        if self.take("memory") {
            self.expect(".")?;
        }
        let source = match self.peek() {
            "loads" => Source::Loads,
            "stores" => Source::Stores,
            "accesses" => Source::Accesses,
            _ => bail!("expected definitions, loads, stores or accesses"),
        };
        self.ident()?;
        Ok(source)
    }

    fn push(&mut self, expr: Expr, ty: Type) -> Result<Id> {
        let depth = match &expr {
            Expr::Simplify(a) | Expr::Cast(a) | Expr::Unary(_, a) => self.nodes[*a].depth + 1,
            Expr::Binary(_, a, b) => self.nodes[*a].depth.max(self.nodes[*b].depth) + 1,
            _ => 1,
        };
        ensure!(depth <= MAX_DEPTH, "expression exceeds {MAX_DEPTH} levels");
        let id = self.nodes.len();
        self.nodes.push(Node { ty, depth, expr });
        Ok(id)
    }

    fn read(&mut self, field: Field) -> Result<Id> {
        self.push(Expr::Read(field), field.ty())
    }

    fn field(&mut self) -> Result<Id> {
        use Field::*;
        let field = match self.peek() {
            "rva" => Rva,
            "block" => Block,
            "id" => Id,
            "bits" => Bits,
            "op" => Op,
            "kind" => Kind,
            "expression" => Expression,
            "stack" if self.source != Source::Definitions => Stack,
            "stack_offset" if self.source != Source::Definitions => StackOffset,
            _ => bail!("unknown field for {:?}", self.source),
        };
        self.ident()?;
        self.read(field)
    }

    fn type_name(&mut self) -> Result<Type> {
        let ty = Type::parse(self.peek())
            .ok_or_else(|| anyhow::anyhow!("expected an integer type, bool or string"))?;
        self.ident()?;
        Ok(ty)
    }

    // Only unannotated integer literals may acquire a context-dependent
    // width. Nonliteral values require an explicit conversion.
    fn coerce(&mut self, id: Id, expected: Type) -> Result<Id> {
        let ty = self.nodes[id].ty;
        if ty == expected {
            return Ok(id);
        }
        if ty == Type::I64 && expected.integer() && self.flexible.contains(&id) {
            let Expr::Literal(v) = &self.nodes[id].expr else {
                unreachable!()
            };
            ensure!(expected.accepts(v), "literal {v} does not fit {expected}");
            return self.push(Expr::Literal(v.clone()), expected);
        }
        bail!("expected {expected}, found {ty}")
    }

    fn helper(&mut self) -> Result<()> {
        let name = self.ident()?;
        ensure!(
            !self.helpers.contains_key(name)
                && !matches!(name, "symbolic" | "simplify")
                && Type::parse(name).is_none(),
            "invalid or duplicate function {name}"
        );
        self.in_helper = true;
        let signature = self.parameters()?;
        self.helper_body(name, signature)
    }

    fn parameters(&mut self) -> Result<Vec<Type>> {
        self.expect("(")?;
        let mut signature = vec![];
        if !self.take(")") {
            loop {
                let arg = self.ident()?;
                ensure!(
                    !self.bindings.contains_key(arg),
                    "duplicate parameter {arg}"
                );
                self.expect(":")?;
                let ty = self.type_name()?;
                let id = self.push(Expr::Param(signature.len()), ty)?;
                self.bindings.insert(arg, id);
                signature.push(ty);
                if self.take(")") {
                    break;
                }
                self.expect(",")?;
            }
        }
        Ok(signature)
    }

    fn helper_body(&mut self, name: &'a str, signature: Vec<Type>) -> Result<()> {
        let result = if self.take("-") {
            self.expect(">")?;
            Some(self.type_name()?)
        } else {
            None
        };
        self.expect("{")?;
        while self.take("let") {
            self.binding()?;
        }
        self.take("return");
        let mut output = self.expression(1, 0)?;
        if let Some(ty) = result {
            output = self.coerce(output, ty)?;
        }
        self.take(";");
        self.expect("}")?;
        self.helpers.insert(
            name,
            Helper {
                signature,
                output,
                nodes: std::mem::take(&mut self.nodes),
            },
        );
        self.bindings.clear();
        self.flexible.clear();
        self.in_helper = false;
        Ok(())
    }

    fn call(&mut self, name: &'a str, level: usize) -> Result<Id> {
        self.expect("(")?;
        if matches!(name, "zext" | "sext" | "trunc") && !self.helpers.contains_key(name) {
            let value = self.expression(1, level + 1)?;
            self.expect(",")?;
            let ty = self.type_name()?;
            self.expect(")")?;
            let from = self.nodes[value].ty;
            let (Some(a), Some(b)) = (from.bits(), ty.bits()) else {
                bail!("integer conversion required")
            };
            let signed = matches!(from, Type::I8 | Type::I16 | Type::I32 | Type::I64);
            ensure!(
                match name {
                    "zext" => !signed && a < b,
                    "sext" => signed && a < b,
                    _ => a > b,
                },
                "invalid {name} from {from} to {ty}"
            );
            return self.push(Expr::Cast(value), ty);
        }
        if let Some(ty) = Type::parse(name).filter(|t| t.integer()) {
            let n = self.expression(1, level + 1)?;
            self.expect(")")?;
            ensure!(
                self.nodes[n].ty.integer(),
                "integer conversion needs an integer"
            );
            return self.push(Expr::Cast(n), ty);
        }
        let count=self.helpers.get(name).ok_or_else(||anyhow::anyhow!("unknown function {name}. Declare functions before use. Recursion is unsupported"))?.signature.len();
        let mut args = Vec::new();
        if !self.take(")") {
            loop {
                ensure!(args.len() < count, "{name} expects {count} arguments");
                let arg = self.expression(1, level + 1)?;
                let ty = self.helpers[name].signature[args.len()];
                args.push(self.coerce(arg, ty)?);
                if self.take(")") {
                    break;
                }
                self.expect(",")?;
            }
        }
        ensure!(args.len() == count, "{name} expects {count} arguments");
        // Fresh IDs isolate locals. References to an argument share its
        // original node, including repeated references in nested helpers.
        let helper = &self.helpers[name];
        let output = helper.output;
        let size = helper.nodes.len();
        ensure!(
            self.expanded + size <= 65_536,
            "function expansion exceeds 65536 nodes"
        );
        self.expanded += size;
        let mut ids = Vec::with_capacity(size);
        for i in 0..size {
            let node = &self.helpers[name].nodes[i];
            let ty = node.ty;
            let expr = match node.expr.clone() {
                Expr::Param(n) => {
                    ids.push(args[n]);
                    continue;
                }
                Expr::Cast(a) => Expr::Cast(ids[a]),
                Expr::Unary(op, a) => Expr::Unary(op, ids[a]),
                Expr::Binary(op, a, b) => Expr::Binary(op, ids[a], ids[b]),
                e @ Expr::Literal(_) => e,
                _ => unreachable!("helpers have only parameters and pure expressions"),
            };
            ids.push(self.push(expr, ty)?);
        }
        Ok(ids[output])
    }

    fn symbol(&mut self) -> Result<Id> {
        ensure!(
            self.standalone && !self.in_helper,
            "symbolic inputs belong in a standalone formula"
        );
        self.expect("<")?;
        let ty = self.type_name()?;
        ensure!(
            ty.integer() || ty == Type::Bool,
            "expected an integer or bool symbol"
        );
        self.expect(">")?;
        self.expect("(")?;
        let token = self.peek();
        let name = token
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .ok_or_else(|| anyhow::anyhow!("expected quoted symbol name"))?;
        ensure!(
            name.bytes().next().is_some_and(initial)
                && name.bytes().all(|b| initial(b) || b.is_ascii_digit()),
            "invalid symbol name"
        );
        self.expect(token)?;
        self.expect(")")?;
        if let Some(&id) = self.symbols.get(name) {
            ensure!(self.nodes[id].ty == ty, "conflicting types for {name}");
            return Ok(id);
        }
        let id = self.push(Expr::Symbol(name.to_owned()), ty)?;
        self.symbols.insert(name, id);
        Ok(id)
    }

    fn literal_number(&mut self, n: i64) -> Result<Id> {
        let id = self.push(Expr::Literal(Value::from(n)), Type::I64)?;
        self.flexible.insert(id);
        Ok(id)
    }

    fn atom(&mut self, level: usize) -> Result<Id> {
        let token = self.peek();
        if self.take("(") {
            let id = self.expression(1, level + 1)?;
            self.expect(")")?;
            return Ok(id);
        }
        if self.arrays.names.contains_key(token) {
            return self.array_read(level);
        }
        if matches!(token, "!" | "-" | "~") {
            self.expect(token)?;
            let op = match token {
                "!" => Unary::Not,
                "~" => Unary::Complement,
                _ => Unary::Negate,
            };
            if token == "-" && self.take("9223372036854775808") {
                return self.literal_number(i64::MIN);
            }
            let id = self.expression(11, level + 1)?;
            let ty = op.result(self.nodes[id].ty)?;
            if token == "-"
                && self.flexible.contains(&id)
                && let Expr::Literal(v) = &self.nodes[id].expr
                && let Some(n) = v.as_i64().and_then(i64::checked_neg)
            {
                return self.literal_number(n);
            }
            return self.push(Expr::Unary(op, id), ty);
        }
        if let Some(quoted) = token.strip_prefix('"') {
            let Some(text) = quoted.strip_suffix('"') else {
                bail!("expected a double-quoted string")
            };
            self.expect(token)?;
            return self.push(Expr::Literal(Value::from(text)), Type::String);
        }
        if matches!(token, "true" | "false") {
            self.expect(token)?;
            return self.push(Expr::Literal(Value::from(token == "true")), Type::Bool);
        }
        if token.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            let number = if let Some(hex) = token.strip_prefix("0x") {
                u64::from_str_radix(hex, 16)
            } else {
                token.parse()
            };
            let n = number.map_err(|_| anyhow::anyhow!("expected a 64-bit integer"))?;
            self.expect(token)?;
            if let Ok(n) = i64::try_from(n) {
                return self.literal_number(n);
            }
            ensure!(
                token.starts_with("0x"),
                "use hexadecimal for unsigned values above i64::MAX"
            );
            return self.push(Expr::Literal(Value::from(n)), Type::U64);
        }
        if token.bytes().next().is_some_and(initial) && !matches!(token, "provenance" | "uses") {
            let saved = self.rest;
            self.expect(token)?;
            if token == "symbolic"
                && self.standalone
                && self.peek() == "<"
                && !self.bindings.contains_key(token)
            {
                return self.symbol();
            }
            if self.peek() == "(" {
                if token == "expression"
                    && !self.short
                    && !self.in_helper
                    && !self.standalone
                    && !self.helpers.contains_key(token)
                {
                    self.expect("(")?;
                    self.expect(self.item)?;
                    self.expect(")")?;
                    return self.read(Field::Expression);
                }
                if token == "simplify" {
                    ensure!(
                        self.standalone && !self.in_helper,
                        "simplify is for standalone formulas"
                    );
                    self.expect("(")?;
                    let arg = self.expression(1, level + 1)?;
                    self.expect(")")?;
                    return self.push(Expr::Simplify(arg), self.nodes[arg].ty);
                }
                return self.call(token, level);
            }
            self.rest = saved;
        }
        if matches!(token, "provenance" | "uses") {
            ensure!(
                !self.in_helper && !self.standalone,
                "only queries can access IR facts"
            );
            ensure!(
                token == "uses" || self.source == Source::Loads,
                "provenance requires a memory.loads iterator"
            );
            self.expect(token)?;
            if !self.short {
                self.expect("(")?;
                self.expect(self.item)?;
                self.expect(")")?;
            }
            return self.read(if token == "uses" {
                Field::Uses
            } else {
                Field::Provenance
            });
        }
        if let Some(&id) = self.bindings.get(token) {
            self.ident()?;
            return Ok(id);
        }
        ensure!(
            !self.in_helper && !self.standalone,
            "expected a local binding or a function call"
        );
        if !self.short {
            ensure!(
                self.take(self.item),
                "expected {:?} or a local binding",
                self.item
            );
            self.expect(".")?;
        }
        self.field()
    }

    // Precedence climbing keeps both syntaxes on the same expression grammar.
    fn expression(&mut self, min: u8, level: usize) -> Result<Id> {
        ensure!(level <= MAX_DEPTH, "expression exceeds {MAX_DEPTH} levels");
        let mut lhs = self.atom(level)?;
        if self.take(".") {
            let field = match (self.nodes[lhs].ty, self.peek()) {
                (Type::Uses, "count") => Field::UseCount,
                (Type::Provenance, "confidence") => Field::Confidence,
                (Type::Provenance, "proven_bytes") => Field::ProvenBytes,
                (ty, name) => bail!("unknown field {name:?} on {ty}"),
            };
            self.ident()?;
            lhs = self.read(field)?;
        }
        while let Some((op, priority)) = Binary::parse(self.peek()) {
            if priority < min {
                break;
            }
            let start = self.rest;
            let token = self.peek();
            self.expect(token)?;
            let mut rhs = self.expression(priority + 1, level + 1)?;
            let (lt, rt) = (self.nodes[lhs].ty, self.nodes[rhs].ty);
            if !matches!(op, Binary::Shl | Binary::Shr) && lt != rt && lt.integer() && rt.integer()
            {
                if self.flexible.contains(&lhs) {
                    lhs = self.coerce(lhs, rt)?;
                } else if self.flexible.contains(&rhs) {
                    rhs = self.coerce(rhs, lt)?;
                }
            }
            let ty = op
                .result(self.nodes[lhs].ty, self.nodes[rhs].ty)
                .inspect_err(|_| self.rest = start)?;
            lhs = self.push(Expr::Binary(op, lhs, rhs), ty)?;
        }
        Ok(lhs)
    }

    fn binding(&mut self) -> Result<()> {
        let key = self.peek();
        ensure!(
            key != self.item && key != self.function && !self.bindings.contains_key(key),
            "duplicate binding {key:?}"
        );
        self.ident()?;
        let annotation = if self.take(":") {
            Some(self.type_name()?)
        } else {
            None
        };
        self.expect("=")?;
        let start = self.rest;
        let mut id = self.expression(1, 0)?;
        if let Some(ty) = annotation {
            id = self.coerce(id, ty).inspect_err(|_| self.rest = start)?;
        }
        self.flexible.remove(&id);
        self.bindings.insert(key, id);
        self.take(";");
        Ok(())
    }

    fn program(&mut self) -> Result<Program> {
        while self.take("fn") {
            self.helper()?;
        }
        self.short = self.take("from");
        let name = if self.short {
            self.function = "f";
            self.source = self.collection()?;
            "query".to_owned()
        } else {
            self.expect("analysis")?;
            let name = self.ident()?.to_owned();
            self.expect("(")?;
            self.take("function");
            self.function = self.ident()?;
            self.expect(")")?;
            self.expect("{")?;
            self.expect("for")?;
            ensure!(
                self.peek() != self.function,
                "iterator shadows function parameter"
            );
            self.item = self.ident()?;
            self.expect("in")?;
            self.source = self.collection()?;
            self.expect("{")?;
            while self.take("let") {
                self.binding()?;
            }
            name
        };
        let filter = if self.take("where") {
            let start = self.rest;
            let id = self.expression(1, 0)?;
            if self.nodes[id].ty != Type::Bool {
                self.rest = start;
                bail!("where requires bool, found {}", self.nodes[id].ty);
            }
            Some(id)
        } else {
            None
        };
        let columns = self.projection()?;
        if !self.short {
            for _ in 0..3 {
                self.expect("}")?;
            }
        }
        ensure!(self.peek().is_empty(), "unexpected text after analysis");
        Ok(Program {
            name,
            source: self.source,
            nodes: std::mem::take(&mut self.nodes),
            filter,
            columns,
        })
    }
    fn projection(&mut self) -> Result<BTreeMap<String, Id>> {
        if self.short {
            self.expect("select")?;
        } else {
            self.expect("emit")?;
            self.expect("{")?;
        }
        let mut columns = BTreeMap::new();
        loop {
            let key = self.peek();
            ensure!(
                !columns.contains_key(key),
                "duplicate output column {key:?}"
            );
            let start = self.rest;
            if self.short && matches!(key, "uses" | "provenance") {
                self.expect(key)?;
            } else {
                self.ident()?;
            }
            let id = if self.take(":") {
                self.expression(1, 0)?
            } else if self.short {
                self.rest = start;
                self.atom(0)?
            } else {
                *self
                    .bindings
                    .get(key)
                    .ok_or_else(|| anyhow::anyhow!("expected ':' or a local binding"))?
            };
            columns.insert(key.to_owned(), id);
            if !self.take(",") || self.peek() == "}" || (self.short && self.peek().is_empty()) {
                break;
            }
        }
        Ok(columns)
    }

    fn formula(&mut self) -> Result<super::Formula> {
        self.standalone = true;
        while self.take("fn") {
            self.helper()?;
        }
        while self.take("let") {
            self.binding()?;
        }
        let columns = self.projection()?;
        self.expect("}")?;
        ensure!(self.peek().is_empty(), "unexpected text after formula");
        Ok(super::Formula {
            columns,
            nodes: std::mem::take(&mut self.nodes),
        })
    }

    fn pass(&mut self) -> Result<super::Pass> {
        let mut rules = Vec::new();
        let mut names = BTreeSet::new();
        self.in_helper = true;
        while self.take("rule") {
            ensure!(rules.len() < 64, "at most 64 rules per pass");
            let name = self.ident()?;
            ensure!(names.insert(name), "duplicate rule {name}");
            let params = self.parameters()?;
            self.expect("{")?;
            let pattern = self.expression(1, 0)?;
            self.expect("=")?;
            self.expect(">")?;
            let rhs = self.expression(1, 0)?;
            let replacement = self.coerce(rhs, self.nodes[pattern].ty)?;
            self.take(";");
            self.expect("}")?;
            rules.push(
                super::pass::Rule::new(name, &params, &self.nodes, pattern, replacement)
                    .map_err(|e| anyhow::anyhow!("rule {name}: {e}"))?,
            );
            self.nodes.clear();
            self.bindings.clear();
            self.flexible.clear();
        }
        ensure!(
            !rules.is_empty() && self.peek().is_empty(),
            "expected a rule declaration"
        );
        Ok(super::Pass { rules })
    }

    fn location(&self) -> String {
        let prefix = &self.script[..self.script.len() - self.rest.len()];
        let line = 1 + prefix.bytes().filter(|&b| b == b'\n').count();
        let col = 1 + prefix.rsplit('\n').next().unwrap_or("").chars().count();
        format!("{line}:{col}")
    }
}

/// Compile one analysis. Syntax and type errors include a one-based line and column.
pub fn compile(source: &str) -> Result<Program> {
    let mut parser = parser(source);
    parser
        .program()
        .map_err(|err| anyhow::anyhow!("{}: {err}", parser.location()))
}

/// Compile a standalone formula. It has no dependency on a lifted image.
pub fn compile_formula(source: &str) -> Result<super::Formula> {
    if script::kind(source) == Some(script::Kind::Query) {
        return script::formula(source);
    }
    let mut parser = parser(source);
    parser
        .formula()
        .map_err(|err| anyhow::anyhow!("{}: {err}", parser.location()))
}

/// Compile and prove every local rule before inspecting any function.
pub fn compile_pass(source: &str) -> Result<super::Pass> {
    let mut parser = parser(source);
    parser
        .pass()
        .map_err(|e| anyhow::anyhow!("{}: {e}", parser.location()))
}

fn parser(source: &str) -> Parser<'_> {
    Parser {
        arrays: program::Arrays::default(),
        helpers: BTreeMap::new(),
        symbols: BTreeMap::new(),
        flexible: BTreeSet::new(),
        expanded: 0,
        standalone: false,
        in_helper: false,
        source: Source::Definitions,
        nodes: vec![],
        short: false,
        script: source,
        rest: source,
        item: "",
        function: "",
        bindings: BTreeMap::new(),
    }
}
