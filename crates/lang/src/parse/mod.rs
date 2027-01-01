//! Resolve names and check field types before examining any image.
use super::Program;
include!("shared.rs");

mod program;
pub mod script;
pub use program::compile_program;

type Parser<'a> = Syntax<'a, program::Arrays<'a>>;

fn parser(source: &str) -> Parser<'_> {
    syntax(source)
}

impl<'a> ArrayReads<'a> for program::Arrays<'a> {
    fn read_array(p: &mut Parser<'a>, name: &str, level: usize) -> Result<Option<Id>> {
        if p.arrays.names.contains_key(name) {
            return p.array_read(level).map(Some);
        }
        Ok(None)
    }
}

impl<'a> Parser<'a> {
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
        let columns = self.projection(|_, _| {})?;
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
    parse_formula(source, |_, _| {})
}

/// Compile and prove every local rule before inspecting any function.
pub fn compile_pass(source: &str) -> Result<super::Pass> {
    let mut parser = parser(source);
    parser
        .pass()
        .map_err(|e| anyhow::anyhow!("{}: {e}", parser.location()))
}
