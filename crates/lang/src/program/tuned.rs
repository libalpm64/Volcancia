//! Optional, closed translation of typed program nodes for the GNU x64
//! object backend. No user identifiers or source fragments become C++.
use super::*;
use crate::expr::{Binary, Expr, Unary};
use std::fmt::Write;

#[derive(Debug, Default, Serialize)]
pub struct Tuning {
    pub loops_unrolled: usize,
    pub invariants_hoisted: usize,
    pub multiplies_reduced: usize,
    pub hinted_branches: usize,
    pub prefetch_sites: usize,
    pub vector_ops: usize,
    pub training_rows: usize,
}

#[derive(Default)]
pub struct Profile {
    rows: usize,
    counts: BTreeMap<(usize, usize), (u64, u64)>,
}

impl Profile {
    pub fn record(&mut self, run: &Execution) {
        self.rows += 1;
        for (f, counts) in run.visits.iter().enumerate() {
            for (i, &n) in counts.iter().enumerate() {
                let entry = self.counts.entry((f, i)).or_default();
                entry.0 += run.fallthrough[f][i];
                entry.1 += n;
            }
        }
    }
}

fn word(t: Type) -> &'static str {
    if t.word_bits() == Type::U32 { "W" } else { "U" }
}
fn atom(a: Atom) -> String {
    match a {
        Atom::Constant(x) => format!("{x}ULL"),
        Atom::Local(s) => format!("s{s}"),
    }
}
fn condition(ty: Type, op: Test, a: Atom, b: Atom) -> String {
    let cast = match ty {
        Type::I32 => "int32_t",
        Type::I64 => "int64_t",
        _ => word(ty),
    };
    let symbol = match op {
        Test::Lt => "<",
        Test::Le => "<=",
        Test::Eq => "==",
        Test::Ge => ">=",
        Test::Gt => ">",
        Test::Ne => "!=",
    };
    format!("({cast}({}) {symbol} {cast}({}))", atom(a), atom(b))
}

struct Output<'a> {
    source: String,
    stats: Tuning,
    profile: &'a Profile,
    prefetch: bool,
}

impl Output<'_> {
    fn expression(&mut self, formula: &Formula) -> Result<String> {
        // Use local temporaries so shared subexpressions remain linear in size.
        for (i, node) in formula.nodes.iter().enumerate() {
            let ty = word(node.ty);
            let value = match &node.expr {
                Expr::Symbol(s) => {
                    let n = s
                        .strip_prefix('s')
                        .context("missing input slot")?
                        .parse::<usize>()?;
                    format!("s{n}")
                }
                Expr::Literal(v) => format!("{}ULL", v.as_u64().context("invalid word")?),
                Expr::Cast(a) => format!("t{a}"),
                Expr::Unary(Unary::Complement, a) => format!("~t{a}"),
                Expr::Unary(Unary::Negate, a) => format!("0U-t{a}"),
                Expr::Binary(Binary::AShr, a, b) => {
                    let signed = if ty == "W" { "int32_t" } else { "int64_t" };
                    format!("{signed}(t{a}) >> t{b}")
                }
                Expr::Binary(op, a, b) => {
                    let symbol = match op {
                        Binary::Mul => "*",
                        Binary::Add => "+",
                        Binary::Sub => "-",
                        Binary::BitAnd => "&",
                        Binary::BitXor => "^",
                        Binary::BitOr => "|",
                        Binary::Shr => ">>",
                        Binary::Shl => "<<",
                        _ => anyhow::bail!("unsupported tuned operation"),
                    };
                    let power = |id: usize| match &formula.nodes[id].expr {
                        Expr::Literal(n) => n.as_u64().filter(|v| v.is_power_of_two()),
                        _ => None,
                    };
                    if *op == Binary::Mul
                        && let Some((n, input)) = power(*a)
                            .map(|n| (n, b))
                            .or_else(|| power(*b).map(|n| (n, a)))
                    {
                        self.stats.multiplies_reduced += 1;
                        format!("t{input} << {}", n.trailing_zeros())
                    } else {
                        format!("t{a} {symbol} t{b}")
                    }
                }
                _ => anyhow::bail!("unsupported tuned term"),
            };
            writeln!(self.source, "const {ty} t{i}={ty}({value});")?;
        }
        Ok(format!("t{}", formula.columns["value"]))
    }

    fn element(&mut self, p: &Procedure, a: usize, i: Atom) -> Result<String> {
        let n = p.arrays[a].length;
        let index = atom(i);
        if matches!(i, Atom::Local(_)) {
            writeln!(self.source, "if(U({index}) >= {n}) __builtin_trap();")?;
            let ahead = 64 / p.arrays[a].stride();
            if self.prefetch && n > ahead {
                writeln!(
                    self.source,
                    "if(U({index}) < {}) __builtin_prefetch(&a{a}[U({index})+{ahead}],0,3);",
                    n - ahead
                )?;
                self.stats.prefetch_sites += 1;
            }
        }
        Ok(format!("a{a}[{index}]"))
    }
    fn value(&mut self, p: &Procedure, rhs: &Rhs) -> Result<String> {
        Ok(match rhs {
            Rhs::Expression { formula, .. } => self.expression(formula)?,
            Rhs::Call {
                function,
                arguments,
            } => format!(
                "f{function}({})",
                arguments
                    .iter()
                    .copied()
                    .map(atom)
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            Rhs::Select {
                ty,
                test,
                left,
                right,
                yes,
                no,
            } => format!(
                "{} ? {} : {}",
                condition(*ty, *test, *left, *right),
                atom(*yes),
                atom(*no)
            ),
            Rhs::Load { array, index } => self.element(p, *array, *index)?,
        })
    }

    fn predicate(&mut self, f: usize, i: usize, s: &Statement) -> String {
        let Statement::Branch {
            ty,
            left,
            right,
            test,
            ..
        } = s
        else {
            unreachable!()
        };
        let cond = condition(*ty, *test, *left, *right);
        if let Some(&(yes, n)) = self.profile.counts.get(&(f, i))
            && n > 0
        {
            self.stats.hinted_branches += 1;
            // Smoothed empirical likelihood. A missing outcome stays possible.
            let probability = (yes as f64 + 1.0) / (n as f64 + 2.0);
            format!("__builtin_expect_with_probability({cond},1,{probability:.10})")
        } else {
            cond
        }
    }

    fn statement(&mut self, p: &Procedure, f: usize, i: usize) -> Result<()> {
        self.source.push_str("{\n");
        match &p.statements[i] {
            Statement::Trap { .. } => writeln!(self.source, "__builtin_trap();")?,
            Statement::Set { slot, value } => {
                let v = self.value(p, value)?;
                writeln!(self.source, "s{slot}={v};")?;
            }
            Statement::Return(rhs) => {
                let v = self.value(p, rhs)?;
                writeln!(self.source, "return {v};")?;
            }
            Statement::Branch { otherwise, .. } => {
                let cond = self.predicate(f, i, &p.statements[i]);
                writeln!(self.source, "if(!({cond})) goto L{otherwise};")?;
            }
            Statement::Jump(j) => writeln!(self.source, "goto L{j};")?,
            Statement::Init { array, values } => {
                for (n, &a) in values.iter().enumerate() {
                    writeln!(self.source, "a{array}[{n}]={};", atom(a))?;
                }
            }
            Statement::Store {
                array,
                index,
                value,
            } => {
                let dest = self.element(p, *array, *index)?;
                writeln!(self.source, "{dest}={};", atom(*value))?;
            }
            Statement::Map {
                dst,
                left,
                right,
                xor,
            } => {
                let a = &p.arrays[*dst];
                let lanes = 16 / a.stride();
                let chunks = a.length / lanes;
                self.stats.vector_ops += chunks;
                let op = if *xor {
                    "_mm_xor_si128"
                } else if lanes == 4 {
                    "_mm_add_epi32"
                } else {
                    "_mm_add_epi64"
                };
                for k in 0..chunks {
                    let j = k * lanes;
                    writeln!(
                        self.source,
                        "_mm_storeu_si128((__m128i*)&a{dst}[{j}],{op}(_mm_loadu_si128((const __m128i*)&a{left}[{j}]),_mm_loadu_si128((const __m128i*)&a{right}[{j}])));"
                    )?;
                }
                for j in chunks * lanes..a.length {
                    writeln!(
                        self.source,
                        "a{dst}[{j}]=a{left}[{j}] {} a{right}[{j}];",
                        if *xor { "^" } else { "+" }
                    )?;
                }
            }
        }
        self.source.push_str("}\n");
        Ok(())
    }
    fn simple_loop(&mut self, p: &Procedure, f: usize, head: usize) -> Result<Option<usize>> {
        let Statement::Branch { otherwise: end, .. } = p.statements[head] else {
            return Ok(None);
        };
        if end <= head + 2
            || end - head > 34
            || !matches!(p.statements[end-1],Statement::Jump(j) if j==head)
        {
            return Ok(None);
        }
        let body = head + 1..end - 1;
        if body.clone().any(|i| {
            !matches!(
                p.statements[i],
                Statement::Set { .. } | Statement::Store { .. }
            )
        }) {
            return Ok(None);
        }
        // An incoming edge to any interior site precludes structured expansion.
        if p.statements.iter().any(|s| match s {
            Statement::Jump(j) | Statement::Branch { otherwise: j, .. } => *j > head && *j < end,
            _ => false,
        }) {
            return Ok(None);
        }
        let mut written = vec![false; p.slots.len()];
        for i in body.clone() {
            if let Statement::Set { slot, .. } = p.statements[i] {
                written[slot] = true;
            }
        }
        let cond = self.predicate(f, head, &p.statements[head]);
        writeln!(self.source, "if({cond}) {{")?;
        let mut rest = vec![];
        for i in body {
            if let Statement::Set {
                slot,
                value: Rhs::Expression { slots, .. },
            } = &p.statements[i]
                && !p.slots[*slot].mutable
                && slots.iter().all(|&s| !written[s])
            {
                self.statement(p, f, i)?;
                written[*slot] = false;
                self.stats.invariants_hoisted += 1;
            } else {
                rest.push(i);
            }
        }
        // Each copy has a guard, including partial groups and wrapping counters.
        self.source.push_str("do {\n");
        for n in 0..4 {
            if n != 0 {
                writeln!(self.source, "if(!({cond})) break;")?;
            }
            for &i in &rest {
                self.statement(p, f, i)?;
            }
        }
        writeln!(self.source, "}} while({cond});\n}}")?;
        self.stats.loops_unrolled += 1;
        Ok(Some(end))
    }

    fn procedure(&mut self, p: &Procedure, f: usize) -> Result<()> {
        let args = p.slots[..p.parameters]
            .iter()
            .enumerate()
            .map(|(i, s)| format!("{} s{i}", word(s.ty)))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(self.source, "static {} f{f}({args}) {{", word(p.result))?;
        for (i, s) in p.slots.iter().enumerate().skip(p.parameters) {
            writeln!(self.source, "{} s{i};", word(s.ty))?;
        }
        for (i, a) in p.arrays.iter().enumerate() {
            writeln!(
                self.source,
                "alignas(16) {} a{i}[{}];",
                word(a.ty),
                a.length
            )?;
        }
        let mut i = 0;
        while i < p.statements.len() {
            writeln!(self.source, "L{i}:")?;
            if let Some(end) = self.simple_loop(p, f, i)? {
                i = end;
            } else {
                self.statement(p, f, i)?;
                i += 1;
            }
        }
        self.source.push_str("}\n");
        Ok(())
    }
}

impl Program {
    /// Translate only a checked source program. The export wrapper exposes
    /// raw word bits using the same four-register convention as the SDK.
    pub fn tuned_source(
        &self,
        symbol: &str,
        profile: &Profile,
        prefetch: bool,
    ) -> Result<(String, Tuning)> {
        ensure!(
            self.entry().arrays.iter().all(|a| a.buffer.is_none()),
            "buffer programs require the checked backend"
        );
        ensure!(
            !symbol.is_empty()
                && symbol.bytes().enumerate().all(|(i, b)| b == b'_'
                    || b.is_ascii_alphabetic()
                    || i > 0 && b.is_ascii_digit()),
            "invalid export symbol"
        );
        let mut out = Output {
            source: String::from(
                "#include <cstdint>\n#include <emmintrin.h>\nusing U=uint64_t; using W=uint32_t;\n",
            ),
            stats: Tuning {
                training_rows: profile.rows,
                ..Default::default()
            },
            profile,
            prefetch,
        };
        for (i, p) in self.functions().iter().enumerate() {
            out.procedure(p, i)?;
        }
        let args = (0..self.entry().parameters)
            .map(|i| format!("U x{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let names = (0..self.entry().parameters)
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            out.source,
            "extern \"C\" U {symbol}({args}){{ return f{}({names}); }}",
            self.functions().len() - 1
        )?;
        Ok((out.source, out.stats))
    }
}
