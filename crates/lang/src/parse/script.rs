//! Indented source shares the expression parser, types and backend with fn modules.
//! Keep one physical line per input line while lowering block boundaries.
use super::*;
use crate::program::Program as Procedures;
use anyhow::Context;
use serde::Serialize;
use std::fmt::Write;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Kind {
    Query,
    Program,
    Analysis,
}

#[derive(Debug, Clone, Serialize)]
pub enum Entry {
    Rva(u32),
    Export(String),
}

#[derive(Debug, Serialize)]
pub struct Target {
    pub image: String,
    pub entry: Entry,
}

#[derive(Debug)]
pub struct Module {
    pub program: Procedures,
    pub target: Option<Target>,
    pub strict: bool,
}

pub fn kind(source: &str) -> Option<Kind> {
    let mut found = None;
    for s in source.trim_start_matches('\u{feff}').lines() {
        let s = s.trim();
        if s.is_empty() || s.starts_with(['#']) || s.starts_with("//") {
            continue;
        }
        let mut p = parser(s);
        if found == Some(Kind::Analysis) && p.peek() == "def" {
            let mut head = parser(s);
            head.take("def");
            if !(head.ident().is_ok()
                && head.take("(")
                && head.ident().is_ok()
                && head.take(":")
                && head.take("Func"))
            {
                found = Some(Kind::Program);
            }
        }
        if found == Some(Kind::Analysis) {
            continue;
        }
        match p.peek() {
            "query" => found = Some(Kind::Query),
            "def" => found = Some(Kind::Program),
            "const" | "image" | "@" if found.is_none() => found = Some(Kind::Program),
            _ if found.is_none() => {
                if p.ident().is_ok() && p.take("=") && p.take("Image") {
                    found = Some(Kind::Analysis)
                } else {
                    return None;
                }
            }
            _ => {}
        }
    }
    found
}

pub(super) struct Line<'a> {
    pub(super) n: usize,
    pub(super) indent: usize,
    pub(super) words: Vec<&'a str>,
}

pub(super) fn lines(source: &str) -> Result<Vec<Line<'_>>> {
    ensure!(source.len() <= 1_048_576, "script exceeds 1 MiB");
    let mut lines = Vec::new();
    for (i, raw) in source.trim_start_matches('\u{feff}').lines().enumerate() {
        let n = i + 1;
        let indent = raw.len() - raw.trim_start_matches(' ').len();
        let mut p = parser(&raw[indent..]);
        let mut words = Vec::new();
        let mut stack = Vec::new();
        while !p.peek().is_empty() && p.peek() != "#" {
            ensure!(
                !raw[indent..].starts_with(char::is_whitespace),
                "line {n}: indent with spaces only"
            );
            let token = p.peek();
            match token {
                "[" => stack.push("]"),
                "(" => stack.push(")"),
                "]" | ")" => ensure!(stack.pop() == Some(token), "line {n}: mismatched delimiter"),
                "{" | "}" => bail!("line {n}: use indentation for blocks"),
                ";" if stack.last() != Some(&"]") => bail!("line {n}: one statement per line"),
                _ if token.starts_with("__vc_") => bail!("line {n}: reserved internal name"),
                _ if token.starts_with('"') => ensure!(
                    token.len() >= 2 && token.ends_with('"'),
                    "line {n}: unterminated string"
                ),
                _ => {}
            }
            ensure!(
                stack.len() <= 64 && words.len() < 4096,
                "line {n}: statement too large"
            );
            p.expect(token)?;
            words.push(token);
        }
        ensure!(stack.is_empty(), "line {n}: incomplete expression");
        if !words.is_empty() {
            ensure!(lines.len() < 8192, "script has too many statements");
            lines.push(Line { n, indent, words });
        }
    }
    Ok(lines)
}

pub(super) fn quoted(token: &str) -> Result<String> {
    let value = token
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .context("expected quoted name")?;
    ensure!(!value.is_empty(), "empty name");
    Ok(value.to_owned())
}

pub(super) fn entry(token: &str) -> Result<Entry> {
    if token.starts_with('"') {
        return Ok(Entry::Export(quoted(token)?));
    }
    let rva = if let Some(hex) = token.strip_prefix("0x") {
        u32::from_str_radix(hex, 16)?
    } else {
        token.parse()?
    };
    Ok(Entry::Rva(rva))
}

fn target(words: &[&str]) -> Result<Entry> {
    let [key, "=", value, tail @ ..] = words else {
        bail!("expected rva=number or export=\"name\"")
    };
    ensure!(
        tail.is_empty() || tail == [",", "abi", "=", "\"win64\""],
        "only the win64 ABI is supported"
    );
    let target = entry(value)?;
    ensure!(
        matches!(
            (*key, &target),
            ("rva", Entry::Rva(_)) | ("export", Entry::Export(_))
        ),
        "expected numeric rva or quoted export"
    );
    Ok(target)
}

fn parts<'a, 'b>(args: &'b [&'a str]) -> Result<Vec<&'b [&'a str]>> {
    let mut depth = 0;
    let mut start = 0;
    let mut out = vec![];
    for (i, &token) in args.iter().enumerate() {
        match token {
            "[" | "(" => depth += 1,
            "]" | ")" => {
                ensure!(depth > 0, "unexpected closing delimiter");
                depth -= 1;
            }
            "," if depth == 0 => {
                ensure!(i > start, "empty argument");
                out.push(&args[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    ensure!(depth == 0, "missing closing delimiter");
    if start < args.len() {
        out.push(&args[start..]);
    }
    Ok(out)
}

fn expr(tokens: &[&str]) -> Result<String> {
    ensure!(!tokens.is_empty(), "missing expression");
    for &s in tokens {
        ensure!(
            !matches!(
                s,
                "return"
                    | "var"
                    | "let"
                    | "while"
                    | "if"
                    | "else"
                    | "fn"
                    | "def"
                    | "="
                    | ":"
                    | "@"
                    | "#"
            ),
            "unexpected {s} in expression"
        );
    }
    Ok(tokens
        .iter()
        .map(|&s| match s {
            "and" => "&&",
            "or" => "||",
            "not" => "!",
            "True" => "true",
            "False" => "false",
            _ => s,
        })
        .collect::<Vec<_>>()
        .join(" "))
}

fn guard(kind: &str, n: usize, condition: &str) -> String {
    format!("if ! ( {condition} ) {{ __vc_stop {kind} {n}; }} ")
}

#[derive(Default)]
struct Contracts {
    before: String,
    after: String,
    bind: Option<Entry>,
    disjoint: Option<(String, String)>,
}

struct Lower<'a> {
    code: Vec<String>,
    types: BTreeMap<&'a str, &'a str>,
    result: &'a str,
    query: bool,
    contracts: Contracts,
}

impl<'a> Lower<'a> {
    fn block(&mut self, lines: &[Line<'a>], depth: usize) -> Result<()> {
        ensure!(depth <= 16, "blocks nested too deeply");
        let indent = lines[0].indent;
        let outer = self.types.clone();
        let mut i = 0;
        let mut chain: usize = 0;
        while i < lines.len() {
            let line = &lines[i];
            let n = line.n;
            let t = &line.words;
            ensure!(line.indent == indent, "line {n}: inconsistent indentation");
            let mut end = i + 1;
            while end < lines.len() && lines[end].indent > indent {
                end += 1;
            }
            let body = &lines[i + 1..end];
            let header = t.last() == Some(&":");
            ensure!(
                header != body.is_empty(),
                "line {n}: expected a colon and an indented body"
            );
            let out = &mut self.code[n - 1];
            if !matches!(t[0], "elif" | "else") {
                out.push_str(&"} ".repeat(chain.saturating_sub(1)));
                chain = 0;
            }
            let mut suffix = "}".to_owned();
            let mut iterator = None;
            match t.as_slice() {
                ["if" | "elif" | "while", cond @ .., ":"] if !self.query => {
                    if t[0] == "elif" {
                        ensure!(chain > 0, "line {n}: elif without if");
                        out.push_str("else ");
                        out.push_str("{ ");
                        chain += 1;
                    } else if t[0] == "if" {
                        chain = 1;
                    }
                    write!(
                        out,
                        "{} {} {{",
                        if t[0] == "while" { "while" } else { "if" },
                        expr(cond)?
                    )?;
                }
                ["else", ":"] if !self.query => {
                    ensure!(chain > 0, "line {n}: else without if");
                    out.push_str("else {");
                    suffix.push_str(&"}".repeat(chain - 1));
                    chain = 0;
                }
                ["for", name, "in", "range", "(", args @ .., ")", ":"] if !self.query => {
                    let args = parts(args)?;
                    let (lo, hi) = match args.as_slice() {
                        [hi] => ("0".into(), *hi),
                        [lo, hi] => (expr(lo)?, *hi),
                        _ => bail!("line {n}: expected range(end) or range(start, end)"),
                    };
                    let ty = hi
                        .iter()
                        .find_map(|s| self.types.get(*s).copied())
                        .unwrap_or("u64");
                    ensure!(
                        matches!(ty, "u32" | "u64"),
                        "line {n}: range requires unsigned bounds"
                    );
                    write!(
                        out,
                        "var __vc_i{n}: {ty} = {lo}; let __vc_end{n}: {ty} = {}; while __vc_i{n} < __vc_end{n} {{ let {name}: {ty} = __vc_i{n};",
                        expr(hi)?
                    )?;
                    suffix = format!("__vc_i{n} = __vc_i{n} + 1; }}");
                    ensure!(
                        !self.types.contains_key(name),
                        "line {n}: loop variable shadows an existing name"
                    );
                    self.types.insert(name, ty);
                    iterator = Some(*name);
                }
                ["return", value @ ..] if !header => {
                    ensure!(
                        depth == 1 && end == lines.len(),
                        "line {n}: use a single final return"
                    );
                    let value = expr(value)?;
                    if self.contracts.after.is_empty() {
                        write!(out, "return {value};")?;
                    } else {
                        write!(
                            out,
                            "let result: {} = {value}; {} return result;",
                            self.result, self.contracts.after
                        )?;
                    }
                }
                ["assert", test @ ..] if !self.query && !header => {
                    out.push_str(&guard("assert", n, &expr(test)?))
                }
                ["trap", "(", ")"] if !self.query => write!(out, "__vc_stop trap {n};")?,
                [name, ":", rest @ ..] if !header => {
                    let k = rest
                        .iter()
                        .position(|s| *s == "=")
                        .context("typed local needs an initializer")?;
                    ensure!(
                        k > 0 && (k == 1 || rest[0] == "["),
                        "line {n}: invalid type"
                    );
                    let binding = if self.query || rest[0] == "u8" {
                        "let"
                    } else {
                        "var"
                    };
                    write!(
                        out,
                        "{binding} {name}: {} = {};",
                        rest[..k].join(" "),
                        expr(&rest[k + 1..])?
                    )?;
                    self.types.insert(name, rest[0]);
                }
                _ if !self.query && !header => {
                    let k = t
                        .iter()
                        .position(|s| *s == "=")
                        .with_context(|| format!("line {n}: expected an assignment"))?;
                    ensure!(
                        k == 1 || (k > 3 && t[1] == "[" && t[k - 1] == "]"),
                        "line {n}: invalid assignment"
                    );
                    write!(out, "{} = {};", expr(&t[..k])?, expr(&t[k + 1..])?)?;
                }
                _ => bail!("line {n}: invalid statement for this function"),
            }
            if header {
                self.block(body, depth + 1)?;
                if let Some(name) = iterator {
                    self.types.remove(name);
                }
                write!(self.code[body.last().unwrap().n - 1], " {suffix}")?;
            }
            i = end;
        }
        self.code[lines.last().unwrap().n - 1].push_str(&"}".repeat(chain.saturating_sub(1)));
        self.types = outer;
        Ok(())
    }
}
fn lower(source: &str, formula: bool) -> Result<(String, Option<Target>, bool)> {
    let lines = lines(source)?;
    let mut ctx = Lower {
        code: vec![String::new(); source.lines().count()],
        types: BTreeMap::new(),
        result: "",
        query: formula,
        contracts: Contracts::default(),
    };
    let mut constants = String::new();
    let mut constant_types = BTreeMap::new();
    let mut image = None;
    let mut bound = None;
    let mut handle = None;
    let mut strict = false;
    let mut last_name = None;
    let mut seen = false;
    let mut query = None;
    let mut i = 0;
    while i < lines.len() {
        let line = &lines[i];
        let n = line.n;
        ensure!(line.indent == 0, "line {n}: unexpected indent");
        ensure!(
            bound.is_none() && query.is_none(),
            "line {n}: the entry must be last"
        );
        i += 1;
        match line.words.as_slice() {
            [id, "=", "Image", "(", path, ")"] if !formula && !seen && image.is_none() => {
                image = Some(quoted(path)?);
                handle = Some(*id);
            }
            [
                "verify",
                "(",
                id,
                ".",
                mode @ ("lift" | "entry"),
                "(",
                which,
                ")",
                ",",
                name,
                ")",
            ] if handle == Some(*id) && last_name == Some(*name) && i == lines.len() => {
                bound = Some(Target {
                    image: image.take().context("missing Image")?,
                    entry: entry(which)?,
                });
                strict = *mode == "lift";
            }
            ["image", path] if !formula && !seen && image.is_none() => image = Some(quoted(path)?),
            ["const", key, ":", ty, "=", value @ ..] if !seen => {
                ensure!(
                    constant_types.insert(*key, *ty).is_none(),
                    "line {n}: duplicate constant"
                );
                ensure!(
                    matches!(value, [_] | ["-", _])
                        && value
                            .last()
                            .is_some_and(|v| v.starts_with(|c: char| c.is_ascii_digit())
                                || matches!(*v, "True" | "False" | "true" | "false")),
                    "line {n}: expected a scalar literal"
                );
                write!(constants, "let {key}: {ty} = {}; ", expr(value)?)?;
            }
            ["@", tag, "(", args @ .., ")"] if !formula => match *tag {
                "target" => {
                    ensure!(ctx.contracts.bind.is_none(), "line {n}: repeated target");
                    ctx.contracts.bind = Some(target(args)?);
                }
                "require" | "ensure" => {
                    ensure!(!args.is_empty(), "line {n}: expected a predicate");
                    let dest = if *tag == "require" {
                        &mut ctx.contracts.before
                    } else {
                        &mut ctx.contracts.after
                    };
                    for item in parts(args)? {
                        if let ["disjoint", "(", a, ",", b, ")"] = item {
                            ensure!(
                                *tag == "require" && ctx.contracts.disjoint.is_none(),
                                "line {n}: expected one disjoint precondition"
                            );
                            ctx.contracts.disjoint = Some((a.to_string(), b.to_string()));
                        } else {
                            dest.push_str(&guard(tag, n, &expr(item)?));
                        }
                    }
                }
                _ => bail!("line {n}: unknown annotation @{tag}"),
            },
            [
                kind @ ("def" | "query"),
                name,
                "(",
                args @ ..,
                ")",
                "-",
                ">",
                ty,
                ":",
            ] => {
                seen = true;
                last_name = Some(*name);
                ensure!(
                    *kind == "def" || formula,
                    "line {n}: query must be the final declaration"
                );
                let begin = i;
                while i < lines.len() && lines[i].indent != 0 {
                    i += 1;
                }
                ensure!(begin < i, "line {n}: expected an indented body");
                ctx.types = constant_types.clone();
                ctx.result = ty;
                let mut params = Vec::new();
                let mut signature = vec![];
                let mut buffers = vec![];
                let mut setup = String::new();
                let mut checks = String::new();
                for arg in parts(args)? {
                    match arg {
                        [id, ":", "buf", "[", "u8", ",", length, "]"] if !formula => {
                            ensure!(
                                ctx.types.insert(id, "buf").is_none(),
                                "line {n}: duplicate buffer"
                            );
                            signature.push(format!("__vc_ptr_{id}: u64"));
                            buffers.push((*id, *length));
                            write!(setup, "__vc_buffer {id} __vc_ptr_{id} {length}; ")?;
                            write!(
                                checks,
                                "let __vc_end_{id}: u64 = __vc_ptr_{id} + {length}; "
                            )?;
                            checks.push_str(&guard(
                                "require",
                                n,
                                &format!("__vc_end_{id} >= __vc_ptr_{id}"),
                            ));
                        }
                        [id, ":", t] => {
                            ensure!(
                                ctx.types.insert(id, t).is_none(),
                                "line {n}: duplicate name {id}"
                            );
                            signature.push(format!("{id}: {t}"));
                            params.push(format!("symbolic<{t}>(\"{id}\")"));
                        }
                        _ => bail!("line {n}: expected name: type or name: buf[u8, length]"),
                    }
                }
                match (buffers.as_slice(), &ctx.contracts.disjoint) {
                    ([], None) | ([_], None) => {}
                    ([(a, x), (b, y)], Some((left, right)))
                        if (a == left && b == right) || (a == right && b == left) =>
                    {
                        checks.push_str(&guard("require",n,&format!("{x} == 0 || {y} == 0 || __vc_end_{a} <= __vc_ptr_{b} || __vc_end_{b} <= __vc_ptr_{a}")));
                    }
                    _ => bail!(
                        "line {n}: use at most two buffers and require disjoint(a, b) for the pair"
                    ),
                }
                if *kind == "query" {
                    query = Some(format!("emit {{ {name}: {name}({}) }}", params.join(",")));
                }
                write!(
                    ctx.code[n - 1],
                    "fn {name} ( {} ) -> {ty} {{ {setup} {constants} {checks} {}",
                    signature.join(", "),
                    ctx.contracts.before
                )?;
                ensure!(
                    ctx.code[n - 1].len() <= 65536,
                    "line {n}: declarations too large"
                );
                ctx.block(&lines[begin..i], 1)?;
                ctx.code[lines[i - 1].n - 1].push_str(" }");
                if let Some(entry) = ctx.contracts.bind.take() {
                    bound = Some(Target {
                        image: image.take().context("@target requires image \"path\"")?,
                        entry,
                    });
                }
                ctx.contracts = Contracts::default();
            }
            _ => bail!("line {n}: expected a typed def or query declaration"),
        }
    }
    ensure!(
        seen && ctx.contracts.disjoint.is_none()
            && ctx.contracts.bind.is_none()
            && ctx.contracts.before.is_empty()
            && ctx.contracts.after.is_empty(),
        "expected a function body"
    );
    ensure!(image.is_none(), "unused image declaration");
    if formula {
        ctx.code.push(query.context("expected a final query")?);
    }
    Ok((ctx.code.join("\n"), bound, strict))
}

pub fn program(source: &str) -> Result<Module> {
    let (text, target, strict) = lower(source, false)?;
    let mut p = parser(&text);
    let program = p
        .procedures(true)
        .map_err(|e| anyhow::anyhow!("{}: {e}", p.location()))?;
    Ok(Module {
        program,
        target,
        strict,
    })
}
pub(super) fn formula(source: &str) -> Result<crate::Formula> {
    let (text, _, _) = lower(source, true)?;
    let mut p = parser(&text);
    p.formula()
        .map_err(|e| anyhow::anyhow!("{}: {e}", p.location()))
}

// A plan has one immutable image and one chain of derived function values.
// Decode is deliberately usable without successful whole-function lifting.
#[derive(Debug)]
pub struct Inspection {
    pub target: Target,
    pub lift: bool,
    pub at: Option<u32>,
    pub steps: Vec<Step>,
    pub compare: bool,
}

#[derive(Debug)]
pub enum Step {
    Optimize,
    LocalMemory,
    DeadCode,
    Rules(String),
}

pub fn inspection(source: &str) -> Result<Inspection> {
    let lines = lines(source)?;
    let (first, tail) = lines.split_first().context("expected an Image")?;
    let [img, "=", "Image", "(", file, ")"] = first.words.as_slice() else {
        bail!("expected img = Image(\"file.dll\")")
    };
    ensure!(
        first.indent == 0 && tail.len() >= 2,
        "expected a function binding and inspection"
    );
    let mut steps = Vec::new();
    let mut rest = tail;
    let mut helper = None;
    if let [
        "def",
        name,
        "(",
        param,
        ":",
        "Func",
        ")",
        "-",
        ">",
        "Func",
        ":",
    ] = rest[0].words.as_slice()
    {
        ensure!(rest[0].indent == 0, "unexpected indent");
        helper = Some(*name);
        rest = &rest[1..];
        let depth = rest[0].indent;
        ensure!(depth > 0, "expected indented function body");
        loop {
            let (line, more) = rest.split_first().context("expected return of a Func")?;
            ensure!(
                line.indent == depth,
                "line {}: invalid function indentation",
                line.n
            );
            rest = more;
            match line.words.as_slice() {
                ["return", id] if id == param => break,
                [id, ".", method, "(", args @ .., ")"] if id == param => {
                    ensure!(steps.len() < 16, "too many passes");
                    steps.push(match (*method, args) {
                        ("optimize", []) => Step::Optimize,
                        ("optimize_local_memory", []) => Step::LocalMemory,
                        ("eliminate_dead_code", []) => Step::DeadCode,
                        ("apply", [path]) => Step::Rules(quoted(path)?),
                        _ => bail!("line {}: unknown Func operation", line.n),
                    });
                }
                _ => bail!("line {}: expected a Func method or return", line.n),
            }
        }
    }
    ensure!(
        rest.iter().all(|l| l.indent == 0),
        "unexpected indent outside a function"
    );
    let (binding, tail) = rest.split_first().context("missing function binding")?;
    let [
        original,
        "=",
        id,
        ".",
        mode @ ("lift" | "decode"),
        "(",
        key,
        ")",
    ] = binding.words.as_slice()
    else {
        bail!("expected fn = img.decode(entry) or fn = img.lift(entry)")
    };
    ensure!(id == img && original != img, "invalid image binding");
    let lift = *mode == "lift";
    let target = Target {
        image: quoted(file)?,
        entry: entry(key)?,
    };
    let (view, tail) = if let Some(helper) = helper {
        let (derive, tail) = tail.split_first().context("missing transformation")?;
        let [derived, "=", op, "(", arg, ")"] = derive.words.as_slice() else {
            bail!("expected a transformed binding")
        };
        ensure!(
            lift && *op == helper && arg == original && derived != original && derived != img,
            "expected transformation of the lifted function into a fresh name"
        );
        (derived, tail)
    } else {
        (original, tail)
    };
    let [request] = tail else {
        bail!("end the script with one inspect or verify call")
    };
    let mut compare = false;
    let at = match request.words.as_slice() {
        ["inspect", "(", id, ")"] | ["inspect", "(", id, ".", "ops", "(", ")", ")"]
            if id == view =>
        {
            None
        }
        ["inspect", "(", id, ".", "at", "(", rva, ")", ")"] if id == view => {
            let Entry::Rva(at) = entry(rva)? else {
                bail!("at requires an exact instruction RVA")
            };
            Some(at)
        }
        ["verify", "(", a, ",", b, ")"] if lift && a == original && b == view && a != b => {
            compare = true;
            None
        }
        _ => bail!("expected inspect(fn), inspect(fn.at(rva)) or verify(original, derived)"),
    };
    Ok(Inspection {
        target,
        lift,
        at,
        steps,
        compare,
    })
}
