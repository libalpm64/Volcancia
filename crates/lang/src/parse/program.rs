use super::*;
use crate::{
    Formula,
    program::{Array, Atom, Procedure, Program, Rhs, Slot, Statement, Test},
};
use anyhow::Context;

fn word(ty: Type) -> Result<Type> {
    ensure!(
        matches!(ty.word_bits(), Type::U32 | Type::U64),
        "expected a 32-bit or 64-bit integer, found {ty}"
    );
    Ok(ty)
}

fn identifier(name: &str) -> Result<()> {
    ensure!(
        !matches!(
            name,
            "fn" | "var" | "return" | "if" | "while" | "else" | "simplify" | "symbolic"
        ) && Type::parse(name).is_none(),
        "reserved name {name}"
    );
    Ok(())
}

// Array reads become explicit operations in evaluation order. Scalar
// formulas never see memory and cannot cache a read across a write.
#[derive(Default)]
pub(super) struct Arrays<'a> {
    pub(super) names: BTreeMap<&'a str, (usize, Array)>,
    base: usize,
    pending: Vec<(Slot, Rhs)>,
}

impl Arrays<'_> {
    fn flush(&mut self, f: &mut Procedure) {
        for (info, value) in self.pending.drain(..) {
            let slot = f.slots.len();
            f.slots.push(info);
            f.statements.push(Statement::Set { slot, value });
        }
    }
}

impl<'a> Parser<'a> {
    fn temporary(&mut self, ty: Type, value: Rhs) -> Result<usize> {
        let id = self.arrays.base + self.arrays.pending.len();
        ensure!(id < 64, "too many slots including array temporaries");
        self.arrays.pending.push((
            Slot {
                name: format!("$tmp{id}"),
                ty,
                mutable: false,
            },
            value,
        ));
        Ok(id)
    }

    fn materialize(&mut self, id: Id) -> Result<Atom> {
        if let Ok(atom) = self.simple(id) {
            return Ok(atom);
        }
        let slot = self.temporary(word(self.nodes[id].ty)?, self.project(id)?)?;
        Ok(Atom::Local(slot))
    }

    fn subscript(&mut self, a: &Array, level: usize) -> Result<Atom> {
        self.expect("[")?;
        let id = self.expression(1, level + 1)?;
        self.expect("]")?;
        if let Expr::Literal(n) = &self.nodes[id].expr {
            let index = n.as_u64().context("array index must be unsigned")?;
            ensure!(
                a.buffer.is_some() || index < a.length as u64,
                "index {index} out of bounds for {} (length {})",
                a.name,
                a.length
            );
            return Ok(Atom::Constant(index));
        }
        ensure!(
            matches!(self.nodes[id].ty, Type::U32 | Type::U64),
            "array index must be unsigned"
        );
        self.materialize(id)
    }

    pub(super) fn array_read(&mut self, level: usize) -> Result<Id> {
        let key = self.ident()?;
        let (array, a) = self.arrays.names[key].clone();
        let index = self.subscript(&a, level)?;
        let id = self.temporary(a.ty, Rhs::Load { array, index })?;
        self.push(Expr::Param(id), a.ty)
    }

    fn array_element(&mut self, ty: Type) -> Result<Atom> {
        let id = self.expression(1, 0)?;
        let id = self.coerce(id, ty)?;
        self.materialize(id)
    }

    fn array_length(&mut self) -> Result<usize> {
        let token = self.peek();
        let n = token
            .parse::<usize>()
            .context("expected a fixed array length")?;
        ensure!((1..=128).contains(&n), "array length must be 1..128");
        self.expect(token)?;
        Ok(n)
    }

    fn array_declaration(&mut self, key: &'a str, mutable: bool, f: &mut Procedure) -> Result<()> {
        let vector = matches!(self.peek(), "u32x4" | "u64x2");
        let (ty, length) = if vector {
            if self.take("u32x4") {
                (Type::U32, 4)
            } else {
                self.expect("u64x2")?;
                (Type::U64, 2)
            }
        } else {
            self.expect("[")?;
            let ty = word(self.type_name()?)?;
            ensure!(
                !ty.signed_word(),
                "use unsigned array storage with explicit signed casts"
            );
            self.expect(";")?;
            let length = self.array_length()?;
            self.expect("]")?;
            (ty, length)
        };
        self.expect("=")?;
        self.expect("[")?;
        let first = self.array_element(ty)?;
        let values = if self.take(";") {
            ensure!(
                self.array_length()? == length,
                "array repeat length mismatch"
            );
            vec![first; length]
        } else {
            let mut values = vec![first];
            while self.take(",") && self.peek() != "]" {
                ensure!(values.len() < length, "too many array elements");
                values.push(self.array_element(ty)?);
            }
            ensure!(values.len() == length, "expected {length} array elements");
            values
        };
        self.expect("]")?;
        self.arrays.flush(f);
        let array = f.arrays.len();
        let info = Array {
            buffer: None,
            vector,
            name: key.to_owned(),
            ty,
            length,
            mutable,
        };
        self.arrays.names.insert(key, (array, info.clone()));
        f.arrays.push(info);
        f.statements.push(Statement::Init { array, values });
        Ok(())
    }

    fn simple(&self, id: Id) -> Result<Atom> {
        Ok(match &self.nodes[id].expr {
            Expr::Literal(n) => Atom::Constant(if let Some(v) = n.as_u64() {
                v
            } else {
                let raw = n.as_i64().context("invalid integer")?;
                if self.nodes[id].ty == Type::I32 {
                    raw as u32 as u64
                } else {
                    raw as u64
                }
            }),
            Expr::Param(i) => Atom::Local(*i),
            _ => bail!("use a local or a literal here, bind the computation with let first"),
        })
    }

    // Retain only the expression's dependencies. Slot numbers stay stable
    // across loop iterations and distinct lexical scopes.
    fn project(&self, root: Id) -> Result<Rhs> {
        let mut required = BTreeSet::from([root]);
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            let mut push = |v| {
                if required.insert(v) {
                    stack.push(v)
                }
            };
            match self.nodes[id].expr {
                Expr::Unary(_, a) | Expr::Cast(a) => push(a),
                Expr::Binary(_, a, b) => {
                    push(a);
                    push(b)
                }
                Expr::Literal(_) | Expr::Param(_) => {}
                _ => bail!("unsupported expression"),
            }
        }
        let mut nodes = vec![];
        let mut slots = vec![];
        let mut map = BTreeMap::new();
        for id in required {
            let mut node = self.nodes[id].clone();
            node.expr = match node.expr {
                Expr::Param(i) => {
                    slots.push(i);
                    Expr::Symbol(format!("s{i}"))
                }
                Expr::Cast(a) if self.nodes[a].ty == Type::I32 && node.ty.bits() == Some(64) => {
                    // Translate sign extension using word operations.
                    let wide = nodes.len();
                    nodes.push(Node {
                        ty: Type::U64,
                        depth: node.depth,
                        expr: Expr::Cast(map[&a]),
                    });
                    nodes.push(Node {
                        ty: Type::U64,
                        depth: 1,
                        expr: Expr::Literal(32.into()),
                    });
                    nodes.push(Node {
                        ty: Type::U64,
                        depth: node.depth + 1,
                        expr: Expr::Binary(Binary::Shl, wide, wide + 1),
                    });
                    Expr::Binary(Binary::AShr, wide + 2, wide + 1)
                }
                Expr::Cast(a) => Expr::Cast(map[&a]),
                Expr::Unary(op, a) => Expr::Unary(op, map[&a]),
                Expr::Binary(Binary::Div | Binary::Rem, ..) if node.ty.signed_word() => {
                    bail!("signed division and remainder are unsupported in programs")
                }
                Expr::Binary(Binary::Shr, a, b) if self.nodes[a].ty.signed_word() => {
                    Expr::Binary(Binary::AShr, map[&a], map[&b])
                }
                Expr::Binary(op, a, b) => Expr::Binary(op, map[&a], map[&b]),
                Expr::Literal(ref v) if node.ty.signed_word() => Expr::Literal(
                    node.ty
                        .word_bits()
                        .number(i128::from(v.as_i64().context("invalid signed literal")?))?,
                ),
                expr => expr,
            };
            // Byte loads are zero-extended into a word slot by the backend.
            if node.ty == Type::U8 {
                ensure!(
                    matches!(node.expr, Expr::Symbol(_)),
                    "extend a loaded byte before arithmetic"
                );
                node.ty = Type::U32;
            }
            node.ty = node.ty.word_bits();
            map.insert(id, nodes.len());
            nodes.push(node);
        }
        ensure!(slots.len() <= 4, "use at most four locals per expression");
        let formula = Formula {
            columns: BTreeMap::from([("value".to_owned(), map[&root])]),
            nodes,
        };
        Ok(Rhs::Expression { formula, slots })
    }

    fn comparison(&self, id: Id) -> Result<(Type, Test, Atom, Atom)> {
        let Expr::Binary(op, l, r) = self.nodes[id].expr else {
            bail!("expected comparison")
        };
        let test = match op {
            Binary::Equal => Test::Eq,
            Binary::Different => Test::Ne,
            Binary::Less => Test::Lt,
            Binary::AtMost => Test::Le,
            Binary::Greater => Test::Gt,
            Binary::AtLeast => Test::Ge,
            _ => bail!("expected comparison"),
        };
        Ok((
            word(self.nodes[l].ty)?,
            test,
            self.simple(l)?,
            self.simple(r)?,
        ))
    }

    // The preferred outcome falls through. Each leaf flushes only its
    // own array reads so a skipped right operand cannot fault.
    fn condition(
        &mut self,
        f: &mut Procedure,
        id: Id,
        fall_true: bool,
    ) -> Result<(Vec<usize>, Vec<usize>)> {
        match self.nodes[id].expr {
            Expr::Binary(op @ (Binary::Or | Binary::And), a, b) => {
                let and = op == Binary::And;
                let (mut yes, mut no) = self.condition(f, a, and)?;
                let onward = if and { &mut yes } else { &mut no };
                for i in onward.drain(..) {
                    Self::set_target(f, i);
                }
                let (y, n) = self.condition(f, b, fall_true)?;
                yes.extend(y);
                no.extend(n);
                Ok((yes, no))
            }
            Expr::Unary(Unary::Not, a) => {
                let (y, n) = self.condition(f, a, !fall_true)?;
                Ok((n, y))
            }
            _ => {
                // Materialize composite scalar operands at the branch, preserving
                // short circuit order. Pending reads are already in source order.
                let (ty, test, left, right) = match self.comparison(id) {
                    Ok(v) => v,
                    Err(err) => {
                        let Expr::Binary(op, l, r) = self.nodes[id].expr else {
                            return Err(err);
                        };
                        let test = match op {
                            Binary::Equal => Test::Eq,
                            Binary::Different => Test::Ne,
                            Binary::Less => Test::Lt,
                            Binary::AtMost => Test::Le,
                            Binary::Greater => Test::Gt,
                            Binary::AtLeast => Test::Ge,
                            _ => return Err(err),
                        };
                        ensure!(
                            self.arrays.pending.is_empty(),
                            "bind the computed array value before comparing it"
                        );
                        self.arrays.base = f.slots.len();
                        (
                            word(self.nodes[l].ty)?,
                            test,
                            self.materialize(l)?,
                            self.materialize(r)?,
                        )
                    }
                };
                let needed = [left, right]
                    .iter()
                    .filter_map(|a| match a {
                        Atom::Local(i) => Some(*i + 1),
                        _ => None,
                    })
                    .max()
                    .unwrap_or(0);
                let count = needed.saturating_sub(f.slots.len());
                ensure!(
                    count <= self.arrays.pending.len(),
                    "missing condition operand"
                );
                for (info, value) in self.arrays.pending.drain(..count) {
                    let slot = f.slots.len();
                    f.slots.push(info);
                    f.statements.push(Statement::Set { slot, value });
                }
                let at = f.statements.len();
                f.statements.push(Statement::Branch {
                    ty,
                    left,
                    right,
                    test: if fall_true { test } else { test.inverse() },
                    otherwise: 0,
                });
                Ok(if fall_true {
                    (vec![], vec![at])
                } else {
                    (vec![at], vec![])
                })
            }
        }
    }

    fn select_value(&mut self, expected: Option<Type>) -> Result<(Rhs, Type)> {
        self.expect("select")?;
        self.expect("(")?;
        let id = self.expression(1, 0)?;
        let (ty, test, left, right) = self.comparison(id)?;
        self.expect(",")?;
        let mut yes = self.expression(1, 0)?;
        self.expect(",")?;
        let mut no = self.expression(1, 0)?;
        self.expect(")")?;
        let result = expected.unwrap_or_else(|| {
            if self.flexible.contains(&yes) {
                self.nodes[no].ty
            } else {
                self.nodes[yes].ty
            }
        });
        word(result)?;
        yes = self.coerce(yes, result)?;
        no = self.coerce(no, result)?;
        Ok((
            Rhs::Select {
                ty,
                test,
                left,
                right,
                yes: self.simple(yes)?,
                no: self.simple(no)?,
            },
            result,
        ))
    }

    fn rhs(&mut self, functions: &[Procedure], expected: Option<Type>) -> Result<(Rhs, Type)> {
        let name = self.peek();
        let saved = self.rest;
        if name == "select"
            && !self.bindings.contains_key(name)
            && !self.arrays.names.contains_key(name)
            && !functions.iter().any(|f| f.name == name)
        {
            return self.select_value(expected);
        }
        if let Some(function) = functions.iter().position(|f| f.name == name) {
            self.expect(name)?;
            if self.take("(") {
                let f = &functions[function];
                let mut arguments = vec![];
                for (i, param) in f.slots[..f.parameters].iter().enumerate() {
                    if i != 0 {
                        self.expect(",")?;
                    }
                    let id = self.expression(1, 0)?;
                    let id = self.coerce(id, param.ty)?;
                    arguments.push(self.simple(id)?);
                }
                self.expect(")")?;
                ensure!(
                    expected.is_none_or(|ty| ty == f.result),
                    "wrong return width from {name}"
                );
                return Ok((
                    Rhs::Call {
                        function,
                        arguments,
                    },
                    f.result,
                ));
            }
            self.rest = saved;
        }
        let mut id = self.expression(1, 0)?;
        if let Some(ty) = expected {
            id = self.coerce(id, ty)?;
        }
        let ty = self.nodes[id].ty;
        // A whole right-hand-side load can go directly to the destination.
        if let Expr::Param(slot) = self.nodes[id].expr
            && slot >= self.arrays.base
            && slot + 1 == self.arrays.base + self.arrays.pending.len()
            && let Some((_, value)) = self.arrays.pending.pop()
        {
            return Ok((value, ty));
        }
        Ok((self.project(id)?, word(ty)?))
    }

    fn set_target(f: &mut Procedure, at: usize) {
        let next = f.statements.len();
        match &mut f.statements[at] {
            Statement::Branch { otherwise, .. } => *otherwise = next,
            Statement::Jump(target) => *target = next,
            _ => unreachable!(),
        }
    }

    fn statements(
        &mut self,
        f: &mut Procedure,
        functions: &[Procedure],
        depth: usize,
    ) -> Result<()> {
        ensure!(depth <= 16, "blocks nested too deeply");
        self.expect("{")?;
        let outer = self.bindings.clone();
        let outer_arrays = self.arrays.names.clone();
        while !self.take("}") {
            ensure!(
                f.statements.len() < 512 && self.nodes.len() < 8192,
                "function too large"
            );
            self.arrays.base = f.slots.len();
            if self.take("__vc_buffer") {
                let key = self.ident()?;
                identifier(key)?;
                let pointer = self.ident()?;
                let length = self.ident()?;
                self.expect(";")?;
                let param = |name: &str| {
                    f.slots[..f.parameters]
                        .iter()
                        .position(|s| s.name == name && s.ty == Type::U64)
                        .context("buffer requires a u64 length parameter")
                };
                let buffer = crate::program::Buffer {
                    pointer: param(pointer)?,
                    length: param(length)?,
                };
                ensure!(
                    !self.bindings.contains_key(key)
                        && !self.arrays.names.contains_key(key)
                        && pointer.starts_with("__vc_ptr_")
                        && depth == 0,
                    "invalid buffer declaration"
                );
                let info = Array {
                    buffer: Some(buffer),
                    vector: false,
                    name: key.to_owned(),
                    ty: Type::U8,
                    length: 0, // external extent comes from the length parameter
                    mutable: true,
                };
                self.arrays
                    .names
                    .insert(key, (f.arrays.len(), info.clone()));
                f.arrays.push(info);
                continue;
            }
            if self.take("__vc_stop") {
                let reason = match self.peek() {
                    "assert" => "assertion",
                    "require" => "precondition",
                    "ensure" => "postcondition",
                    "trap" => "trap",
                    _ => bail!("unknown guard"),
                };
                let label = self.peek();
                self.expect(label)?;
                let token = self.peek();
                let line = token.parse()?;
                self.expect(token)?;
                self.expect(";")?;
                f.statements.push(Statement::Trap { reason, line });
                continue;
            }
            if self.take("return") {
                ensure!(depth == 0, "use one final return outside nested blocks");
                let (value, _) = self.rhs(functions, Some(f.result))?;
                self.arrays.flush(f);
                f.statements.push(Statement::Return(value));
                self.take(";");
                self.expect("}")?;
                return Ok(());
            }
            let looping = self.take("while");
            if looping || self.take("if") {
                let head = f.statements.len();
                let cond = self.expression(1, 0)?;
                let (yes, no) = self.condition(f, cond, true)?;
                ensure!(self.arrays.pending.is_empty(), "unconsumed condition reads");
                for site in yes {
                    Self::set_target(f, site);
                }
                self.statements(f, functions, depth + 1)?;
                if looping {
                    f.statements.push(Statement::Jump(head));
                    for site in no {
                        Self::set_target(f, site);
                    }
                } else if self.take("else") {
                    let jump = f.statements.len();
                    f.statements.push(Statement::Jump(0));
                    for site in no {
                        Self::set_target(f, site);
                    }
                    self.statements(f, functions, depth + 1)?;
                    Self::set_target(f, jump);
                } else {
                    for site in no {
                        Self::set_target(f, site);
                    }
                }
                continue;
            }
            let mutable = self.take("var");
            let declare = mutable || self.take("let");
            let key = self.ident()?;
            identifier(key)?;
            if let Some((array, a)) = self.arrays.names.get(key).cloned() {
                ensure!(!declare, "duplicate local {key}");
                ensure!(a.mutable, "cannot assign to {key}, declare a var");
                if self.take("=") {
                    ensure!(a.buffer.is_none(), "buffers require indexed access");
                    let l = self.ident()?;
                    let xor = if self.take("^") {
                        true
                    } else {
                        self.expect("+")?;
                        false
                    };
                    let r = self.ident()?;
                    let lookup = |name: &str| -> Result<usize> {
                        let (i, b) = self
                            .arrays
                            .names
                            .get(name)
                            .context("expected a local array")?;
                        ensure!(
                            b.ty == a.ty && b.length == a.length,
                            "mismatched array shape"
                        );
                        Ok(*i)
                    };
                    f.statements.push(Statement::Map {
                        dst: array,
                        left: lookup(l)?,
                        right: lookup(r)?,
                        xor,
                    });
                    self.take(";");
                    continue;
                }
                let index = self.subscript(&a, 0)?;
                self.expect("=")?;
                let value = self.array_element(a.ty)?;
                self.arrays.flush(f);
                f.statements.push(Statement::Store {
                    array,
                    index,
                    value,
                });
                self.take(";");
                continue;
            }
            let (mut slot, ty) = if declare {
                ensure!(!self.bindings.contains_key(key), "duplicate local {key}");
                let typed = self.take(":");
                if typed && matches!(self.peek(), "[" | "u32x4" | "u64x2") {
                    self.array_declaration(key, mutable, f)?;
                    self.take(";");
                    continue;
                }
                (
                    f.slots.len(),
                    if typed {
                        if !mutable && self.take("u8") {
                            Some(Type::U8)
                        } else {
                            Some(word(self.type_name()?)?)
                        }
                    } else {
                        None
                    },
                )
            } else {
                let id = *self
                    .bindings
                    .get(key)
                    .with_context(|| format!("unknown local {key}"))?;
                let Expr::Param(i) = self.nodes[id].expr else {
                    unreachable!()
                };
                ensure!(f.slots[i].mutable, "cannot assign to {key}, declare a var");
                (i, Some(f.slots[i].ty))
            };
            self.expect("=")?;
            let (value, ty) = self.rhs(functions, ty)?;
            if ty == Type::U8 {
                ensure!(
                    matches!(value, Rhs::Load { .. }),
                    "a byte local requires a buffer load"
                );
            }
            self.arrays.flush(f);
            if declare {
                ensure!(f.slots.len() < 64, "too many slots");
                slot = f.slots.len();
                let id = self.push(Expr::Param(slot), ty)?;
                self.bindings.insert(key, id);
                f.slots.push(Slot {
                    name: key.to_owned(),
                    ty,
                    mutable,
                });
            }
            f.statements.push(Statement::Set { slot, value });
            self.take(";");
        }
        self.bindings = outer;
        self.arrays.names = outer_arrays;
        ensure!(depth != 0, "expected a final return");
        Ok(())
    }

    pub(super) fn procedures(&mut self, named_entry: bool) -> Result<Program> {
        let mut functions = Vec::<Procedure>::new();
        let mut depths = Vec::new();
        self.in_helper = true;
        while self.take("fn") {
            ensure!(functions.len() < 32, "too many procedures");
            self.bindings.clear();
            self.arrays = Arrays::default();
            self.nodes.clear();
            self.flexible.clear();
            let name = self.ident()?;
            identifier(name)?;
            ensure!(
                !functions.iter().any(|f| f.name == name),
                "duplicate function {name}"
            );
            let args = self.parameters()?;
            ensure!(args.len() <= 4, "at most four arguments");
            let mut slots = vec![];
            for (i, ty) in args.iter().enumerate() {
                let key = self.bindings.iter().find(|(_, id)| **id == i).unwrap().0;
                identifier(key)?;
                slots.push(Slot {
                    name: key.to_string(),
                    ty: word(*ty)?,
                    mutable: false,
                });
            }
            self.expect("-")?;
            self.expect(">")?;
            let result = word(self.type_name()?)?;
            let mut f = Procedure {
                name: name.to_owned(),
                parameters: args.len(),
                slots,
                arrays: vec![],
                result,
                statements: vec![],
            };
            self.statements(&mut f, &functions, 0)?;
            let storage =
                f.slots.len() * 8 + f.arrays.iter().map(Array::storage_bytes).sum::<usize>();
            ensure!(
                storage <= 512,
                "{} needs {storage} bytes for locals and arrays, maximum 512",
                f.name
            );
            ensure!(
                f.statements.len() <= 512,
                "too many statements including array accesses"
            );
            let depth = f
                .statements
                .iter()
                .filter_map(|s| match s {
                    Statement::Set {
                        value: Rhs::Call { function, .. },
                        ..
                    }
                    | Statement::Return(Rhs::Call { function, .. }) => {
                        Some(depths[*function] + 1usize)
                    }
                    _ => None,
                })
                .max()
                .unwrap_or(0usize);
            ensure!(depth <= 4, "more than four nested calls");
            depths.push(depth);
            ensure!(
                f.arrays.iter().all(|a| a.buffer.is_none())
                    || (named_entry && self.peek().is_empty()),
                "buffer parameters require the final entry"
            );
            functions.push(f);
        }
        ensure!(self.peek().is_empty(), "expected fn declaration");
        ensure!(
            functions
                .last()
                .is_some_and(|f| named_entry || f.name == "main"),
            "end the program with fn main"
        );
        Ok(Program(functions))
    }
}

/// Compile a closed group of local integer functions in declaration order.
pub fn compile_program(source: &str) -> Result<Program> {
    let mut p = parser(source);
    if super::script::kind(source) == Some(super::script::Kind::Program) {
        let module = super::script::program(source)?;
        ensure!(
            module.target.is_none(),
            "image binding requires the verify or compile command"
        );
        return Ok(module.program);
    }
    ensure!(
        !source.contains("__vc_stop") && !source.contains("__vc_buffer"),
        "reserved internal statement"
    );
    p.procedures(false)
        .map_err(|e| anyhow::anyhow!("{}: {e}", p.location()))
}
