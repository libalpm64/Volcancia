//! Lower one formula result into ordinary typed SSA. The synthetic RVAs
//! identify residual terms, never offsets in an input image.
use super::{Binary, Expr, Formula, State, Type, Unary};
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::collections::BTreeMap;
use volcanica_core::cfg::{CodeRange, Origin};
use volcanica_ir::{
    Binary as Kind, Bindings, Block, Definition, Exit, Function, Location, Op, Type as Width, Value,
};

#[derive(Debug, Serialize)]
pub struct Argument {
    pub name: String,
    pub ty: Type,
    pub register: Location,
}

#[derive(Debug)]
pub struct Scalar {
    pub output: String,
    pub ty: Type,
    pub arguments: Vec<Argument>,
    pub function: Function,
}

fn width(ty: Type) -> Result<Width> {
    match ty {
        Type::U32 => Ok(Width::I32),
        Type::U64 => Ok(Width::I64),
        _ => bail!("scalar lowering requires u32 or u64, found {ty}"),
    }
}

impl Formula {
    /// Select a result by name. The argument order is stable across outputs
    /// and simplifications, including unused symbols in the declared ABI.
    pub fn lower_scalar(&self, output: Option<&str>) -> Result<Scalar> {
        self.lower_scalar_bound(output, &BTreeMap::new())
    }

    /// Substitute proven input values before lowering. Keep the declared
    /// register order, even when a binding removes an argument's last use.
    pub fn lower_scalar_bound(
        &self,
        output: Option<&str>,
        bindings: &BTreeMap<String, serde_json::Value>,
    ) -> Result<Scalar> {
        self.validate(bindings)?;
        let name = match output {
            Some(key) => key,
            None if self.columns.len() == 1 => self.columns.keys().next().unwrap(),
            None => bail!("select one formula output by name"),
        };
        let &column = self
            .columns
            .get(name)
            .with_context(|| format!("unknown output {name}"))?;
        let ty = self.nodes[column].ty;
        width(ty)?;
        let mut params = Bindings::new();
        let mut arguments = Vec::new();
        let mut symbols = BTreeMap::new();
        for node in &self.nodes {
            if let Expr::Symbol(key) = &node.expr {
                width(node.ty)?;
                let register = *[Location::Rcx, Location::Rdx, Location::R8, Location::R9]
                    .get(arguments.len())
                    .context("at most four scalar arguments")?;
                let id = Value(params.len() as u32);
                params.insert(register, id);
                arguments.push(Argument {
                    name: key.clone(),
                    ty: node.ty,
                    register,
                });
                symbols.insert(key, id);
            }
        }
        let mut outputs = Bindings::new();
        for loc in Location::FLAGS {
            let id = Value(params.len() as u32);
            params.insert(loc, id);
            outputs.insert(loc, id);
        }
        let mut state = State {
            bindings,
            nodes: &self.nodes,
            cache: BTreeMap::new(),
            terms: vec![],
        };
        let root = state.visit(column, false, false)?;
        let mut live = state.live(std::iter::once(&root));
        live[root] = true; // Formula reports normally inline a literal output.
        let mut definitions = vec![];
        let mut values = BTreeMap::new();
        let mut emit = |ty, rva, op| {
            let value = Value((params.len() + definitions.len()) as u32);
            definitions.push(Definition { value, ty, rva, op });
            value
        };
        for (i, term) in state.terms.iter().enumerate() {
            if !live[i] {
                continue;
            }
            let rva = u32::try_from(i)?;
            // Untyped shift literals are checked and materialized at the
            // left operand's width when the shift itself is lowered.
            if let Expr::Literal(_) = term.expr
                && !matches!(term.ty, Type::U32 | Type::U64)
            {
                continue;
            }
            let w = width(term.ty)?;
            let value = match &term.expr {
                Expr::Symbol(key) if w == Width::I64 => symbols[key],
                Expr::Symbol(key) => emit(
                    w,
                    rva,
                    Op::Extract {
                        source: symbols[key],
                        offset: 0,
                    },
                ),
                Expr::Literal(n) => emit(
                    w,
                    rva,
                    Op::Constant {
                        bits: n.as_u64().context("expected unsigned literal")?,
                    },
                ),
                Expr::Cast(a) if term.ty == state.terms[*a].ty => values[a],
                Expr::Cast(a) => emit(
                    w,
                    rva,
                    if w == Width::I32 {
                        Op::Extract {
                            source: values[a],
                            offset: 0,
                        }
                    } else {
                        Op::Extend {
                            source: values[a],
                            signed: false,
                        }
                    },
                ),
                Expr::Unary(Unary::Complement, a) => emit(w, rva, Op::Not { source: values[a] }),
                Expr::Unary(Unary::Negate, a) => {
                    let lhs = emit(w, rva, Op::Constant { bits: 0 });
                    emit(
                        w,
                        rva,
                        Op::Binary {
                            kind: Kind::Sub,
                            lhs,
                            rhs: values[a],
                        },
                    )
                }
                Expr::Binary(op, a, b) => {
                    let kind = match op {
                        Binary::Add => Kind::Add,
                        Binary::Sub => Kind::Sub,
                        Binary::Mul => Kind::Mul,
                        Binary::BitAnd => Kind::And,
                        Binary::BitOr => Kind::Or,
                        Binary::BitXor => Kind::Xor,
                        Binary::Shl => Kind::Shl,
                        Binary::Shr => Kind::LShr,
                        Binary::AShr => Kind::AShr,
                        _ => bail!("unsupported scalar operator {op:?}"),
                    };
                    let rhs = if matches!(kind, Kind::Shl | Kind::LShr | Kind::AShr) {
                        let bits = state
                            .literal(*b)
                            .and_then(|v| v.as_u64())
                            .context("shift count must be a nonnegative constant")?;
                        ensure!(
                            bits < u64::from(w.bits()),
                            "shift count {bits} exceeds {}",
                            w.bits() - 1
                        );
                        emit(w, rva, Op::Constant { bits })
                    } else {
                        values[b]
                    };
                    emit(
                        w,
                        rva,
                        Op::Binary {
                            kind,
                            lhs: values[a],
                            rhs,
                        },
                    )
                }
                _ => bail!("unsupported scalar term {i}"),
            };
            values.insert(i, value);
        }
        let exit_rva = u32::try_from(state.terms.len())?;
        let result = if ty == Type::U32 {
            emit(
                Width::I64,
                exit_rva,
                Op::Extend {
                    source: values[&root],
                    signed: false,
                },
            )
        } else {
            values[&root]
        };
        outputs.insert(Location::Rax, result);
        let block = Block {
            params,
            definitions,
            exit_rva,
            exit: Exit::Return { outputs },
        };
        let function = Function {
            range: CodeRange {
                begin_rva: 0,
                end_rva: exit_rva.checked_add(1).context("formula too large")?,
                unwind_rva: None,
            },
            origin: Origin::LeafCandidate,
            blocks: BTreeMap::from([(0, block)]),
        };
        function.verify()?;
        Ok(Scalar {
            output: name.to_owned(),
            ty,
            arguments,
            function,
        })
    }
}
