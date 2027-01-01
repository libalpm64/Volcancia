//! Typed expression graph. Edges always point to earlier nodes.
use anyhow::{Result, bail, ensure};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Source {
    Definitions,
    Loads,
    Stores,
    Accesses,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Field {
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

#[derive(Debug, Clone, PartialEq)]
pub struct Formula {
    pub(crate) columns: BTreeMap<String, Id>,
    pub(crate) nodes: Vec<Node>,
}

pub type Id = usize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Type {
    I8,
    I16,
    I32,
    U8,
    U16,
    U32,
    U64,
    I64,
    Bool,
    String,
    Provenance,
    Uses,
    Expression,
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::I64 => "i64",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::Bool => "bool",
            Self::String => "string",
            Self::Provenance => "provenance",
            Self::Uses => "uses",
            Self::Expression => "expression",
        })
    }
}

impl Type {
    pub fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "bool" => Self::Bool,
            "string" => Self::String,
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" => Self::U64,
            _ => return None,
        })
    }

    /// Storage width for scalar integer values.
    pub fn bits(self) -> Option<u8> {
        match self {
            Self::U8 | Self::I8 => Some(8),
            Self::U16 | Self::I16 => Some(16),
            Self::U32 | Self::I32 => Some(32),
            Self::U64 | Self::I64 => Some(64),
            _ => None,
        }
    }

    pub fn integer(self) -> bool {
        self.bits().is_some()
    }

    // The existing query integer remains checked. Explicit narrower widths
    // and unsigned words keep their low bits, with two's-complement signs.
    pub fn number(self, n: i128) -> Result<Value> {
        Ok(match self {
            Self::I64 => {
                Value::from(i64::try_from(n).map_err(|_| anyhow::anyhow!("i64 overflow"))?)
            }
            Self::I8 => Value::from(n as i8),
            Self::I16 => Value::from(n as i16),
            Self::I32 => Value::from(n as i32),
            Self::U8 => Value::from(n as u8),
            Self::U16 => Value::from(n as u16),
            Self::U32 => Value::from(n as u32),
            Self::U64 => Value::from(n as u64),
            _ => bail!("expected an integer type"),
        })
    }

    pub fn accepts(self, v: &Value) -> bool {
        match self {
            Self::Bool => v.is_boolean(),
            Self::String => v.is_string(),
            _ => {
                v.is_number()
                    && (v.is_i64() || v.is_u64())
                    && self.number(integer(v)).is_ok_and(|n| n == *v)
            }
        }
    }
}

fn integer(v: &Value) -> i128 {
    v.as_i64()
        .map(i128::from)
        .unwrap_or_else(|| i128::from(v.as_u64().unwrap()))
}

impl Field {
    pub fn ty(self) -> Type {
        match self {
            Self::Rva
            | Self::Block
            | Self::Bits
            | Self::Id
            | Self::StackOffset
            | Self::ProvenBytes
            | Self::UseCount => Type::I64,
            Self::Stack => Type::Bool,
            Self::Expression => Type::Expression,
            Self::Confidence | Self::Kind | Self::Op => Type::String,
            Self::Provenance => Type::Provenance,
            Self::Uses => Type::Uses,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Node {
    pub ty: Type,
    pub depth: usize,
    pub expr: Expr,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Param(usize),
    Symbol(String),
    Cast(Id),
    Simplify(Id),
    Read(Field),
    Literal(Value),
    Unary(Unary, Id),
    Binary(Binary, Id, Id),
}

impl Expr {
    pub(crate) fn inputs(&self) -> impl Iterator<Item = Id> {
        match *self {
            Self::Binary(_, a, b) => [Some(a), Some(b)],
            Self::Unary(_, a) | Self::Cast(a) | Self::Simplify(a) => [Some(a), None],
            _ => [None, None],
        }
        .into_iter()
        .flatten()
    }

    pub(crate) fn depth(&self, nodes: &[Node]) -> usize {
        self.inputs().map(|a| nodes[a].depth).max().unwrap_or(0) + 1
    }

    pub(crate) fn remap(self, ids: &[Id]) -> Self {
        match self {
            Self::Cast(a) => Self::Cast(ids[a]),
            Self::Simplify(a) => Self::Simplify(ids[a]),
            Self::Unary(op, a) => Self::Unary(op, ids[a]),
            Self::Binary(op, a, b) => Self::Binary(op, ids[a], ids[b]),
            leaf => leaf,
        }
    }
}

// Children precede their users, so one reverse pass finds the entire slice.
pub(crate) fn live<'a>(
    terms: impl DoubleEndedIterator<Item = &'a Expr> + ExactSizeIterator,
    roots: impl IntoIterator<Item = Id>,
) -> Vec<bool> {
    let mut live = vec![false; terms.len()];
    for root in roots {
        live[root] = true;
    }
    for (i, expr) in terms.enumerate().rev() {
        if live[i] {
            for input in expr.inputs() {
                live[input] = true;
            }
        }
    }
    live
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Unary {
    Not,
    Negate,
    Complement,
}

impl Unary {
    pub fn result(self, ty: Type) -> Result<Type> {
        if self == Self::Not {
            ensure!(ty == Type::Bool, "expected bool after !");
        } else {
            ensure!(ty.integer(), "expected integer operand");
        }
        Ok(ty)
    }

    pub fn apply(self, ty: Type, v: Value) -> Result<Value> {
        if v.is_null() {
            return Ok(v);
        }
        match self {
            Self::Not => Ok(Value::from(!v.as_bool().unwrap())),
            Self::Negate => ty.number(-integer(&v)),
            Self::Complement => ty.number(!integer(&v)),
        }
    }
}

pub fn cast(ty: Type, v: Value) -> Result<Value> {
    if v.is_null() {
        Ok(v)
    } else {
        ty.number(integer(&v))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Binary {
    Or,
    And,
    Equal,
    Different,
    Less,
    Greater,
    AtMost,
    AtLeast,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    AShr,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl Binary {
    pub fn parse(token: &str) -> Option<(Self, u8)> {
        use Binary::*;
        Some(match token {
            "||" => (Or, 1),
            "&&" => (And, 2),
            "==" => (Equal, 3),
            "!=" => (Different, 3),
            "<" => (Less, 4),
            ">" => (Greater, 4),
            "<=" => (AtMost, 4),
            ">=" => (AtLeast, 4),
            "|" => (BitOr, 5),
            "^" => (BitXor, 6),
            "&" => (BitAnd, 7),
            "<<" => (Shl, 8),
            ">>" => (Shr, 8),
            "+" => (Add, 9),
            "-" => (Sub, 9),
            "*" => (Mul, 10),
            "/" => (Div, 10),
            "%" => (Rem, 10),
            _ => return None,
        })
    }

    pub fn result(self, a: Type, b: Type) -> Result<Type> {
        use Binary::*;
        if matches!(self, Shl | Shr) {
            ensure!(
                a.integer() && b.integer(),
                "shifts require integer operands"
            );
            return Ok(a);
        }
        if a.integer() != b.integer() {
            bail!("cannot mix integer and non-integer operands {a} and {b}");
        }
        ensure!(a == b, "incompatible operands {a} and {b}");
        match self {
            And | Or => {
                ensure!(a == Type::Bool, "logical operators require bool, found {a}");
                Ok(Type::Bool)
            }
            Equal | Different => {
                ensure!(
                    !matches!(a, Type::Provenance | Type::Uses | Type::Expression),
                    "compare a scalar field"
                );
                Ok(Type::Bool)
            }
            _ => {
                ensure!(a.integer(), "expected integer operands, found {a}");
                Ok(if matches!(self, Less | Greater | AtMost | AtLeast) {
                    Type::Bool
                } else {
                    a
                })
            }
        }
    }

    pub fn apply(self, ty: Type, left: Value, right: Value) -> Result<Value> {
        use Binary::*;
        // An unknown flag cannot decide the result alone. A decisive right
        // operand still settles unknown && false or unknown || true.
        if matches!(self, And | Or) {
            let decisive = matches!(self, Or);
            return Ok(if right.as_bool() == Some(decisive) || !left.is_null() {
                right
            } else {
                Value::Null
            });
        }
        if left.is_null() || right.is_null() {
            return Ok(Value::Null);
        }
        let (x, y) = match self {
            Equal => return Ok(Value::from(left == right)),
            Different => return Ok(Value::from(left != right)),
            _ => (integer(&left), integer(&right)),
        };
        let n = match self {
            Less => return Ok(Value::from(x < y)),
            Greater => return Ok(Value::from(x > y)),
            AtMost => return Ok(Value::from(x <= y)),
            AtLeast => return Ok(Value::from(x >= y)),
            Shl | Shr | AShr => {
                let width = i128::from(ty.bits().unwrap());
                ensure!((0..width).contains(&y), "invalid shift count {y} for {ty}");
                match self {
                    AShr if ty == Type::U32 => i128::from((x as i32) >> y),
                    AShr => i128::from((x as i64) >> y),
                    Shl => x << y,
                    _ => x >> y,
                }
            }
            BitAnd => x & y,
            BitOr => x | y,
            BitXor => x ^ y,
            Add => x + y,
            Sub => x - y,
            // A u64 product may exceed i128. Its low 64 bits are exact.
            Mul => x.wrapping_mul(y),
            Div | Rem if y == 0 => bail!("division by zero"),
            Div => x / y,
            Rem if ty == Type::I64 && x == i128::from(i64::MIN) && y == -1 => bail!("i64 overflow"),
            Rem => x % y,
            And | Or | Equal | Different => unreachable!(),
        };
        ty.number(n)
    }
}

/// Each binding is evaluated at most once per row, even when used twice in
/// a later binding. Non-matching rows never evaluate their output columns.
pub fn eval(
    id: Id,
    nodes: &[Node],
    cache: &mut [Option<Value>],
    read: &impl Fn(Field) -> Value,
) -> Result<Value> {
    if let Some(v) = &cache[id] {
        return Ok(v.clone());
    }
    let result = match &nodes[id].expr {
        Expr::Simplify(_) | Expr::Param(_) | Expr::Symbol(_) => {
            unreachable!("non-query expression")
        }
        Expr::Cast(arg) => cast(nodes[id].ty, eval(*arg, nodes, cache, read)?)?,
        Expr::Read(field) => read(*field),
        Expr::Literal(value) => value.clone(),
        Expr::Unary(op, arg) => op.apply(nodes[id].ty, eval(*arg, nodes, cache, read)?)?,
        Expr::Binary(op, a, b) => {
            let left = eval(*a, nodes, cache, read)?;
            match (op, left.as_bool()) {
                (Binary::And, Some(false)) | (Binary::Or, Some(true)) => left,
                _ => op.apply(nodes[id].ty, left, eval(*b, nodes, cache, read)?)?,
            }
        }
    };
    cache[id] = Some(result.clone());
    Ok(result)
}
