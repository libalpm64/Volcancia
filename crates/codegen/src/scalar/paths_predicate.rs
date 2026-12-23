//! Recover comparisons from SSA, never from the original jump mnemonic.
//! A relational condition can reuse flags only when every flag comes from
//! the same arithmetic operation on the same values.
use super::*;
use anyhow::bail;
use ir::Binary::{self, *};

struct Terms<'a> {
    defs: BTreeMap<Value, (Type, Op)>,
    params: &'a ir::Bindings,
}

impl Terms<'_> {
    fn op(&self, v: Value) -> Option<Op> {
        self.defs.get(&v).map(|x| x.1)
    }
    fn pair(&self, v: Value, kind: Binary) -> Option<(Value, Value)> {
        match self.op(v)? {
            Op::Binary { kind: k, lhs, rhs } if k == kind => Some((lhs, rhs)),
            _ => None,
        }
    }
    fn zero_test(&self, v: Value) -> Option<Value> {
        let (x, y) = self.pair(v, Eq)?;
        if matches!(self.op(y), Some(Op::Constant { bits: 0 })) {
            Some(x)
        } else if matches!(self.op(x), Some(Op::Constant { bits: 0 })) {
            Some(y)
        } else {
            None
        }
    }
    fn sign(&self, v: Value) -> Option<Value> {
        let Op::Extract { source, offset } = self.op(v)? else {
            return None;
        };
        (offset + 1 == self.defs.get(&source)?.0.bits()).then_some(source)
    }
    // SF XOR OF for x-y. OF is the sign bit of (x XOR y) AND (x XOR (x-y)).
    fn signed(&self, v: Value) -> Option<(Value, Value)> {
        let (sf, of) = self.pair(v, Xor)?;
        let diff = self.sign(sf)?;
        let (x, y) = self.pair(diff, Sub)?;
        let (a, b) = self.pair(self.sign(of)?, And)?;
        (self.pair(a, Xor)? == (x, y) && self.pair(b, Xor)? == (x, diff)).then_some((x, y))
    }
    fn argument(&self, v: Value, allowed: &[Location]) -> Result<(Location, Type, Operand)> {
        let (id, ty, offset) = match self.defs.get(&v) {
            Some((ty, Op::Extract { source, offset })) => (*source, *ty, *offset),
            None => (v, Type::I64, 0),
            _ => bail!("computed predicate operand"),
        };
        let loc = *allowed
            .iter()
            .find(|l| self.params.get(l) == Some(&id))
            .context("non-argument predicate")?;
        let index = ARGUMENTS.iter().position(|&a| a == loc).unwrap();
        let name = match (ty, offset) {
            (Type::I8, 0) => ["cl", "dl", "r8b", "r9b"][index],
            (Type::I8, 8) if index < 2 => ["ch", "dh"][index],
            (Type::I16, 0) => ["cx", "dx", "r8w", "r9w"][index],
            (Type::I32 | Type::I64, 0) => return Ok((loc, ty, reg(loc, ty))),
            _ => bail!("unsupported predicate view"),
        };
        Ok((
            loc,
            ty,
            Operand::Register {
                name,
                bits: ty.bits().into(),
            },
        ))
    }
}

pub(super) fn select(path: &Block, mut v: Value, allowed: &[Location]) -> Result<Test> {
    let t = Terms {
        defs: path
            .definitions
            .iter()
            .map(|d| (d.value, (d.ty, d.op)))
            .collect(),
        params: &path.params,
    };
    let mut inverse = false;
    while let Some(Op::Not { source }) = t.op(v) {
        v = source;
        inverse = !inverse;
    }
    let mut opcode = "cmp";
    let ((x, y), branch) = if let Some((less, equal)) = t.pair(v, Or) {
        let diff = t
            .zero_test(equal)
            .context("unsupported comparison equality")?;
        let pair = t.pair(diff, Sub).context("missing comparison difference")?;
        if t.pair(less, Ult) == Some(pair) {
            (pair, if inverse { "ja" } else { "jbe" })
        } else if t.signed(less) == Some(pair) {
            (pair, if inverse { "jg" } else { "jle" })
        } else {
            bail!("inconsistent comparison flags")
        }
    } else if let Some(pair) = t.pair(v, Ult) {
        (pair, if inverse { "jae" } else { "jb" })
    } else if let Some(pair) = t.signed(v) {
        (pair, if inverse { "jge" } else { "jl" })
    } else if let Some(pair) = t.pair(v, Eq) {
        let pair = if let Some(z) = t.zero_test(v) {
            if let Some(diff) = t.pair(z, Sub) {
                diff
            } else if let Some(mask) = t.pair(z, And) {
                opcode = "test";
                mask
            } else {
                opcode = "test";
                (z, z)
            }
        } else {
            pair
        };
        (pair, if inverse { "jne" } else { "je" })
    } else {
        bail!("unsupported leaf predicate")
    };
    let (left, ty, first) = t.argument(x, allowed)?;
    let mut inputs = BTreeSet::from([left]);
    let right = if let Some(Op::Constant { bits }) = t.op(y) {
        if ty.bits() <= 16 || opcode == "test" {
            ensure!(
                ty != Type::I64 || i32::try_from(bits as i64).is_ok(),
                "wide test literal"
            );
            Operand::Immediate {
                raw: bits & 0xffff_ffff,
                encoded_bits: ty.bits().min(32),
                sign_extended: ty == Type::I64,
            }
        } else {
            select::immediate(bits, ty).context("wide comparison literal")?
        }
    } else {
        let (right, rty, operand) = t.argument(y, allowed)?;
        ensure!(rty == ty, "predicate width mismatch");
        inputs.insert(right);
        operand
    };
    Ok(Test {
        opcode,
        operands: vec![first, right],
        branch,
        inputs,
    })
}
