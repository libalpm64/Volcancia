//! Effects from verified independent SSA. Cache only context-free leaf
//! facts; call-site bindings and visited frames are never shared.
use super::*;
use ir::{Binary, Location, Op, RangeTag, Type};
use std::sync::{Arc, Mutex};

#[derive(Default)]
pub(in crate::framed) struct Cache(Mutex<BTreeMap<u32, Option<Arc<Leaf>>>>);

#[derive(Clone, Copy)]
enum Expr {
    Object(Pointer),
    Number(i64),
    Loaded(usize),
}

struct Effect {
    at: Pointer,
    len: u16,
    store: Option<Option<Expr>>,
}
pub(super) struct Leaf {
    effects: Vec<Effect>,
    result: Option<Expr>,
}

impl Cache {
    pub(super) fn get(&self, a: &Analyzer<'_>, entry: u32) -> Option<Arc<Leaf>> {
        if let Some(hit) = self.0.lock().ok()?.get(&entry) {
            return hit.clone();
        }
        let leaf = extract(a, entry).map(Arc::new);
        self.0.lock().ok()?.insert(entry, leaf.clone());
        leaf
    }
}
fn extract(a: &Analyzer<'_>, entry: u32) -> Option<Leaf> {
    let g = a.at(entry).ok()?;
    if g.range.begin_rva != entry
        || !g.issues.is_empty()
        || g.exception.is_some()
        || g.blocks.len() != 1
        || g.blocks[0].instructions.len() > 128
    {
        return None;
    }
    let f = ir::lift_independent(&g).ok()?;
    f.verify().ok()?;
    let b = f.blocks.get(&entry)?;
    let Exit::Return { outputs } = &b.exit else {
        return None;
    };
    for loc in [
        Location::Rsp,
        Location::Rbp,
        Location::Rbx,
        Location::Rsi,
        Location::Rdi,
        Location::R12,
        Location::R13,
        Location::R14,
        Location::R15,
    ] {
        if outputs.get(&loc)? != b.params.get(&loc)? {
            return None;
        }
    }
    let mut values = BTreeMap::new();
    for (n, loc) in [Location::Rcx, Location::Rdx, Location::R8, Location::R9]
        .into_iter()
        .enumerate()
    {
        if let Some(&v) = b.params.get(&loc) {
            values.insert(v, Expr::Object((n as u8, 0)));
        }
    }
    let mut effects = vec![];
    for d in &b.definitions {
        let expr = match d.op {
            Op::Constant { bits } => Expr::Number(bits as i64),
            Op::Binary { kind, lhs, rhs } if matches!(kind, Binary::Add | Binary::Sub) => {
                let (obj, n) = match (values.get(&lhs), values.get(&rhs)) {
                    (Some(Expr::Object(obj)), Some(Expr::Number(n))) => (*obj, *n),
                    (Some(Expr::Number(n)), Some(Expr::Object(obj))) if kind == Binary::Add => {
                        (*obj, *n)
                    }
                    _ => continue,
                };
                let delta = if kind == Binary::Sub {
                    n.checked_neg()?
                } else {
                    n
                };
                Expr::Object((obj.0, obj.1.checked_add(i32::try_from(delta).ok()?)?))
            }
            Op::Load {
                address,
                range: RangeTag::ProgramVisible,
                ..
            }
            | Op::Store {
                address,
                range: RangeTag::ProgramVisible,
                ..
            } => {
                let Expr::Object(at) = *values.get(&address)? else {
                    return None;
                };
                let len = u16::from(d.ty.bits() / 8);
                if len == 0 {
                    return None;
                }
                at.1.checked_add(i32::from(len))?;
                let store = if let Op::Store { source, .. } = d.op {
                    Some(values.get(&source).copied())
                } else {
                    None
                };
                effects.push(Effect { at, len, store });
                if let Some(source) = store {
                    let Some(src) = source else {
                        continue;
                    };
                    src
                } else {
                    Expr::Loaded(effects.len() - 1)
                }
            }
            op if op.is_memory_effect() => return None,
            _ => continue,
        };
        if d.ty == Type::I64 {
            values.insert(d.value, expr);
        }
    }
    Some(Leaf {
        effects,
        result: outputs
            .get(&Location::Rax)
            .and_then(|v| values.get(v))
            .copied(),
    })
}

pub(super) fn bind((arg, offset): Pointer, args: &[Option<Pointer>; 16]) -> Option<Pointer> {
    let (base, at) = args[arg as usize]?;
    Some((base, at.checked_add(offset)?))
}

impl Leaf {
    pub(super) fn apply(
        &self,
        state: &mut State,
        frame: &Frame,
        local: &mut BTreeSet<i32>,
        outer: &mut Summary,
    ) -> Result<()> {
        let args = state.bindings(frame);
        let mut loads = Vec::new();
        let resolve = |expr: Option<Expr>, loads: &Vec<Option<Pointer>>| match expr? {
            Expr::Number(_) => None,
            Expr::Object(p) => bind(p, &args),
            Expr::Loaded(i) => loads[i],
        };
        state.status = Status::default();
        state.saved.retain(|&n, _| n >= 32 - frame.size());
        for effect in &self.effects {
            let addr = bind(effect.at, &args);
            let mut loaded = None;
            if let Some(src) = effect.store {
                let value = resolve(src, &loads).filter(|_| effect.len == 8);
                outer.include(frame, addr, effect.len);
                state.store(frame, addr, effect.len, value, local)?;
            } else if effect.len == 8
                && let Some((STACK, n)) = addr
            {
                loaded = state.saved.get(&n).copied();
            }
            loads.push(loaded);
        }
        for reg in [1, 2, 8, 9, 10, 11] {
            state.regs[reg] = None;
        }
        state.regs[0] = resolve(self.result, &loads);
        Ok(())
    }
}

impl Summary {
    pub(super) fn include(&mut self, frame: &Frame, addr: Option<Pointer>, len: u16) {
        let Some((base, at)) = addr else {
            self.possible = None;
            return;
        };
        let Some(end) = at.checked_add(i32::from(len)) else {
            self.possible = None;
            return;
        };
        if base == STACK {
            if at < -frame.size() || end > 40 {
                self.possible = None;
            }
        } else if let Some(w) = &mut self.possible {
            w.extend((at..end).map(|n| (base, n)));
            if w.len() > 1024 {
                self.possible = None;
            }
        }
    }
}

impl State {
    pub(super) fn atomic(&mut self, i: &Decoded) -> Result<()> {
        self.status = Status::default();
        let Some(&dst @ Operand::Memory { bits, .. }) = i.operands.first() else {
            bail!("unknown atomic address")
        };
        if let Some((STACK, lo)) = self.address(dst) {
            let hi = lo
                .checked_add(i32::from(bits / 8))
                .context("atomic address overflow")?;
            provenance::kill(&mut self.saved, lo, hi);
        } else {
            self.saved.clear();
        }
        match i.mnemonic {
            "cmpxchg" => self.regs[0] = None,
            "xadd" | "xchg" => {
                let r = reg_num(*i.operands.get(1).context("atomic source")?)
                    .context("atomic register")?;
                self.regs[r as usize] = None;
            }
            "add" | "sub" | "inc" | "dec" | "and" | "or" | "xor" => (),
            _ => bail!("unmodeled atomic effect"),
        }
        Ok(())
    }
}
