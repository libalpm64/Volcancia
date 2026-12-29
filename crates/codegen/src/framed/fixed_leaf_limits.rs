//! A direct call can return a small index limit. Follow every branch of
//! a register-only leaf and require a full EAX definition on every return.
//! This is a numeric fact only. It never preserves a spill across a call.
use super::*;

fn returns(code: &[u8], base: u32) -> Option<(Span, u32)> {
    let mut paths = vec![(base, None)];
    let mut result: Option<Span> = None;
    let mut end = base;
    let mut fuel = 64usize;
    while let Some((mut pc, mut value)) = paths.pop() {
        loop {
            fuel = fuel.checked_sub(1)?;
            let at = usize::try_from(pc.checked_sub(base)?).ok()?;
            let i = volcanica_x64::decode_typed(code.get(at..)?, pc).ok()?;
            if i.modifier.is_some() {
                return None;
            }
            let next = pc.checked_add(u32::from(i.len))?;
            end = end.max(next);
            let args = i.operands.as_slice();
            match i.flow {
                Flow::Return if i.mnemonic == "ret" && i.len == 1 && args.is_empty() => {
                    let v = value?;
                    result = Some(result.map_or(v, |r| r.join(v)));
                    break;
                }
                Flow::Conditional | Flow::Jump if i.mnemonic.starts_with('j') => {
                    let target = u32::try_from(i.direct_target()?).ok()?;
                    if target < next {
                        return None;
                    }
                    if i.flow == Flow::Jump {
                        pc = target;
                        continue;
                    }
                    paths.push((target, value));
                }
                Flow::Next => {
                    if !args.iter().all(|op| {
                        matches!(op, Immediate { .. })
                            || matches!(reg_num(*op), Some(0 | 1 | 2 | 8 | 9 | 10 | 11))
                    }) {
                        return None;
                    }
                    match (i.mnemonic, args) {
                        ("cmp" | "test" | "bt", [_, _]) | ("nop", []) => {}
                        (
                            "mov",
                            [
                                Register {
                                    name: "eax",
                                    bits: 32,
                                },
                                src @ Immediate { .. },
                            ],
                        ) => value = Some(Span::one(u64::from(u32::try_from(imm(*src)?).ok()?))),
                        (
                            "xor",
                            [
                                dst @ Register {
                                    name: "eax",
                                    bits: 32,
                                },
                                src,
                            ],
                        ) if dst == src => value = Some(Span::one(0)),
                        ("mov" | "movzx", [dst @ Register { .. }, _]) if reg_num(*dst)? != 0 => {}
                        _ => return None,
                    }
                }
                _ => return None,
            }
            pc = next;
        }
    }
    Some((result?, end))
}

pub(super) fn limits(a: &Analyzer<'_>, g: &cfg::Graph) -> BTreeMap<u32, Span> {
    let mut sites = BTreeMap::new();
    let mut cache = BTreeMap::new();
    for l in g
        .instructions()
        .filter(|l| l.instruction.flow == Flow::Call)
    {
        let Some(t) = l
            .instruction
            .direct_target()
            .and_then(|v| u32::try_from(v).ok())
        else {
            continue;
        };
        if l.instruction.modifier.is_some()
            || l.instruction.len != 5
            || (g.range.begin_rva..g.range.end_rva).contains(&t)
        {
            continue;
        }
        if cache.len() >= 32 && !cache.contains_key(&t) {
            continue;
        }
        if let Some((span, end)) = *cache.entry(t).or_insert_with(|| {
            let code = a.rx_code_bytes(t, t.checked_add(128)?)?;
            returns(code, t)
        }) {
            sites.insert(l.rva, (span, t, end));
        }
    }
    if sites.is_empty() {
        return BTreeMap::new();
    }
    let Ok(fields) = a.loader_fields() else {
        return BTreeMap::new();
    };
    let clean = |lo: u32, hi: u32| {
        !fields
            .range(lo.saturating_sub(7)..hi)
            .any(|(&p, &w)| p.checked_add(w).is_none_or(|end| end > lo))
    };
    sites
        .into_iter()
        .filter_map(|(pc, (v, t, end))| {
            (clean(pc, pc.checked_add(5)?) && clean(t, end)).then_some((pc, v))
        })
        .collect()
}

#[cfg(test)]
#[path = "../../../../tests/unit/codegen/framed_leaf_limits.rs"]
mod tests;
