//! A small proof over the display graph. For a partition X == 0 / X != 0,
//! compare path expressions in the ring of low 32 bits. If the nonzero
//! expression restricted to X=0 equals the other path, it covers both.
//! Only declared stable fields and exact-width producer edges participate.
use super::*;

type Sum = BTreeMap<String, u32>;
fn combine(mut a: Sum, b: &Sum, subtract: bool) -> Sum {
    for (field, c) in b {
        let v = a.entry(field.clone()).or_default();
        *v = if subtract {
            v.wrapping_sub(*c)
        } else {
            v.wrapping_add(*c)
        };
    }
    a.retain(|_, c| *c != 0);
    a
}

pub(super) fn common(nodes: &[Node], cases: &[Case], layout: &Layout) -> Option<Json> {
    let [a, b] = cases else { return None };
    if a.status != "symbolic" || b.status != "symbolic" || a.site != b.site {
        return None;
    }
    let ([ga], [gb]) = (a.guards.as_slice(), b.guards.as_slice()) else {
        return None;
    };
    if ga["rva"] != gb["rva"] || ga["taken"] == gb["taken"] {
        return None;
    }
    let by_id: HashMap<_, _> = nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let mut sums = HashMap::<&str, Sum>::new();
    for n in nodes {
        if n.bits < 32 || n.unknown.is_some() {
            continue;
        }
        let input = |i: usize| n.inputs.get(i).and_then(|id| sums.get(id.as_str()));
        let sum = match n.op.as_str() {
            "load" if n.field.is_some() && n.bits == 32 => Some(Sum::from([(n.field.clone()?, 1)])),
            "load" if n.inputs.len() == 2 && by_id[n.inputs[1].as_str()].bits == n.bits => {
                input(1).cloned()
            }
            "store" => input(1).cloned(),
            "const" if n.form == "0" => Some(Sum::new()),
            "and" | "or" if n.inputs.len() == 2 && n.inputs[0] == n.inputs[1] => input(0).cloned(),
            "zext" | "sext" | "extract +0" | "return" | "selected_store" => input(0).cloned(),
            op if op.starts_with("phi ") => input(0).cloned(),
            "add" | "sub" => input(0)
                .zip(input(1))
                .map(|(x, y)| combine(x.clone(), y, n.op == "sub")),
            _ => None,
        };
        if let Some(sum) = sum {
            sums.insert(&n.id, sum);
        }
    }
    let zero_test = |g: &Json| -> Option<String> {
        let cmp = by_id.get(g["id"].as_str()?)?;
        if cmp.op != "eq"
            || cmp.inputs.len() != 2
            || cmp.inputs.iter().any(|i| by_id[i.as_str()].bits != 32)
        {
            return None;
        }
        let a = sums.get(cmp.inputs[0].as_str())?;
        let b = sums.get(cmp.inputs[1].as_str())?;
        let x = if a.is_empty() {
            b
        } else if b.is_empty() {
            a
        } else {
            return None;
        };
        let (field, c) = x.first_key_value()?;
        (x.len() == 1 && *c == 1).then(|| field.clone())
    };
    let field = zero_test(ga)?;
    if zero_test(gb)? != field
        || by_id[a.output.as_str()].bits != 32
        || by_id[b.output.as_str()].bits != 32
    {
        return None;
    }
    let (zero, nonzero) = if ga["taken"] == true { (a, b) } else { (b, a) };
    let candidate = sums.get(nonzero.output.as_str())?;
    let restrict = |s: &Sum| {
        let mut r = s.clone();
        r.remove(&field);
        r
    };
    if restrict(candidate) != restrict(sums.get(zero.output.as_str())?) {
        return None;
    }
    let mut parts = String::new();
    for coefficient in [1, u32::MAX] {
        for f in &layout.fields {
            if candidate.get(&f.name) != Some(&coefficient) || f.bits != 32 {
                continue;
            }
            if coefficient == 1 {
                if !parts.is_empty() {
                    parts.push_str(" + ");
                }
            } else if parts.is_empty() {
                parts.push('-')
            } else {
                parts.push_str(" - ");
            }
            parts.push_str(&f.name);
        }
    }
    if candidate.values().any(|&v| v != 1 && v != u32::MAX) || parts.is_empty() || parts.len() > 200
    {
        return None;
    }
    Some(json!({"id":"joined32","form":format!("u32({parts})"),
        "rule":"zero_guard_additive_identity",
        "reason":format!("Setting {field} to zero makes both path sums equal modulo 2^32. The nonzero expression covers both branches under the declared layout."),
        "inputs":[zero.output,nonzero.output,ga["id"],gb["id"]]}))
}
