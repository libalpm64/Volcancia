//! Pure presentation rules over the demanded SSA definitions. Always keep
//! the original operands, including the address and the producing store.
use super::*;

#[derive(Clone)]
pub(super) struct Term {
    pub text: String,
    pub width: u8,
    address: Option<(Location, i64)>,
    constant: Option<u64>,
    extended: Option<(u8, String)>,
}
impl Term {
    pub(super) fn plain(text: String) -> Self {
        Self {
            text,
            width: 0,
            address: None,
            constant: None,
            extended: None,
        }
    }
    fn address(loc: Location, off: i64) -> Self {
        let base = format!("entry.{loc}");
        let text = if off == 0 {
            base
        } else {
            format!(
                "{base} {} {:#x}",
                if off < 0 { "-" } else { "+" },
                off.unsigned_abs()
            )
        };
        Self {
            address: Some((loc, off)),
            ..Self::plain(text)
        }
    }
    pub(super) fn low(&self, width: u8) -> Self {
        if let Some((bits, form)) = &self.extended
            && *bits == width
        {
            return Self::plain(form.clone());
        }
        Self::plain(format!("low{width}({})", self.text))
    }
}

pub(super) fn self_result(op: Op) -> Option<u64> {
    match op {
        binary_op!(Binary::Xor | Binary::Sub | Binary::Ult, lhs, rhs) if lhs == rhs => Some(0),
        binary_op!(Binary::Eq, lhs, rhs) if lhs == rhs => Some(1),
        _ => None,
    }
}
#[derive(Default)]
pub(super) struct Annotation {
    pub op: String,
    pub rule: Option<String>,
    pub unknown: Option<String>,
    pub field: Option<String>,
    pub slot: Option<i64>,
}

pub(super) fn render(
    item: &Item<'_>,
    terms: &HashMap<Value, Term>,
    node: &mut Annotation,
    layout: Option<&Layout>,
    ev: &Evidence,
) -> Term {
    let plain = Term::plain;
    let d = match item.source {
        Source::Param(loc, Some(arg)) => {
            node.op = format!("phi {loc}");
            node.rule = Some("incoming edge".into());
            return terms[&arg].clone();
        }
        Source::Param(loc, None) => {
            if let Some(barrier) = &item.barrier {
                node.op = format!("boundary {loc}");
                node.unknown = Some(format!(
                    "{barrier} at {:#x} leaves {loc} unknown on entry to {:#x}",
                    item.at, item.block
                ));
                return plain(format!("unknown({loc} at {:#x})", item.block));
            }
            node.op = format!("entry {loc}");
            return Term::address(loc, 0);
        }
        Source::Call(loc, summary) => {
            let root = summary.results[&loc].term.expect("modeled result");
            let value = call_term(root, summary, terms, node, ev);
            node.op = format!("call result {loc}");
            node.rule = Some(format!(
                "modeled return from {:#x}, summary term {}",
                summary.target, root.0
            ));
            return value;
        }
        Source::Def(d) => d,
    };
    render_definition(d, Some(item), terms, node, layout, ev)
}

pub(super) fn render_definition(
    d: &Definition,
    item: Option<&Item<'_>>,
    terms: &HashMap<Value, Term>,
    node: &mut Annotation,
    layout: Option<&Layout>,
    ev: &Evidence,
) -> Term {
    let w = d.ty.bits();
    let text = |v: Value| terms[&v].text.as_str();
    let plain = Term::plain;
    node.op =
        d.op.to_string()
            .split_ascii_whitespace()
            .next()
            .unwrap()
            .into();
    if let Some(bits) = self_result(d.op) {
        node.rule = Some("identical operands, result independent of input".into());
        return Term {
            constant: Some(bits),
            ..plain(bits.to_string())
        };
    }
    match d.op {
        Op::Select { yes, .. } if item.is_some_and(|i| i.deps.len() == 2) => {
            let chosen = item.unwrap().deps[1];
            node.rule = Some(format!(
                "predicate is {} on this path, retain only the selected value",
                chosen == yes
            ));
            terms[&chosen].clone()
        }
        Op::Binary {
            kind: Binary::Ult, ..
        } if item.is_some_and(|i| i.deps.len() == 1) => {
            node.rule=Some("An unsigned value cannot be below zero. The instruction must still complete, including any memory read.".into());
            Term {
                constant: Some(0),
                ..plain("0".into())
            }
        }
        Op::Constant { bits } => Term {
            constant: Some(bits),
            ..plain(if bits < 10 {
                bits.to_string()
            } else {
                format!("{bits:#x}")
            })
        },
        Op::Undefined => {
            node.unknown = Some("architecturally undefined or unmodeled value".into());
            plain("undefined".into())
        }
        Op::Load { address, range, .. } => {
            let item = item.expect("memory reads are explicit summary leaves");
            if let Some((store, offset)) = item.writer {
                node.rule = Some("reaching store on this path".into());
                let mut t = terms[&store].clone();
                if offset != 0 || w != terms[&store].width {
                    t = plain(format!("bits{w}({},{offset})", t.text));
                }
                return t;
            }
            if let Some(arg) = ev.arguments.get(&d.value) {
                node.rule = Some("unwritten Windows x64 argument position".into());
                return plain(format!("stack_arg{arg}:{w}"));
            }
            if item.bytes.iter().any(Option::is_some) {
                let bytes = item
                    .bytes
                    .iter()
                    .map(|src| match src {
                        Some((store, byte)) => format!("bits8({},{})", text(*store), byte * 8),
                        None => "?".to_string(),
                    })
                    .collect::<Vec<_>>();
                let missing = item.bytes.iter().filter(|b| b.is_none()).count();
                if missing > 0 {
                    node.unknown = Some(format!(
                        "{missing} byte(s) lack a writer ({})",
                        item.barrier
                            .as_deref()
                            .unwrap_or("no prior store on this path")
                    ));
                }
                node.rule = Some("Assemble bytes from low to high addresses. A question mark denotes an unresolved byte.".into());
                return plain(format!("le{w}({})", bytes.join(", ")));
            }
            if let Some((loc, offset)) = terms[&address].address
                && let Some(l) = layout
                && l.register == loc.to_string()
                && !item.external_dirty
                && let Some(f) = l.fields.iter().find(|f| f.offset == offset && f.bits == w)
            {
                node.field = Some(f.name.clone());
                node.rule = Some(format!("declared stable field at {}", text(address)));
                return plain(f.name.clone());
            }
            if matches!(range, RangeTag::Atomic(_)) || node.slot.is_some() || item.external_dirty {
                node.unknown = Some(format!(
                    "no unique producer for this read ({})",
                    item.barrier
                        .as_deref()
                        .unwrap_or("missing or overlapping bytes")
                ));
            } else {
                node.rule = Some("symbolic read at this instruction".into());
            }
            plain(format!("load{w}({})@{:#x}", text(address), item.at))
        }
        Op::Store { source, .. } => {
            node.rule = Some("stored value, destination is the first input".into());
            terms[&source].clone()
        }
        Op::Extract { source, offset } => {
            node.op = format!("extract +{offset}");
            if offset == 0 {
                if terms[&source]
                    .extended
                    .as_ref()
                    .is_some_and(|(n, _)| *n == w)
                {
                    node.rule = Some("narrow back to source width".into());
                }
                terms[&source].low(w)
            } else {
                plain(format!("bits{w}({},{offset})", text(source)))
            }
        }
        Op::Extend { source, signed } => {
            let base = text(source);
            Term {
                extended: Some((terms[&source].width, base.to_string())),
                ..plain(format!("{}ext{w}({base})", if signed { "s" } else { "z" }))
            }
        }
        Op::Binary { kind, lhs, rhs } => {
            let (a, b) = (&terms[&lhs], &terms[&rhs]);
            if lhs == rhs && matches!(kind, Binary::And | Binary::Or) {
                node.rule = Some("idempotence".into());
                return a.clone();
            }
            if w == 64 && matches!(kind, Binary::Add | Binary::Sub) {
                let base = if let (Some((loc, off)), Some(n)) = (a.address, b.constant) {
                    Some((
                        loc,
                        if kind == Binary::Add {
                            off.wrapping_add(n as i64)
                        } else {
                            off.wrapping_sub(n as i64)
                        },
                    ))
                } else if kind == Binary::Add
                    && let (Some(n), Some((loc, off))) = (a.constant, b.address)
                {
                    Some((loc, off.wrapping_add(n as i64)))
                } else {
                    None
                };
                if let Some((loc, off)) = base {
                    node.rule = Some("entry-relative address".into());
                    return Term::address(loc, off);
                }
            }
            let sign = match kind {
                Binary::Add => "+",
                Binary::Sub => "-",
                Binary::Mul => "*",
                Binary::And => "&",
                Binary::Or => "|",
                Binary::Xor => "^",
                Binary::Eq => "==",
                Binary::Ult => "<u",
                Binary::Shl => "<<",
                Binary::LShr => ">>u",
                Binary::AShr => ">>s",
                _ => return plain(format!("{kind:?}{w}({},{})", a.text, b.text)),
            };
            // Sort commutative sums for comparison between compiler builds.
            if kind == Binary::Add && (a.text.len(), &a.text) > (b.text.len(), &b.text) {
                node.rule = Some("commute addition".into());
                plain(format!("({} + {})", b.text, a.text))
            } else {
                plain(format!("({} {sign} {})", a.text, b.text))
            }
        }
        Op::Select { condition, yes, no } => plain(format!(
            "select({}, {}, {})",
            text(condition),
            text(yes),
            text(no)
        )),
        Op::Insert { base, part, offset } => {
            let operand = |v| {
                if item.is_some_and(|i| !i.deps.contains(&v)) {
                    "outside_view"
                } else {
                    text(v)
                }
            };
            if item.is_some_and(|i| i.deps.len() == 1) {
                node.rule =
                    Some("omitted bits are outside the requested value and all path guards".into());
            }
            plain(format!(
                "insert{w}({}, {}, {offset})",
                operand(base),
                operand(part)
            ))
        }
        Op::FlagPreserve {
            input,
            prior,
            saved,
            overflow,
            mask,
            rotate,
            ..
        } => {
            let high = prior
                .map(|v| text(v).to_string())
                .unwrap_or_else(|| format!("{} & {mask:#x}", text(input)));
            plain(format!(
                "flags(ror8(({high}) | {}, {rotate}), of={})",
                text(saved),
                text(overflow)
            ))
        }
        Op::Divide {
            signed,
            remainder,
            high,
            low,
            divisor,
        } => {
            node.unknown = Some("requires a nonzero divisor and a representable quotient".into());
            plain(format!(
                "{}{}({},{},{})",
                if signed { "i" } else { "u" },
                if remainder { "rem" } else { "div" },
                text(high),
                text(low),
                text(divisor)
            ))
        }
        Op::Count { kind, source } => plain(format!("{kind:?}({})", text(source))),
        Op::ByteSwap { source } => plain(format!("bswap({})", text(source))),
        Op::FlagBundle {
            kind,
            lhs,
            rhs,
            first,
            result,
            ..
        } => plain(format!(
            "flags.{kind:?}({},{},{},{})",
            text(lhs),
            text(rhs),
            text(first),
            text(result)
        )),
        Op::Parity { source } => plain(format!("parity({})", text(source))),
        Op::KnownPrefix { source } => plain(format!("known_prefix({})", text(source))),
        Op::Not { source } => plain(format!("not({})", text(source))),
        Op::MaskedBytes {
            address,
            data,
            fallback,
            mask,
            lane,
            store,
        } => plain(format!(
            "masked_bytes({:?}, {}, {}, {}, {lane}, {store})",
            address.map(text),
            text(data),
            text(fallback),
            text(mask)
        )),
        Op::SimdLane { kind, inputs, high } => plain(format!(
            "{kind:?}.{}({})",
            if high { "hi" } else { "lo" },
            inputs.map(text).join(", ")
        )),
        Op::ScalarFloat { kind, lhs, rhs } => {
            plain(format!("{kind:?}({}, {})", text(lhs), text(rhs)))
        }
        Op::ScanLast { scan } => plain(format!("scan_last({})", text(scan))),
        Op::ScanString {
            dst,
            source,
            count,
            backwards,
            element,
        } => plain(format!(
            "repne scas.{}({}, {}, {}, {})",
            element.bits(),
            text(dst),
            text(source),
            text(count),
            text(backwards)
        )),
        Op::RepeatString {
            dst,
            source,
            count,
            backwards,
            element,
            copy,
        } => plain(format!(
            "rep {}({}, {}, {}, {})",
            crate::ir::string_name(copy, element),
            text(dst),
            text(source),
            text(count),
            text(backwards)
        )),
        Op::Prefetch { address, hint } => plain(format!("prefetch{hint:?}({})", text(address))),
        Op::ProcessorRead { source, selector } => plain(format!(
            "{}({})",
            source.mnemonic(),
            selector.map(text).unwrap_or_default()
        )),
        Op::WriteCr8 { source } => plain(format!("write_cr8({})", text(source))),
        Op::WriteMxcsr { source } => plain(format!("write_mxcsr({})", text(source))),
        Op::ProcessorWrite {
            selector,
            low,
            high,
        } => plain(format!(
            "wrmsr({}, {}, {})",
            text(selector),
            text(high),
            text(low)
        )),
        Op::PortIo { port, output } => plain(match output {
            Some(value) => format!("out({}, {})", text(port), text(value)),
            None => format!("in({})", text(port)),
        }),
        Op::ProcessorQuery {
            leaf,
            selector,
            output,
        } => plain(match leaf {
            Some(v) => format!("cpuid.{output:?}({}, {})", text(v), text(selector)),
            None => format!("xgetbv.{output:?}({})", text(selector)),
        }),
        Op::SystemBarrier { kind } => plain(kind.mnemonic().into()),
        Op::LFence => plain("ordered fence".into()),
    }
}

// Reuse the ordinary bit-vector projection for summary operations. A call
// is one caller node. Its internal IDs are resolved against the local DAG
// only, and must never be used to index caller observations.
pub(super) fn call_term(
    root: Value,
    summary: &flow::calls::CallSummary,
    terms: &HashMap<Value, Term>,
    node: &mut Annotation,
    ev: &Evidence,
) -> Term {
    use flow::calls::Expression;
    let mut local = HashMap::<Value, Term>::new();
    for id in summary.slice(root) {
        let t = summary.terms[id.0 as usize];
        // A fallthrough can complement a JNE predicate a second time.
        // Project the operand directly, keeping both SSA nodes for audit.
        if let Expression::Apply {
            operation: Op::Not { source },
        } = t.source
            && let Expression::Apply {
                operation: Op::Not { source: base },
            } = summary.terms[source.0 as usize].source
        {
            local.insert(id, local[&base].clone());
            continue;
        }
        let mut value = match t.source {
            Expression::Input { value } => terms[&value].clone(),
            Expression::Apply { operation } => {
                let d = Definition {
                    value: id,
                    ty: t.ty,
                    rva: t.site,
                    op: operation,
                };
                render_definition(&d, None, &local, node, None, ev)
            }
            Expression::LoopValue { cycle, location } => {
                let name = location.map_or_else(|| "visit".into(), |l| l.to_string());
                node.unknown.get_or_insert_with(|| {
                    format!("callee loop {cycle} at {:#x} has no fixed {name}", t.site)
                });
                Term::plain(format!("loop({cycle},{name}@{:#x})", t.site))
            }
            Expression::Copy { term } => local[&term].clone(),
            Expression::Merge { left, right } => {
                let (a, b) = (&local[&left], &local[&right]);
                node.unknown
                    .get_or_insert_with(|| format!("return paths disagree at {:#x}", t.site));
                Term::plain(format!("one_of({}, {})", a.text, b.text))
            }
            Expression::Read {
                caller_store: Some(store),
                ..
            } if terms.contains_key(&store) => terms[&store].clone(),
            Expression::Read { access, .. } | Expression::Opaque { access } => {
                node.unknown.get_or_insert_with(|| {
                    format!("unresolved callee read at {:#x}, access {access}", t.site)
                });
                Term::plain(format!("load{}@{:#x}", t.ty.bits(), t.site))
            }
        };
        value.width = t.ty.bits();
        if value.text.len() > 220 {
            value = Term::plain(format!("call_term({:#x},{})", summary.site, id.0));
            value.width = t.ty.bits();
        }
        local.insert(id, value);
    }
    local.remove(&root).unwrap()
}
