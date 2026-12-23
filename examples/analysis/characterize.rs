//! Static PE analysis only. Each input is pinned by SHA-256.
use anyhow::{Context, Result, ensure};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, io::Write, path::Path};
use volcanica::{
    cfg::Analyzer,
    ir::{
        Rule, RuleCounts,
        characterize::{SCHEMA, characterize},
    },
    sha256,
};

fn inspect(bytes: &[u8], requested: Option<u32>) -> Result<Vec<Json>> {
    let a = Analyzer::new(bytes)?;
    let map = a.map();
    let entries = if let Some(rva) = requested {
        vec![rva]
    } else {
        map.functions
            .iter()
            .map(|f| f.range.begin_rva)
            .chain(a.discovery()?.candidates.keys().copied())
            .collect()
    };
    entries
        .into_iter()
        .map(|rva| {
            let skip = map
                .lookup(rva)
                .is_some_and(|f| !f.has_file_bytes(&map.headers));
            let mut row = if skip {
                json!({"entry_rva":rva,"status":"unavailable","reason":"missing file-backed code"})
            } else {
                characterize(&a, rva).with_context(|| format!("characterizing {rva:#x}"))?
            };
            if let Some(names) = map.exports.get(&rva) {
                row["exports"] = json!(names);
            }
            Ok(row)
        })
        .collect()
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1).peekable();
    let out = args
        .next()
        .context("usage: characterize OUTPUT_STEM [--entry HEX_RVA] PATH SHA256 ...")?;
    let requested = if args.next_if(|arg| arg == "--entry").is_some() {
        Some(u32::from_str_radix(
            args.next().context("entry RVA")?.trim_start_matches("0x"),
            16,
        )?)
    } else {
        None
    };
    let mut text = String::new();
    let mut images = vec![];
    let mut stats = BTreeMap::<String, usize>::new();
    let mut rules: BTreeMap<_, _> = Rule::ALL
        .into_iter()
        .map(|k| (k, RuleCounts::default()))
        .collect();
    while let Some(path) = args.next() {
        let digest = args.next().context("SHA-256 required")?;
        let bytes = fs::read(&path)?;
        let hash = sha256(&bytes);
        ensure!(
            hash.eq_ignore_ascii_case(&digest),
            "SHA-256 mismatch for {path}"
        );
        let name = Path::new(&path)
            .file_name()
            .context("filename")?
            .to_string_lossy();
        let name = name
            .strip_suffix(".exe.bin")
            .map(|stem| format!("{stem}.exe"))
            .unwrap_or_else(|| name.into_owned());
        eprintln!("Static analysis of {name}");
        let mut image = json!({"name":name,"sha256":hash});
        let rows = match inspect(&bytes, requested) {
            Ok(rows) => rows,
            Err(e)
                if Analyzer::new(&bytes)
                    .and_then(|a| a.discovery().map(|_| ()))
                    .is_err()
                    && requested.is_none() =>
            {
                image["unavailable"] = json!(format!("{e:#}"));
                text.push_str(&format!("{name} unavailable {e:#}\n"));
                images.push(image);
                *stats.entry("unavailable_images".into()).or_default() += 1;
                continue;
            }
            Err(e) => return Err(e),
        };
        let mut totals = BTreeMap::<String, usize>::new();
        for row in &rows {
            let entry = row["entry_rva"].as_u64().unwrap();
            let status = row["status"].as_str().unwrap();
            *totals.entry(status.into()).or_default() += 1;
            let risk = match row["pressure"]["would_require_spill"].as_bool() {
                Some(true) => "would-spill",
                Some(false) => "no-spill",
                None => "unrated",
            };
            *totals.entry(risk.into()).or_default() += 1;
            let gadgets = row["gadgets"].as_array().map_or(0, Vec::len);
            *totals.entry("gadgets".into()).or_default() += gadgets;
            for class in row["classes"].as_array().into_iter().flatten() {
                *totals.entry(class.as_str().unwrap().into()).or_default() += 1;
            }
            for key in ["before", "after"] {
                *totals.entry(format!("ssa_{key}")).or_default() +=
                    row["rewrites"][key].as_u64().unwrap_or(0) as usize;
            }
            for (key, c) in &mut rules {
                let rule = &row["rewrites"]["rules"][serde_json::to_value(key)?.as_str().unwrap()];
                c.fires += rule["fires"].as_u64().unwrap_or(0) as usize;
                c.removed += rule["removed"].as_u64().unwrap_or(0) as usize;
            }
            use std::fmt::Write as _;
            let count = |key: &str| row[key].as_array().map_or(0, Vec::len);
            let classes = row["classes"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Json::as_str)
                .collect::<Vec<_>>()
                .join(",");
            let end = if let Some(reason) = row["reason"].as_str() {
                reason.to_string()
            } else {
                let return_value = &row["folded_returns"][0]["rax"];
                let mut result = format!(
                    "SSA {} -> {}  slots={}  frontiers={}",
                    row["rewrites"]["before"],
                    row["rewrites"]["after"],
                    count("slots"),
                    count("frontiers")
                );
                if let Some(form) = return_value["form"].as_str() {
                    let clipped = if form.len() > 120 {
                        format!("{}...", &form[..120])
                    } else {
                        form.into()
                    };
                    write!(
                        &mut result,
                        "  rax={} ({})",
                        clipped,
                        return_value["confidence"].as_str().unwrap()
                    )?;
                } else if let Some(form) = row["frontiers"][0]["operand"]["form"].as_str() {
                    write!(&mut result, "  first operand={form}")?;
                }
                result
            };
            writeln!(
                &mut text,
                "{name} {entry:#x} {status} {risk} {classes} gadgets={gadgets}  {end}"
            )?;
            if requested.is_some() {
                for site in row["frontiers"].as_array().into_iter().flatten() {
                    writeln!(
                        &mut text,
                        "  {:#x} {}  {}  rcx={}",
                        site["frontier"]["site_rva"].as_u64().unwrap(),
                        site["frontier"]["kind"].as_str().unwrap(),
                        site["operand"]["form"].as_str().unwrap_or("?"),
                        site["inputs"]["rcx"]["form"].as_str().unwrap_or("?")
                    )?;
                }
                for slot in row["slots"].as_array().into_iter().flatten() {
                    for (label, at) in slot["stores"].as_object().into_iter().flatten() {
                        if label.starts_with("entry.") || label.starts_with("arg") {
                            writeln!(
                                &mut text,
                                "  entry.rsp{}{:#x}  {} bytes  {} captured at {:#x}",
                                if slot["offset"].as_i64().unwrap() < 0 {
                                    "-"
                                } else {
                                    "+"
                                },
                                slot["offset"].as_i64().unwrap().unsigned_abs(),
                                slot["bytes"],
                                label,
                                at.as_u64().unwrap()
                            )?;
                        }
                    }
                }
            }
        }
        eprintln!("{name} {totals:?}");
        for (k, v) in &totals {
            *stats.entry(k.clone()).or_default() += v;
        }
        image["summary"] = json!(totals);
        image["functions"] = Json::Array(rows);
        images.push(image);
    }
    ensure!(!images.is_empty(), "supply PATH SHA256 pairs");
    let summary = json!({"counts":stats,"rules":rules});
    eprintln!("{summary}");
    let mut result = json!({"schema":SCHEMA,"summary":summary});
    result["images"] = Json::Array(images);
    let mut intro = format!(
        "{SCHEMA}\n{}\n\n{:20} {:>10} {:>10}\n",
        summary["counts"], "Rule", "Fires", "Removed"
    );
    for (k, c) in &rules {
        intro.push_str(&format!(
            "{:20} {:>10} {:>10}\n",
            serde_json::to_value(k)?.as_str().unwrap(),
            c.fires,
            c.removed
        ));
    }
    if out == "-" {
        // In the sandbox the parent accepts a single bounded response.
        serde_json::to_writer(
            std::io::stdout().lock(),
            &json!({"report":result,"text":format!("{intro}\n{text}")}),
        )?;
    } else {
        let mut file = std::io::BufWriter::new(fs::File::create(format!("{out}.json"))?);
        serde_json::to_writer(&mut file, &result)?;
        file.flush()?;
        fs::write(format!("{out}.txt"), format!("{intro}\n{text}"))?;
    }
    Ok(())
}
