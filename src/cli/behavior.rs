//! Render only statements already supported by the adjacent evidence.
use serde_json::Value as Json;
use std::fmt::Write;

fn list(v: &Json) -> String {
    v.as_array()
        .into_iter()
        .flatten()
        .map(|k| {
            k.as_str()
                .map(str::to_uppercase)
                .unwrap_or_else(|| k.to_string())
        })
        .collect::<Vec<_>>()
        .join(", ")
}

// Describe only the observed use of the result. A different caller may
// consume other registers or take a different branch.
fn use_summary(h: &Json) -> Option<String> {
    let ret = &h["on_return"];
    let [caller] = h["caller_uses"]["branches"].as_array()?.as_slice() else {
        return None;
    };
    let [check, gate, action] = caller["nonzero_path"].as_array()?.as_slice() else {
        return None;
    };
    let imp = &action["import_use"];
    let reg = imp["via_register"].as_str()?;
    let inner = &gate["producer"]["inner_call"];
    let restore = &inner["conditional_restores"][reg];
    if check["site"] != caller["if_nonzero"]
        || gate["kind"] != "skip_if_zf"
        || inner["rcx_from_entry"] != "rax"
        || inner["returns_inner_rax"] != true
        || ret["address"] != ret["zero_test"]["rva"]
        || ret["zero_test"]["bits"] != 64
        || !ret["registers"].as_array()?.iter().any(|r| r == "rax")
        || !restore.is_object()
    {
        return None;
    }
    let name = imp["import"].as_str()?.rsplit('!').next()?;
    let bits = h["if_low_image_base_bits_zero"].as_u64()?;
    let guard = if bits == 0 {
        String::new()
    } else {
        format!(" if the low {bits} image-base bits are zero")
    };
    Some(format!(
        "\nUse in caller {}{guard}\nThis function returns the address of a 64-bit slot at RVA {} and reports whether it is empty in ZF.\nThe caller skips {name} if the slot is zero or a second check returns a zero low byte.\nOtherwise it reloads the argument from the slot, assuming {} survives the check.\n",
        caller["caller"].as_str()?,
        ret["address"].as_str()?,
        reg.to_uppercase()
    ))
}

fn candidate(s: &mut String, h: &Json) {
    let Some(entry) = h["entry"].as_str() else {
        return;
    };
    let guard = h["if_low_image_base_bits_zero"].as_u64().unwrap();
    writeln!(s, "\nStatic candidate    RVA {entry}").unwrap();
    if guard > 0 {
        writeln!(
            s,
            "This interpretation requires the low {guard} image-base bits to be zero."
        )
        .unwrap();
    }
    if let Some(reason) = h["reason"].as_str() {
        writeln!(s, "Analysis stopped because of {reason}.").unwrap();
        return;
    }
    let ptr = &h["leaf_rax"];
    let object = ptr["rva"].as_str().unwrap();
    writeln!(
        s,
        "The leaf at {} returns a pointer into {} at RVA {object}. The pointed-to value is unknown.",
        h["leaf"].as_str().unwrap(),
        ptr["section"].as_str().unwrap()
    )
    .unwrap();
    let post = &h["on_return"];
    if let Some(address) = post["zero_test"]["rva"].as_str() {
        writeln!(
            s,
            "{} tests the {}-bit value at RVA {address}. ZF is set if the value is zero.",
            post["zero_test"]["site"].as_str().unwrap(),
            post["zero_test"]["bits"]
        )
        .unwrap();
    }
    for caller in h["caller_uses"]["branches"]
        .as_array()
        .into_iter()
        .flatten()
    {
        writeln!(
            s,
            "The caller branches at {} to {} for zero or {} for nonzero.",
            caller["branch"].as_str().unwrap(),
            caller["if_zero"].as_str().unwrap(),
            caller["if_nonzero"].as_str().unwrap()
        )
        .unwrap();
        let steps = caller["nonzero_path"].as_array().into_iter().flatten();
        for step in steps.clone() {
            let site = step["site"].as_str().unwrap();
            if step["kind"] == "skip_if_zf" {
                let inner = &step["producer"]["inner_call"];
                if let Some(next) = inner["site"].as_str()
                    && inner["rcx_from_entry"] == "rax"
                    && inner["returns_inner_rax"] == true
                {
                    writeln!(s,"The check passes its input RAX in RCX to an unresolved call at {next} and tests the low byte of the result.").unwrap();
                    for reg in steps
                        .clone()
                        .filter_map(|a| a["import_use"]["via_register"].as_str())
                    {
                        let save = &inner["conditional_restores"][reg];
                        if let (Some(from), Some(to)) =
                            (save["save"].as_str(), save["reload"].as_str())
                        {
                            writeln!(s,"The check saves {} at {from} and reloads it at {to}. This requires the inner call to restore the stack and leave the saved slot intact.",reg.to_uppercase()).unwrap();
                        }
                    }
                }
                let condition = step["producer"]["zf_when"].as_str().unwrap_or("ZF is set");
                writeln!(
                    s,
                    "{site} skips to {} if {condition}.",
                    step["target"].as_str().unwrap()
                )
                .unwrap();
            } else {
                writeln!(s, "{site} calls {}.", step["entry"].as_str().unwrap()).unwrap();
                let usage = &step["import_use"];
                if let Some(name) = usage["import"].as_str() {
                    let reg = usage["via_register"].as_str().unwrap().to_uppercase();
                    writeln!(s,"The helper loads RCX from [{reg}] and jumps through the import slot for {name}.").unwrap();
                    writeln!(s,"If {reg} still holds the address at RVA {object}, the argument is a fresh read of that slot.").unwrap();
                }
            }
        }
    }
}

pub(super) fn text(doc: &Json) -> String {
    let mut s = String::new();
    let subject = &doc["subject"];
    let name = subject["name"]
        .as_str()
        .or_else(|| subject["entry_rva"].as_str())
        .unwrap_or("Function");
    writeln!(
        s,
        "{name}    Static behavior\n{}",
        doc["scope"].as_str().unwrap()
    )
    .unwrap();
    for read in doc["computed_stack_reads"].as_array().into_iter().flatten() {
        let src = &read["source"];
        let form = match src["kind"].as_str() {
            Some("parameter") => format!("entry.{}", src["location"].as_str().unwrap()),
            Some("constant") => format!("{:#x}", src["bits"].as_u64().unwrap()),
            _ => continue,
        };
        writeln!(s, "read@{} = {form}", read["site"].as_str().unwrap()).unwrap();
    }
    for b in doc["boundaries"].as_array().unwrap() {
        if let Some(summary) = use_summary(&b["static_candidate"]) {
            s.push_str(&summary);
        }
        let kind = b["kind"].as_str().unwrap();
        let site = b["site"].as_str().unwrap();
        if kind == "return_rax" {
            writeln!(
                s,
                "\n{site}    RAX = {}",
                b["value"]["expression"].as_str().unwrap()
            )
            .unwrap();
            continue;
        }
        writeln!(
            s,
            "\n{site}    {}    Destination unverified",
            kind.replace('_', " ")
        )
        .unwrap();
        let regs = list(&b["unchanged_gprs"]);
        if let Some(copies) = b["unchanged_gprs"].as_array()
            && ["rcx", "rdx", "r8", "r9"]
                .iter()
                .all(|&r| copies.iter().any(|v| v == r))
            && b["after_normal_return"]["copies_of_call_rax"]
                .as_array()
                .is_some_and(|rs| rs.iter().any(|v| v == "rax"))
        {
            writeln!(s,"The caller passes through all four Windows x64 integer argument registers and returns the callee's RAX unchanged.").unwrap();
        }
        if !regs.is_empty() {
            writeln!(s, "Unchanged from entry    {regs}").unwrap();
        }
        let before = &b["before"];
        if before["writes_confined_below_entry_rsp"] == true {
            writeln!(
                s,
                "All modeled writes before the transfer stay below entry RSP."
            )
            .unwrap();
            writeln!(
                s,
                "Write sites    {}    Direct call sites summarized    {}",
                before["stores"]["below_rsp"],
                before["summarized_calls"].as_array().unwrap().len()
            )
            .unwrap();
        }
        let outgoing = &before["outgoing_stack"];
        let args = list(&outgoing["same_position_stack_slots"]);
        if !args.is_empty() {
            writeln!(
                s,
                "Windows x64 stack positions copied unchanged at {}    {args}",
                outgoing["copied_by"].as_str().unwrap()
            )
            .unwrap();
            writeln!(s, "The callee's signature is unknown.").unwrap();
        }
        let op = &b["operand"];
        if let Some(expr) = op["expression"].as_str() {
            writeln!(s, "\nTransfer operand    {expr}").unwrap();
            if let Some(cases) = op["last_writer"]["cases"].as_array() {
                let sites = cases
                    .iter()
                    .filter(|a| a["excluded"] == false)
                    .map(|a| a["site"].as_str().unwrap())
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(
                    s,
                    "The equation covers every remaining last writer ({sites})."
                )
                .unwrap();
            }
            for read in op["entry_stack"].as_array().into_iter().flatten() {
                writeln!(s,"{} reads {} bytes at entry RSP {:+#x}. {} bits can affect the operand over unrestricted symbolic inputs.",
                    read["load"].as_str().unwrap(),read["bytes_read"],read["offset"].as_i64().unwrap(),read["influential_bits"]).unwrap();
                for p in read["windows_x64_stack_slots"].as_array().unwrap() {
                    writeln!(
                        s,
                        "Windows x64 stack position {}    mask {}",
                        p["position"],
                        p["mask"].as_str().unwrap()
                    )
                    .unwrap();
                }
            }
            if let Some(expr) = op["conditional"]["expression"].as_str() {
                writeln!(
                    s,
                    "If the low {} image-base bits are zero, the operand simplifies to {expr}.",
                    op["conditional"]["if_low_image_base_bits_zero"]
                )
                .unwrap();
            }
        }
        let post = &b["after_normal_return"];
        if let Some(ret) = post["return_site"].as_str() {
            writeln!(
                s,
                "\nOn normal return    Reads {}    Writes {}    No conditional branches",
                post["reads"], post["writes"]
            )
            .unwrap();
            for a in post["other_accesses"].as_array().into_iter().flatten() {
                let uses = a["outputs"]
                    .as_object()
                    .map(|m| {
                        m.keys()
                            .map(|k| k.to_uppercase())
                            .collect::<Vec<_>>()
                            .join(", ")
                    })
                    .unwrap_or_default();
                let uses = if uses.is_empty() {
                    String::new()
                } else {
                    format!(" Traced outputs include {uses}.")
                };
                writeln!(
                    s,
                    "{}    {} {} bits at {}. This access can fault.{uses}",
                    a["site"].as_str().unwrap(),
                    a["kind"].as_str().unwrap(),
                    a["bits"],
                    a["address"].as_str().unwrap_or("an unresolved address")
                )
                .unwrap();
            }
            let results = list(&post["copies_of_call_rax"]);
            if !results.is_empty() {
                writeln!(
                    s,
                    "{ret}    Registers holding the callee's RAX value    {results}"
                )
                .unwrap();
            }
        }
        candidate(&mut s, &b["static_candidate"]);
    }
    s
}
