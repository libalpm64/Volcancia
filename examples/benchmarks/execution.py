"""Measure the owned Windows x64 fixtures. No binary or test path is accepted."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
ORIGINAL = {
    "cpp": ("native", "structural", "ssa"),
    "rust": ("native", "structural", "ssa"),
    "partial": ("native", "structural", "ssa", "ir"),
    "loop": ("native", "structural", "ssa", "ir"),
}
ROUTES = ("structural", "ssa", "ir", "mixed")
MANIFEST = (ROOT / "tests/native/pilot.txt").read_text(encoding="utf-8").splitlines()
INTEGERS = {line.partition("|")[0]: line.partition("|")[2] for line in MANIFEST}
# Ordered nodes describe the linked path. A repeated node must resolve to
# the same entry. Each fixture invocation is counted once, even in recursion.
DIRECTIONS = {
    "ssa_to_structural": ("ssa", "structural"),
    "structural_to_ssa": ("structural", "ssa"),
}
CROSS = {
    "cross_calls": ("Nested calls", (0, 1, 2), 80, 64),
    "cross_indirect": ("Indirect recursion", (0, 1, 0), 68, 34),
    "cross_eh": ("C++ exceptions", (0, 1), 8, 4),
}
CASES = {
    **ORIGINAL,
    **{name: ("native", *ROUTES) for name in INTEGERS},
    **{name: ("native", *DIRECTIONS) for name in CROSS},
}
CONTROLS = [
    "execution_pilot_integer_controls",
    "native_loop_trace_matches_each_version_and_stops_at_the_call",
    "linked_cpp_exception_frame_reuses_relative_sites",
    "linked_rust_exception_frame_reuses_relative_sites",
    "native_home_bytes_survive_a_partial_store",
]
COMMAND = [
    "cargo", "test", "--offline", "--locked", "-p", "volcanica",
    "--test", "branches", "--test", "structural", "--test", "independent",
    "--", "--test-threads=1", "--nocapture", *CONTROLS, "execution_pilot",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source_digest():
    # HEAD alone does not identify a local research build.
    digest = hashlib.sha256()
    paths = ["Cargo.toml", "Cargo.lock", "build.rs", "rust-toolchain.toml",
             "examples/benchmarks/execution.py"]
    for folder in ("crates", "src", "tests"):
        paths.extend(p.relative_to(ROOT).as_posix() for p in (ROOT / folder).rglob("*")
                     if p.is_file() and not p.is_symlink())
    for name in sorted(paths):
        digest.update(name.encode() + b"\0")
        digest.update(hashlib.sha256((ROOT / name).read_bytes()).digest())
    return digest.hexdigest()


def check_batch(records):
    require(len(CASES) == len(ORIGINAL) + len(MANIFEST) + len(CROSS) and INTEGERS,
            "Empty or duplicate integer fixture")
    images = {}
    streams = set()
    for case, mixed_backend in INTEGERS.items():
        ref = records[case, "native"]
        detail = ref["detail"]
        streams.add(detail["input_sha256"])
        require((ref["total"], ref["held_out"]) == (80, 64)
                and ref["paths"] == ["return"] and detail["home_bytes"] == 32 * ref["total"]
                and ref["total"] <= detail["defined_flags"] <= 7 * ref["total"]
                and re.fullmatch("[0-9a-f]{64}", detail["observation_sha256"]),
                f"{case}: incomplete native batch")
        for route in CASES[case]:
            row = records[case, route]
            data = row["detail"]
            tag = f"{case}/{route}"
            for key in ("input_sha256", "observation_sha256", "defined_flags", "home_bytes"):
                require(data[key] == detail[key], f"{tag}: changed {key}")
            if route == "ir":
                require(data["rva"] == detail["rva"], f"{tag}: wrong IR entry")
                continue
            image = row["output_sha256"]
            require(image == images.setdefault(route, image), f"{tag}: inconsistent batch image")
            if route == "native":
                continue
            backend = route
            if route == "mixed":
                backend = mixed_backend or "ssa"
            require(data["backend"] == backend and row["conditional"] is False
                    and data["rva"] != detail["rva"] and image != ref["image_sha256"],
                    f"{tag}: unexpected backend, condition or destination")
    require(len(streams) == 1 and re.fullmatch("[0-9a-f]{64}", streams.pop()),
            "Missing or different batch input streams")


def check_cross(records):
    for case, (_, nodes, total, held) in CROSS.items():
        reference = records[case, "native"]
        original = set()
        for route in ("native", *DIRECTIONS):
            row = records[case, route]
            tag = f"{case}/{route}"
            detail = row["detail"]
            require((row["total"], row["held_out"]) == (total, held),
                    f"{tag}: wrong input partition")
            for key in ("input_sha256", "observation_sha256"):
                require(re.fullmatch("[0-9a-f]{64}", detail[key])
                        and detail[key] == reference["detail"][key], f"{tag}: changed {key}")
            edges = detail["edges"]
            require(isinstance(edges, list) and len(edges) == len(nodes) - 1,
                    f"{tag}: missing or extra calls")
            backends = DIRECTIONS.get(route, ("native", "native"))
            entries = {}
            for i, edge in enumerate(edges):
                require((edge["from"], edge["to"]) == (backends[i % 2], backends[1 - i % 2]),
                        f"{tag}: wrong backend on edge {i}")
                for node, rva in ((nodes[i], edge["caller_rva"]),
                                  (nodes[i + 1], edge["callee_rva"])):
                    require(type(rva) is int and 0 < rva < 2**32
                            and entries.setdefault(node, rva) == rva,
                            f"{tag}: disconnected call chain at edge {i}")
                require(type(edge["call_rva"]) is int and edge["caller_rva"] <= edge["call_rva"] < 2**32,
                        f"{tag}: invalid call site on edge {i}")
            if case == "cross_calls":
                require(detail["memory_words"] == 4 and detail["unwind_records"] == 3
                        and detail["entry_rva"] == entries[0]
                        and detail["held_out_matched"] == (None if route == "native" else held)
                        and all(e["argument_5_bytes"] == 8 for e in edges),
                        f"{tag}: missing stack or shared memory evidence")
            elif case == "cross_indirect":
                # Four sweeps of depths 0..16 alternate A->B, B->A.
                counts = [4 * sum((d + 1 - i) // 2 for d in range(17)) for i in range(2)]
                require([e["observations"] for e in edges] == counts
                        and all(e["kind"] == "indirect" and e["register"] == "r11" for e in edges),
                        f"{tag}: incomplete indirect target trace")
            elif case == "cross_eh":
                require(edges[0]["executions"] == total
                        and edges[0]["caller_witness_rva"] > entries[0]
                        and edges[0]["callee_witness_rva"] > entries[1]
                        and set(row["paths"]) == {"normal_return", "inner_catch", "outer_catch",
                                                  "outward_propagation"}
                        and len(detail["observations"]) == total
                        and detail["observations"] == reference["detail"]["observations"],
                        f"{tag}: changed exception observations")
            addresses = set(entries.values())
            require(len(addresses) == len(set(nodes)), f"{tag}: aliased functions")
            if route == "native":
                require(row["conditional"] is None, f"{tag}: native condition status")
                original = addresses
            else:
                require(addresses.isdisjoint(original)
                        and row["output_sha256"] != reference["image_sha256"],
                        f"{tag}: reference body reused")
                require(row["conditional"] is (case == "cross_indirect"),
                        f"{tag}: changed runtime assumptions")


def cross_summary(records):
    result = {}
    for route in DIRECTIONS:
        rows = [records[case, route] for case in CROSS]
        result[route] = {
            "programs": len(rows),
            "executions": sum(r["total"] for r in rows),
            "matched": sum(r["matched"] for r in rows),
            "held_out": sum(r["held_out"] for r in rows),
            "conditional_programs": sum(r["conditional"] for r in rows),
            "linked_edges": sum(len(r["detail"]["edges"]) for r in rows),
        }
    return result


def cross_report(records, stats):
    lines = ["## Calls between generated functions", "",
             "Each program runs twice against its native reference, once per entry backend. "
             "A run counts one top-level input. Nested calls and recursive steps do not inflate "
             "the counts. The two directions reuse the same inputs.", "",
             "| Program | Entry backend | Linked calls | Conditional | Held out | Matches / runs |",
             "|---|---|---:|---|---:|---:|"]
    for case, (name, _, _, _) in CROSS.items():
        for route, (entry, _) in DIRECTIONS.items():
            row = records[case, route]
            conditional = "yes" if row["conditional"] else "no"
            lines.append(f"| {name} | {entry} | {len(row['detail']['edges'])} | {conditional} | "
                         f"{row['held_out']} | {row['matched']}/{row['total']} |")
    lines.append("")
    for route, (entry, callee) in DIRECTIONS.items():
        s = stats["cross_function"][route]
        lines.append(f"- {entry} to {callee} matched {s['matched']}/{s['executions']} inputs "
                     f"including {s['held_out']} held out across {s['programs']} programs.")
    lines += ["", "The direct chain checks a fifth stack argument and four shared words. "
              "Indirect recursion is conditional on the two linked targets. The harness checks "
              "each target address before comparing the normalized trace. The C++ pair checks "
              "return values, catch boundaries, cleanup order and the caller addresses observed "
              "by both markers. The fixture linker binds the selected calls and keeps the "
              "original runtime and helpers mapped.", "", "## Individual functions", ""]
    return lines


def collect(log):
    for test in CONTROLS:
        require(test in log, f"Control was filtered out: {test}")
    require("... ignored" not in log and "defined flag checks matched" in log,
            "A required control did not run")
    records = {}
    for line in log.splitlines():
        _, marker, data = line.partition("VOLCANICA_PILOT ")
        if not marker:
            continue
        row = json.loads(data)
        key = row["case"], row["route"]
        require(key not in records, f"Duplicate record: {key}")
        records[key] = row
    expected = {(case, route) for case, routes in CASES.items() for route in routes}
    require(records.keys() == expected, f"Unexpected or missing routes: {expected ^ records.keys()}")
    for (case, route), row in records.items():
        ref = records[case, "native"]
        tag = f"{case}/{route}"
        require(re.fullmatch("[0-9a-f]{64}", row["image_sha256"])
                and row["image_sha256"] == ref["image_sha256"], f"{tag}: different input image")
        require(isinstance(row["executed"], bool) and isinstance(row["discovered"], bool),
                f"{tag}: missing stage evidence")
        require(isinstance(row["paths"], list) and len(set(row["paths"])) == len(row["paths"]),
                f"{tag}: expected unique path names")
        require(all(type(row[k]) is int for k in ("total", "held_out")), f"{tag}: invalid counts")
        require(row["executed"], f"{tag}: new execution stop")
        require(row["discovered"] and row["total"] > 0 and 0 < row["held_out"] <= row["total"]
                and row["paths"], f"{tag}: missing executions or held-out inputs")
        require((row["total"], row["held_out"]) == (ref["total"], ref["held_out"]),
                f"{tag}: inputs dropped")
        if case == "partial" or case in INTEGERS or case in CROSS:
            require(row["detail"]["input_sha256"] == ref["detail"]["input_sha256"],
                    f"{tag}: different argument stream")
        elif case == "loop":
            require(row["detail"]["inputs_limit_start"] == ref["detail"]["inputs_limit_start"],
                    f"{tag}: different loop inputs")
        else:
            require(row["detail"]["observations"] == ref["detail"]["observations"],
                    f"{tag}: exception observations changed")
        if route in ("native", "ir"):
            require(row["output_sha256"] == (row["image_sha256"] if route == "native" else None)
                    and row["emitted"] is None and row["linked"] is None,
                    f"{tag}: inconsistent image or link status")
        if route == "native":
            require(row["matched"] is None, f"{tag}: native is the reference")
            continue
        require(set(row["paths"]) == set(ref["paths"]), f"{tag}: observed paths changed")
        if route != "ir":
            require(row["emitted"] is True and row["linked"] is True
                    and re.fullmatch("[0-9a-f]{64}", row["output_sha256"]),
                    f"{tag}: missing linked output")
        require(type(row["matched"]) is int and row["matched"] == row["total"], f"{tag}: discrepancy in {row['detail']}")
    check_batch(records)
    check_cross(records)
    return records


# Each cross-function result belongs to a program. Bind each participant
# to its original RVA, never to the generated address or just its name.
MEMBERS = {
    "cross_calls": ("outer", "middle", "leaf"),
    "cross_indirect": ("a", "b"),
    "cross_eh": ("outer", "inner"),
}


def function_view(log, records):
    indexed = {}
    identities = set()
    for line in log.splitlines():
        _, marker, value = line.partition("VOLCANICA_FUNCTION ")
        if not marker:
            continue
        item = json.loads(value)
        name, row = item["fixture"], item["row"]
        identity = row["image_sha256"], row["entry_rva"]
        require(name not in indexed and identity not in identities, f"Duplicate function {name}")
        require(row["discovery"]["status"] == "found" and row["observations"] == [],
                f"{name}: invalid static probe")
        identities.add(identity)
        indexed[name] = row

    functions = []
    for case, routes in CASES.items():
        ref = records[case, "native"]
        detail = ref["detail"]
        if case in CROSS:
            edges = detail["edges"]
            entries = [edges[0]["caller_rva"], *(e["callee_rva"] for e in edges)]
            names = [f"{case}.{member}" for member in MEMBERS[case]]
        else:
            names = [case]
            entries = [detail.get("rva", detail.get("entry_rva"))]
        for i, name in enumerate(names):
            require(name in indexed, f"Missing function {name}")
            row = indexed.pop(name)
            require(row["image_sha256"] == ref["image_sha256"], f"{name}: wrong source image")
            if case == "loop":
                require("word_loop" in row["name"].split(" | "), "Wrong loop export")
            else:
                require(row["entry_rva"] == entries[i], f"{name}: wrong source entry")
            row["fixture"] = name
            row["reference"] = {"total": ref["total"], "held_out": ref["held_out"],
                                "paths": ref["paths"]}
            for route in routes:
                if route == "native":
                    continue
                r = records[case, route]
                backend = DIRECTIONS[route][i % 2] if case in CROSS else (
                    r["detail"].get("backend") or route)
                row["observations"].append({
                    "case": case, "scope": "program" if case in CROSS else "function",
                    "route": route, "backend": backend, "output_sha256": r["output_sha256"],
                    "total": r["total"], "held_out": r["held_out"], "matched": r["matched"],
                    "conditional": r["conditional"], "stop": r["detail"].get("diagnostic"),
                })
            functions.append(row)
    require(not indexed, f"Unexpected function rows {list(indexed)}")
    return {"schema": "volcanica.functions.x64.v1", "functions": functions}


def function_markdown(view):
    functions = view["functions"]
    relocated = sum(f["structural"]["status"] == "relocated" for f in functions)
    emitted = sum(f["ssa"]["status"] == "emitted" for f in functions)
    partial = sum(f["ir"]["status"] == "partial" for f in functions)
    out = ["# Function inventory", "",
           f"Of {len(functions)} discovered functions, {relocated} relocated and the range "
           f"compiler emitted {emitted}. Independent IR was partial for {partial}.",
           "", "The structural and SSA columns are offline probes. The remaining columns "
           "show matches on the linked or interpreted fixture. Counts marked with * depend "
           "on a runtime condition. A dash means that route was not attempted.",
           "", "Program counts repeat for each participant and must be counted only once. "
           "The backend shown is the one used for that function. The original runtime remains mapped.",
           "", "[Machine-readable rows](functions.json) / [Route details](report.md)", ""]
    for program in (False, True):
        labels = ("SSA entry", "Structural entry") if program else ("Structural", "SSA", "IR", "Mixed")
        routes = tuple(DIRECTIONS) if program else ROUTES
        out += ["## " + ("Program observations" if program else "Function observations"), "",
                "| Fixture | RVA | Structural probe | Independent IR | SSA selection | "
                + " | ".join(labels) + " |",
                "|---|---:|---|---|---|" + "---|" * len(labels)]
        for row in functions:
            obs = {r["route"]: r for r in row["observations"]}
            if (next(iter(obs.values()))["scope"] == "program") != program:
                continue
            def result(route):
                if route not in obs:
                    return "-"
                r = obs[route]
                if r["stop"]:
                    return r["stop"].replace("|", "\\|").replace("\n", " ")
                kind = r["backend"] + " " if program or route == "mixed" else ""
                return f"{kind}{r['matched']}/{r['total']}" + ("\\*" if r["conditional"] else "")
            ssa = row["ssa"]
            selection = ssa.get("kind", ssa["status"])
            if ssa.get("paired_memory"):
                selection += " (paired reads)"
            if ssa.get("minimum_argument_slots"):
                selection += f" ({ssa['minimum_argument_slots']} slots)"
            structural = row["structural"]
            placement = structural["status"]
            if structural.get("retained"):
                placement += f" ({structural['retained']} retained)"
            out.append(f"| {row['fixture']} | 0x{row['entry_rva']:x} | {placement} | "
                       f"{row['ir']['status']} | {selection} | "
                       + " | ".join(result(route) for route in routes) + " |")
        out.append("")
    return "\n".join(out)


def summarize(records):
    refs = [records[c, "native"] for c in CASES if c not in CROSS]
    stats = {"targets": len(refs), "discovered": sum(r["discovered"] for r in refs)}
    for route in ROUTES:
        group = [r for (c, k), r in records.items() if k == route]
        ran = [r for r in group if r["executed"]]
        counts = {
            "attempted": len(group),
            "executed_targets": len(ran),
            "executions": sum(r["total"] for r in ran),
            "held_out": sum(r["held_out"] for r in ran),
            "matched": sum(r["matched"] for r in ran),
        }
        if route != "ir":
            counts.update(emitted=sum(r["emitted"] is True for r in group),
                          linked=sum(r["linked"] is True for r in group))
        batch = [r for r in ran if r["case"] in INTEGERS]
        counts["conditional_targets"] = sum(r["conditional"] is True for r in ran)
        counts["integer_batch"] = {
            "targets": len(batch),
            "executions": sum(r["total"] for r in batch),
            "held_out": sum(r["held_out"] for r in batch),
            "defined_flags": sum(r["detail"]["defined_flags"] for r in batch),
            "home_bytes": sum(r["detail"]["home_bytes"] for r in batch),
            "backends": {k: sum(r["detail"]["backend"] == k for r in batch)
                         for k in ("ssa", "structural")} if route != "ir" else {},
        }
        stats[route] = counts
    stats["cross_function"] = cross_summary(records)
    return stats


def markdown(records, stats):
    out = ["# Native differential pilot", "", "[Function inventory](functions.md) / [JSON](functions.json)", "", *cross_report(records, stats),
           f"Discovered {stats['discovered']} of {stats['targets']} selected source functions. "
           "The denominator is the fixture list. Execution counts describe the chosen inputs.",
           "", "| Route | Emitted | Linked | Targets run | Held-out runs | Matches / runs |",
           "|---|---:|---:|---:|---:|---:|"]
    for key in ROUTES:
        s = stats[key]
        out.append(f"| {key} | {s.get('emitted', 'n/a')} | {s.get('linked', 'n/a')} | "
                   f"{s['executed_targets']}/{s['attempted']} | {s['held_out']} | "
                   f"{s['matched']}/{s['executions']} |")
    mixed = stats["mixed"]["integer_batch"]["backends"]
    out += ["", "## Integer batch", "",
            f"Each of {len(INTEGERS)} functions receives 16 boundary pairs and 64 held-out pairs. "
            f"The mixed executable contains {mixed['ssa']} SSA bodies and "
            f"{mixed['structural']} structural copies. Assignments are pinned to checkpoint 143 for comparison. "
            "Mixed results overlap the other routes and never count toward SSA emission.",
            "", "| Route | Targets | Matches | Held out | Defined flag checks | Home bytes checked |",
            "|---|---:|---:|---:|---:|---:|"]
    for key in ROUTES:
        b = stats[key]["integer_batch"]
        out.append(f"| {key} | {b['targets']} | {b['executions']} | {b['held_out']} | "
                   f"{b['defined_flags']} | {b['home_bytes']} |")
    out += ["", "## Original fixtures", "",
            "| Fixture | Route | Conditional | Inputs | Held out | Matches | Observed paths or stop |",
            "|---|---|---|---:|---:|---:|---|"]
    for case, routes in ORIGINAL.items():
        for route in routes:
            r = records[case, route]
            paths = ", ".join(r["paths"]) if r["executed"] else r["detail"]["diagnostic"]
            paths = paths.replace("|", "\\|").replace("\n", " ")
            condition = {True: "yes", False: "no", None: "n/a"}[r["conditional"]]
            matched = r["matched"] if r["matched"] is not None else "n/a"
            out.append(f"| {case} | {route} | {condition} | {r['total']} | "
                       f"{r['held_out']} | {matched} | {paths} |")
    out += ["", "## Integer results by function", "",
            "Cells count matching observations. A dash means the route did not execute. "
            "Observations cover RAX, defined RFLAGS bits and 32 bytes of caller home space.",
            "", "| Function | Native | Structural | SSA | IR | Mixed | Mixed backend |",
            "|---|---:|---:|---:|---:|---:|---|"]
    for case in INTEGERS:
        values = [records[case, key]["matched"] for key in ROUTES]
        cells = " | ".join(str(v) if v is not None else "-" for v in values)
        out.append(f"| {case} | {records[case, 'native']['total']} | {cells} | "
                   f"{records[case, 'mixed']['detail']['backend']} |")
    loop = records["loop", "native"]["detail"]
    ctrl = records["loop", "ssa"]["detail"]["control"]
    out += ["", "## Loop control", "",
            f"Both backends encoded LAHF at source RVA 0x{ctrl['instruction_rva']:x}. "
            f"Native, structural, SSA and interpreted results agreed on {loop['decisions']} "
            f"decisions, {loop['defined_flags']} flag values and all guarded bytes.",
            "", f"A separate build replaced LAHF with NOP. Its linked SSA version matched "
            f"the reduced native reference on {ctrl['matched']} inputs, including "
            f"{ctrl['held_out']} held out. Only the cross-variant comparison excluded the "
            "sampled AH byte at each visit. The reduced control is outside the table above."]
    out += ["", "## Scope", "",
            "The two exception fixtures check return values, cleanup count and outer catch "
            "behavior. The original runtime remains mapped. The interpreter was not used for "
            "exceptions. The partial store fixture checks both RAX and post-call memory. Its "
            "IR comparison starts at the leaf with modeled caller inputs.",
            "", "The native version supplies the reference. IR observations are separate from "
            "linked execution. An n/a cell denotes an inapplicable or unreported measurement. "
            "Path names describe observed outcomes, not exhaustive control-flow coverage.",
            "", "The branch control caught a changed flag and rejected a shifted site. "
            "Replay stopped at the unresolved call. That path was never run natively.",
            "", "A passing comparison applies only to the measured inputs and observables. "
            "Conditional results keep their caller and memory requirements.",
            "", "[Evidence and build identity](evidence.json) / [Raw test log](tests.log)"]
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="use Cargo's release profile")
    args = parser.parse_args()
    command = COMMAND.copy()
    if args.release:
        command.insert(2, "--release")
    target = ROOT / "target"
    target.mkdir(exist_ok=True)
    folder = Path(tempfile.mkdtemp(prefix="execution-", dir=target))
    print(folder, flush=True)

    def version(*args):
        return subprocess.check_output(args, cwd=ROOT, text=True).strip()

    meta = {
        "revision": version("git", "rev-parse", "HEAD"),
        "source_sha256": source_digest(),
        "rustc": version("rustc", "-Vv"),
        "gcc": version("gcc", "--version").splitlines()[0],
        "g++": version("g++", "--version").splitlines()[0],
        "cargo": version("cargo", "-V"),
        "profile": "release" if args.release else "test",
        "native_flags": {
            "cross_calls": "gcc -O2 -Wall -Werror, fixed image base, no PE timestamp",
            "cross_indirect": "gcc -shared, gcc -O2 -DORIGINAL or -DMIXED (driver)",
            "cross_eh": "g++ -O0 -fno-reorder-blocks-and-partition, fixed image base, no PE timestamp",
            "integers": "gcc -O2 -Wall -Werror, fixed image base, no PE timestamp",
            "partial": "gcc -shared, gcc -O2 (driver)",
            "loop": "g++ -static -std=c++17 -O2",
            "cpp": "g++ -O0 -fno-reorder-blocks-and-partition",
            "rust": "rustc --edition=2024 -Copt-level=2 -Cpanic=unwind -Cstrip=none",
        },
        "command": command,
    }
    require("host: x86_64-pc-windows-gnu" in meta["rustc"], "Windows x64 GNU required")
    (folder / "build.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    with (folder / "tests.log").open("wb") as stream:
        subprocess.run(command, cwd=ROOT, check=True, stdout=stream, stderr=subprocess.STDOUT,
                       env=dict(os.environ, VOLCANICA_PILOT_INVENTORY="1"))
    require(meta["source_sha256"] == source_digest(), "Sources changed during the run")
    log = (folder / "tests.log").read_text(encoding="utf-8")
    records = collect(log)
    view = function_view(log, records)
    (folder / "functions.json").write_text(json.dumps(view, indent=2), encoding="utf-8")
    (folder / "functions.md").write_text(function_markdown(view), encoding="utf-8")
    stats = summarize(records)
    evidence = {"build": meta, "metrics": stats, "results": list(records.values())}
    (folder / "evidence.json").write_text(json.dumps(evidence, indent=2), encoding="utf-8")
    report = markdown(records, stats)
    (folder / "report.md").write_text(report, encoding="utf-8")
    print(report)


if __name__ == "__main__":
    main()
