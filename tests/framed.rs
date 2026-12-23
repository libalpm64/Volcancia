//! Link only this source-owned GCC fixture. No external inputs or PE edits.
#![cfg(all(target_os = "windows", target_arch = "x86_64", target_env = "gnu"))]
use std::{collections::BTreeMap, fmt::Write, fs, path::Path, process::Command};
use volcanica::{
    cfg::Analyzer,
    codegen::{Reference, framed},
    ir,
    unwind::Operation,
    x64::{Flow, register_name},
};

const FUNCTIONS: [&str; 18] = [
    "sum6",
    "scratch",
    "large_frame",
    "accumulate",
    "invoice",
    "batch",
    "frame_base",
    "padded_arm",
    "update_words",
    "forward_words",
    "fill_words",
    "copy_words",
    "relay_words",
    "variable_words",
    "dynamic_words",
    "offset_small",
    "offset_large",
    "signed128",
];

fn run(dir: &Path, program: &Path, args: &[&str]) {
    let output = Command::new(program)
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{program:?} {args:?}: {} {} {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    print!("{}", String::from_utf8_lossy(&output.stdout));
}

fn names(a: &Analyzer<'_>) -> BTreeMap<u32, &'static str> {
    FUNCTIONS
        .into_iter()
        .map(|name| {
            let at = *a
                .map()
                .exports
                .iter()
                .find(|(_, v)| v.iter().any(|n| n == name))
                .unwrap()
                .0;
            (at, name)
        })
        .collect()
}

fn build(dir: &Path) {
    fs::write(
        dir.join("offset_frames.s"),
        include_str!("native/offset_frames.s"),
    )
    .unwrap();
    fs::write(dir.join("framed.c"), include_str!("native/framed.c")).unwrap();
    run(
        dir,
        Path::new("gcc"),
        &[
            "-O2",
            "-shared",
            "-fno-optimize-sibling-calls",
            "-fno-builtin-memset",
            "-fno-builtin-memcpy",
            "-fno-align-jumps",
            "-fno-align-loops",
            "-fno-align-labels",
            "framed.c",
            "offset_frames.s",
            "-Wl,--out-implib,framed.a",
            "-o",
            "framed.dll",
        ],
    );
}

fn assembly(name: &str, body: &framed::Body, symbols: &BTreeMap<u32, &str>, asm: &mut String) {
    writeln!(asm, ".globl {name}\n.seh_proc {name}\n{name}:").unwrap();
    let f = &body.fragment;
    let mut ops = body.frame.prologue.iter().peekable();
    if ops.peek().is_none() {
        writeln!(asm, ".seh_endprologue").unwrap();
    }
    for item in &f.instructions {
        let end = item.offset + u32::from(item.decoded.len);
        if item.decoded.flow == Flow::Call {
            let fix = f
                .fixups
                .iter()
                .find(|fix| fix.relative_to_end == end)
                .unwrap();
            let Reference::Image { rva } = fix.target else {
                panic!("expected a direct call")
            };
            assert_eq!((fix.bits, fix.offset), (32, item.offset + 1));
            let target = match symbols.get(&(rva as u32)) {
                Some(name) => *name,
                None => match body
                    .memory_calls
                    .values()
                    .find(|c| c.import.thunk_rva == rva as u32)
                    .unwrap()
                    .import
                    .routine
                {
                    ir::MemoryRoutine::Memset => "memset",
                    ir::MemoryRoutine::Memcpy => "memcpy",
                },
            };
            writeln!(asm, "call {target}").unwrap();
        } else {
            for byte in &f.bytes[item.offset as usize..end as usize] {
                writeln!(asm, ".byte {byte}").unwrap();
            }
        }
        if ops.peek().is_some_and(|op| u32::from(op.end_offset) == end) {
            match ops.next().unwrap().op {
                Operation::Push { register } => {
                    writeln!(asm, ".seh_pushreg {}", register_name(register).unwrap())
                }
                Operation::SetFrame => {
                    writeln!(asm, ".seh_setframe rbp,{}", body.frame.frame_offset)
                }
                Operation::Allocate { bytes } => writeln!(asm, ".seh_stackalloc {bytes}"),
                _ => panic!("unexpected unwind shape"),
            }
            .unwrap();
            if ops.peek().is_none() {
                writeln!(asm, ".seh_endprologue").unwrap();
            }
        }
    }
    assert!(ops.next().is_none());
    writeln!(asm, ".seh_endproc").unwrap();
}

fn replay(a: &Analyzer<'_>, bodies: &BTreeMap<u32, framed::Body>) {
    use ir::Location::*;
    let mut total = 0;
    for &at in bodies.keys() {
        let (source, generated) = framed::replay_pair(a, bodies, at).unwrap();
        let mut memory = ir::Snapshot::default();
        memory.scratch(0x3000, 0x808).unwrap();
        memory.scratch(0x3810, 32).unwrap();
        memory.insert_writable(0x3830, &[0x57; 16]).unwrap();
        memory.insert_writable(0x8000, &[0x25; 256]).unwrap();
        let src: Vec<u8> = (0..=255).rev().collect();
        memory.insert_writable(0x9000, &src).unwrap();
        for trial in 0..64 {
            let mut inputs = BTreeMap::new();
            for (i, r) in ir::Location::GPRS.into_iter().enumerate() {
                inputs.insert(
                    r,
                    (i as u64 + 1)
                        .wrapping_mul(0x8123456789abcdef)
                        .wrapping_add(trial),
                );
            }
            for flag in ir::Location::FLAGS {
                inputs.insert(flag, 0);
            }
            inputs.insert(Rsp, 0x3808);
            inputs.insert(Rcx, trial);
            if !bodies[&at].buffers.is_empty() {
                inputs.insert(Rcx, 0x8000);
                inputs.insert(
                    Rdx,
                    if !bodies[&at].disjoint_buffers && trial % 2 == 0 {
                        0x8000
                    } else {
                        0x9000
                    },
                );
            }
            inputs.insert(ImageBase, a.map().headers.preferred_base);
            let body = &bodies[&at];
            let variable = !body.length_limits.is_empty();
            if variable {
                assert_eq!(body.length_limits.get(&2), Some(&256));
                if !body.disjoint_buffers {
                    inputs.insert(Rdx, trial + 0x1b0);
                }
                inputs.insert(R8, 257);
                assert!(body.check_arguments(&inputs).is_err());
                inputs.insert(
                    R8,
                    match trial {
                        0 => 0,
                        1 => 1,
                        2 => 255,
                        3 => 256,
                        _ => trial * 3,
                    },
                );
                if body.disjoint_buffers {
                    inputs.insert(Rdx, 0x8001);
                    assert!(body.check_arguments(&inputs).is_err());
                    inputs.insert(Rdx, 0x9000);
                }
            }
            body.check_arguments(&inputs).unwrap();
            let (result, _) = source
                .run_checked(&generated, &inputs, &memory, 100000)
                .unwrap();
            assert!(result.return_rva.is_some());
            if variable {
                assert_eq!(result.outputs[&Rax].concrete(ir::Type::I64), Some(0x8000));
                let dst = result.written.range(0x8000..0x8100);
                assert_eq!(dst.clone().count() as u64, inputs[&R8]);
                for (k, (&address, bits)) in dst.enumerate() {
                    assert_eq!(address, 0x8000 + k as u64);
                    let value = if body.disjoint_buffers {
                        src[k]
                    } else {
                        inputs[&Rdx] as u8
                    };
                    assert_eq!(bits.concrete(ir::Type::I8), Some(u64::from(value)));
                }
                assert!(result.written.range(0x9000..0x9100).next().is_none());
            }
            for saved in [Rbx, Rbp, Rsi, Rdi, R12, R13, R14, R15, Rsp] {
                assert_eq!(
                    result.outputs[&saved].concrete(ir::Type::I64),
                    Some(inputs[&saved])
                );
            }
            total += 1;
        }
    }
    println!("{total} matched register, flag and ordered memory replays");
}

#[test]
fn linked_frames_calls_and_loops() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    build(dir);
    let original = fs::read(dir.join("framed.dll")).unwrap();
    let a = Analyzer::new(&original).unwrap();
    let symbols = names(&a);
    let args = symbols.keys().map(|&k| (k, 6)).collect();
    assert!(framed::compile_module(&a, &args).is_err());
    let strict = symbols
        .iter()
        .filter(|(_, name)| !name.ends_with("_words"))
        .map(|(&rva, _)| (rva, 6))
        .collect();
    assert_eq!(framed::compile_module(&a, &strict).unwrap().len(), 11);
    assert!(framed::compile_with_buffers(&a, &args).is_err());
    let mut bodies = framed::compile_with_memory_contracts(&a, &args).unwrap();
    for (negative, reason) in [
        ("computed_words", "unproven import length"),
        ("overlap_words", "overlapping memcpy ranges"),
    ] {
        let rejected = *a
            .map()
            .exports
            .iter()
            .find(|(_, names)| names.iter().any(|n| n == negative))
            .unwrap()
            .0;
        let err = framed::compile_with_memory_contracts(&a, &BTreeMap::from([(rejected, 6)]))
            .unwrap_err();
        assert!(format!("{err:#}").contains(reason), "{err:#}");
    }
    replay(&a, &bodies);
    let mut asm = String::from(".text\n");
    let mut def = String::from("EXPORTS\n");
    for (&at, body) in bodies.iter().rev() {
        let name = symbols[&at];
        println!(
            "{name} {at:#x}: {} bytes, {} saves, {} allocation, {} accesses, {} calls, {} backward edges",
            body.fragment.bytes.len(),
            body.frame.saved.len(),
            body.frame.allocation,
            body.accesses.len(),
            body.fragment.allocation.checked_calls,
            body.backward_edges
        );
        writeln!(def, "{name}").unwrap();
        assembly(name, body, &symbols, &mut asm);
    }
    let lookup = |name| *symbols.iter().find(|(_, n)| **n == name).unwrap().0;
    assert_eq!(
        bodies[&lookup("batch")].fragment.allocation.checked_calls,
        1
    );
    assert_eq!(
        bodies[&lookup("invoice")].fragment.allocation.checked_calls,
        2
    );
    assert!(bodies[&lookup("batch")].backward_edges > 0);
    assert!(bodies[&lookup("accumulate")].backward_edges > 0);
    assert!(bodies[&lookup("frame_base")].frame.frame_pointer.is_some());
    for (name, offset, base, local) in [
        ("offset_small", 64, -24, -72),
        ("offset_large", 240, -24, -184),
        ("signed128", 0, -8, -16),
    ] {
        let at = lookup(name);
        let body = &bodies[&at];
        assert_eq!(body.frame.frame_offset, offset);
        assert_eq!(body.frame.frame_pointer, Some(base));
        assert_eq!(body.unwind_bytes[3], offset | 5);
        let independent = framed::compile_independent(&a, at, 6).unwrap();
        assert_eq!(independent.unwind_bytes, body.unwind_bytes);
        assert_eq!(independent.stack_accesses, body.accesses);
        assert!(body.accesses.iter().any(|a| a.entry_offset == 40 && a.read));
        assert!(
            body.accesses
                .iter()
                .any(|a| a.entry_offset == local && a.write)
        );
        assert!(
            body.accesses
                .iter()
                .any(|a| a.entry_offset == local && a.read)
        );
        if name == "offset_large" {
            assert_eq!(independent.calls[0].rsp_delta, -264);
        }
    }
    // Alter only the offset nibble of the large frame's unwind record.
    // The prologue still sets RBP with the original displacement.
    let entry = lookup("offset_large");
    let xdata = a.map().lookup(entry).unwrap().range.unwind_rva;
    let section = a.map().headers.section(xdata).unwrap();
    let mut wrong = original.clone();
    wrong[(section.file_offset + xdata - section.rva + 3) as usize] ^= 0x10;
    let altered = Analyzer::new(&wrong).unwrap();
    let error = framed::compile_independent(&altered, entry, 6).unwrap_err();
    assert!(
        format!("{error:#}").contains("unwind data does not describe frame"),
        "{error:#}"
    );
    for (name, len, copy) in [
        ("fill_words", 17, false),
        ("copy_words", 19, true),
        ("relay_words", 27, true),
    ] {
        let body = &bodies[&lookup(name)];
        assert_eq!(body.buffers[&0].bytes, len);
        assert!(body.buffers[&0].writable);
        assert_eq!(body.disjoint_buffers, copy);
        if copy {
            assert_eq!(body.buffers[&1].bytes, 19);
            assert!(!body.buffers[&1].writable);
        }
    }
    let padded = lookup("padded_arm");
    assert!(bodies[&padded].alignment_bytes > 0);
    // Change an unreachable alignment byte in a private in-memory copy.
    // The CFG still skips it, but the generator must reject the range.
    let gap = a.at(padded).unwrap().unvisited[0].begin_rva;
    let section = a.map().headers.section(gap).unwrap();
    let mut bad_gap = original.clone();
    bad_gap[(gap - section.rva + section.file_offset) as usize] = 0xcc;
    let modified = Analyzer::new(&bad_gap).unwrap();
    let error = framed::compile_module(&modified, &BTreeMap::from([(padded, 6)])).unwrap_err();
    assert!(error.to_string().contains("non-alignment bytes"));
    for (name, expected) in [
        ("update_words", [(24, true), (16, false)]),
        ("forward_words", [(16, false), (32, true)]),
    ] {
        let buffers = &bodies[&lookup(name)].buffers;
        assert_eq!(buffers.len(), 2);
        for (arg, pair) in expected.into_iter().enumerate() {
            let b = &buffers[&(arg as u8)];
            assert_eq!((b.bytes, b.writable), pair);
        }
    }
    let mut bad = strict.clone();
    bad.remove(&lookup("sum6"));
    assert!(framed::compile_module(&a, &bad).is_err());
    bad = strict.clone();
    bad.insert(lookup("sum6"), 5);
    assert!(framed::compile_module(&a, &bad).is_err());
    fs::write(dir.join("caller.c"), include_str!("native/framed_caller.c")).unwrap();
    run(
        dir,
        Path::new("gcc"),
        &["-O2", "caller.c", "framed.a", "-o", "caller.exe"],
    );
    let caller = dir.join("caller.exe");
    run(dir, &caller, &[]);
    let expected = fs::read(dir.join("results.bin")).unwrap();
    assert_eq!(expected.len(), FUNCTIONS.len() * 65536 * 8);
    let buffers = fs::read(dir.join("buffers.bin")).unwrap();
    assert_eq!(buffers.len(), 65536 * 5 * 64);
    fs::remove_file(dir.join("buffers.bin")).unwrap();
    fs::remove_file(dir.join("results.bin")).unwrap();
    fs::write(dir.join("module.s"), asm).unwrap();
    fs::write(dir.join("module.def"), def).unwrap();
    fs::rename(dir.join("framed.dll"), dir.join("old.dll")).unwrap();
    run(
        dir,
        Path::new("gcc"),
        &["-shared", "module.s", "module.def", "-o", "framed.dll"],
    );
    let output = fs::read(dir.join("framed.dll")).unwrap();
    let linked = Analyzer::new(&output).unwrap();
    let new_names = names(&linked);
    let mut moved = 0;
    for (&new, &name) in &new_names {
        let old = lookup(name);
        moved += usize::from(old != new);
        let body = &bodies[&old];
        let record = linked.map().lookup(new).unwrap();
        body.frame
            .check_unwind(record.unwind.as_ref().unwrap())
            .unwrap();
        let unwind = record.range.unwind_rva;
        let section = linked.map().headers.section(unwind).unwrap();
        let pos = (unwind - section.rva + section.file_offset) as usize;
        assert_eq!(
            output[pos..pos + body.unwind_bytes.len()],
            body.unwind_bytes,
            "{name} unwind bytes"
        );
        let f = &body.fragment;
        assert_eq!(record.range.end_rva - new, f.bytes.len() as u32);
        let graph = linked.at(new).unwrap();
        assert!(graph.issues.is_empty() && graph.unvisited.is_empty());
        let relift = ir::lift_at(&linked, new).unwrap();
        assert_eq!(
            relift.is_partial(),
            matches!(
                name,
                "fill_words" | "copy_words" | "relay_words" | "dynamic_words" | "variable_words"
            )
        );
        let section = linked.map().headers.section(new).unwrap();
        let base = (section.file_offset + new - section.rva) as usize;
        let mut bytes = f.bytes.clone();
        for fix in &f.fixups {
            if let Reference::Image { rva } = fix.target {
                let dst = if let Some(&callee) = symbols.get(&(rva as u32)) {
                    *new_names.iter().find(|(_, s)| **s == callee).unwrap().0
                } else {
                    let site = new + fix.relative_to_end - 5;
                    let thunk = u32::try_from(
                        graph
                            .edges()
                            .find(|e| {
                                e.from_rva == site && e.kind == volcanica::cfg::EdgeKind::Call
                            })
                            .unwrap()
                            .target_rva
                            .unwrap(),
                    )
                    .unwrap();
                    let actual = framed::memory_import(&linked, thunk).unwrap();
                    let expected = &body
                        .memory_calls
                        .values()
                        .find(|c| c.import.thunk_rva == rva as u32)
                        .unwrap()
                        .import;
                    assert_eq!(actual.symbol, expected.symbol);
                    thunk
                };
                let displacement =
                    i32::try_from(i64::from(dst) - i64::from(new + fix.relative_to_end)).unwrap();
                bytes[fix.offset as usize..fix.offset as usize + 4]
                    .copy_from_slice(&displacement.to_le_bytes());
            }
        }
        assert_eq!(output[base..base + bytes.len()], bytes);
    }
    assert!(moved > 0);
    let key = lookup("invoice");
    let invoice = bodies.get_mut(&key).unwrap();
    invoice.frame.prologue.last_mut().unwrap().end_offset -= 1;
    assert!(
        invoice
            .frame
            .check_unwind(a.map().lookup(key).unwrap().unwind.as_ref().unwrap())
            .is_err()
    );
    invoice.fragment.bytes[0] ^= 1;
    assert!(framed::replay_pair(&a, &bodies, key).is_err());
    run(dir, &caller, &[]);
    let final_bytes = fs::read(dir.join("buffers.bin")).unwrap();
    assert_eq!(final_bytes.len(), buffers.len());
    if let Some(n) = buffers.iter().zip(&final_bytes).position(|(a, b)| a != b) {
        panic!(
            "buffer mismatch in {} case {} byte {}",
            FUNCTIONS[8 + n / 64 % 5],
            n / 320,
            n % 64
        );
    }
    println!("{} native buffer snapshots matched", buffers.len() / 64);
    let result = fs::read(dir.join("results.bin")).unwrap();
    assert_eq!(result.len(), expected.len());
    for (n, (x, y)) in result
        .as_chunks::<8>()
        .0
        .iter()
        .zip(expected.as_chunks::<8>().0)
        .enumerate()
    {
        assert_eq!(
            x,
            y,
            "{} case {}",
            FUNCTIONS[n % FUNCTIONS.len()],
            n / FUNCTIONS.len()
        );
    }
    println!(
        "{} rebuilt, {moved} moved, {} native returns matched",
        FUNCTIONS.len(),
        result.len() / 8
    );
}
