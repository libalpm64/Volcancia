//! Compare selected leaf functions in one link per route. The observer
//! samples RFLAGS in the caller immediately after the verified direct call.
use super::*;
use std::{
    collections::BTreeMap,
    time::{Duration, Instant},
};
use volcanica::{
    cfg::EdgeKind,
    codegen::structural::{self, Image},
    sha256,
};

#[path = "../native/flags.rs"]
mod flags;

// Pin the mixed assignment independently of SSA eligibility. This
// keeps the previous 51/12 mixed executable as a regression control.
fn manifest() -> impl Iterator<Item = (&'static str, Option<&'static str>)> {
    include_str!("../native/pilot.txt").lines().map(|line| {
        let mut fields = line.splitn(2, '|');
        (fields.next().unwrap(), fields.next())
    })
}

fn names() -> impl Iterator<Item = &'static str> {
    manifest().map(|(name, _)| name)
}

const HELD: usize = 64;
type Pair = (u64, u64);

fn inputs() -> Vec<Pair> {
    let mut v = vec![
        (0, 0),
        (1, 1),
        (u64::MAX, 1),
        (0, u64::MAX),
        (0x7f, 1),
        (0x80, 7),
        (0xff, 8),
        (0x100, 9),
        (0x7fff, 15),
        (0x8000, 16),
        (0xffff, 17),
        (0x8000_0000, 31),
        (0xffff_ffff, 32),
        (1 << 63, 63),
        (i64::MAX as u64, 64),
        (u64::MAX, u64::MAX),
    ];
    // The second partition is fixed independently of any compiler result.
    let mut seed = 0x5f31_920b_16ef_043du64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    v.extend((0..HELD).map(|_| (next(), next())));
    assert_eq!(
        v.iter().collect::<std::collections::BTreeSet<_>>().len(),
        v.len()
    );
    v
}

fn mask(name: &str, b: u64) -> u64 {
    flags::FLAGS
        .into_iter()
        .filter(|(f, _)| flags::defined_flag(name, b, *f))
        .fold(0, |bits, (_, bit)| bits | 1 << bit)
}

fn interpret(a: &Analyzer<'_>, name: &str, args: &[Pair]) -> Vec<Sample> {
    use ir::{Location::*, Type};
    let graph = a.at(entry(a, name)).unwrap();
    let source = ir::lift_independent(&graph).unwrap();
    source.verify().unwrap();
    assert!(source.frontier_counts().is_empty() && source.finding_counts().is_empty());
    let optimized = source.optimize().unwrap().0;
    optimized.verify().unwrap();
    let mut memory = ir::Snapshot::default();
    memory.scratch(0x2000, 24).unwrap();
    memory.insert_writable(0x2020, &[0xa5; 32]).unwrap();
    args.iter()
        .map(|&(x, y)| {
            let inputs =
                BTreeMap::from([(Rcx, x), (Rdx, y), (Df, 0), (Rsp, 0x2018), (Rbp, 0x3010)]);
            let (state, _) = source
                .run_checked(&optimized, &inputs, &memory, 1000)
                .unwrap_or_else(|e| panic!("{name} {x:x} {y:x}: {e:#}"));
            assert!(
                state.return_rva.is_some() && state.frontier.is_none() && state.finding.is_none()
            );
            let mut bits = 0;
            for (flag, bit) in flags::FLAGS {
                let val = state.outputs[&flag].concrete(Type::I1);
                assert_eq!(
                    val.is_some(),
                    flags::defined_flag(name, y, flag),
                    "{name} {y:x} {flag}"
                );
                bits |= val.unwrap_or_default() << bit;
            }
            let mut home = [0xa5; 32];
            for (offset, byte) in home.iter_mut().enumerate() {
                if let Some(value) = state.written.get(&(0x2020 + offset as u64)) {
                    *byte = value.concrete(Type::I8).unwrap() as u8;
                }
            }
            Sample {
                rax: state.outputs[&Rax].concrete(Type::I64).unwrap(),
                flags: bits,
                home,
            }
        })
        .collect()
}

enum Target {
    Native,
    Structural(Box<structural::Fragment>),
    Ssa(Box<Independent>),
}

fn link(dir: &Path, targets: &[Target], section: Option<u32>) -> Vec<u8> {
    let mut cases = String::new();
    let mut seed = String::from(".set pilot_home,1\n.section .drectve\n");
    let mut copies = String::new();
    for (name, target) in names().zip(targets) {
        writeln!(cases, "CASE({name}, 1)").unwrap();
        writeln!(seed, ".ascii \" -export:observe_{name}\"").unwrap();
        if matches!(target, Target::Native) {
            continue;
        }
        writeln!(seed, ".set redirect_{name},1").unwrap();
        writeln!(copies, ".section .verify,\"xr\"\n.p2align 4").unwrap();
        let label = format!("copy_{name}");
        match target {
            Target::Structural(f) => {
                fs::write(dir.join(format!("{name}.bin")), &f.bytes).unwrap();
                fs::write(dir.join(format!("{name}.row")), f.pdata().unwrap()).unwrap();
                writeln!(copies, ".globl {label}\n{label}:\n.incbin \"{name}.bin\"\n.section .pdata,\"dr\"\n.incbin \"{name}.row\"").unwrap();
            }
            Target::Ssa(body) => emit_with_symbols(&label, body, &[], &mut copies),
            _ => unreachable!(),
        }
    }
    seed.push_str(include_str!("../native/integer.S"));
    fs::write(dir.join("seed.s"), seed).unwrap();
    fs::write(dir.join("copies.s"), copies).unwrap();
    fs::write(dir.join("cases.inc"), cases).unwrap();
    let mut args = vec![
        "-O2",
        "-Wall",
        "-Werror",
        "pilot.c",
        "seed.s",
        "-Wl,--image-base,0x140000000,--no-insert-timestamp",
    ];
    let place;
    if let Some(start) = section {
        place = format!(
            "-Wl,--section-start,.verify={:#x}",
            0x140000000u64 + u64::from(start)
        );
        args.extend(["copies.s", &place]);
    }
    args.extend(["-o", "pilot.exe"]);
    gcc(dir, &args);
    fs::read(dir.join("pilot.exe")).unwrap()
}

// Reject a redirected wrapper still calling its original, and check both
// machine bytes and runtime metadata before starting any generated code.
fn check_links(image: &[u8], targets: &[Target], section: Option<u32>) -> Vec<Option<u32>> {
    let a = Analyzer::new(image).unwrap();
    let mut next = section.unwrap_or_default();
    names()
        .zip(targets)
        .map(|(name, target)| {
            let wrapper = a.at(entry(&a, &format!("observe_{name}"))).unwrap();
            let calls: Vec<_> = wrapper
                .edges()
                .filter(|e| e.kind == EdgeKind::Call)
                .map(|e| e.target_rva)
                .collect();
            let src = entry(&a, name);
            let dest = if section.is_some() { next } else { src };
            assert_eq!(calls, [Some(i64::from(dest))], "{name}");
            let row = a.map().lookup(dest).unwrap();
            assert_eq!(row.range.begin_rva, dest);
            let bytes = a.code_bytes(dest, row.range.end_rva).unwrap();
            match target {
                Target::Structural(f) => {
                    assert_eq!(row.range, f.runtime.unwrap());
                    assert_eq!(bytes, f.bytes);
                }
                Target::Ssa(body) => {
                    body.frame
                        .check_unwind(row.unwind.as_ref().unwrap())
                        .unwrap();
                    assert_eq!(bytes, body.fragment.bytes);
                }
                Target::Native => return Some(src),
            }
            assert_ne!(src, dest);
            next = row.range.end_rva.next_multiple_of(16);
            Some(dest)
        })
        .collect()
}

fn observe(dir: &Path, targets: &[Target], count: usize) -> Vec<Vec<Sample>> {
    let mut child = Command::new(dir.join("pilot.exe"))
        .current_dir(dir)
        .spawn()
        .unwrap();
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert!(status.success(), "{status}");
            break;
        }
        if start.elapsed() > Duration::from_secs(10) {
            let _ = child.kill();
            let _ = child.wait();
            panic!("native integer pilot timed out");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let file = dir.join("observed.bin");
    assert_eq!(
        fs::metadata(&file).unwrap().len() as usize,
        count * targets.len() * 56
    );
    let data = fs::read(&file).unwrap();
    fs::remove_file(file).unwrap();
    let (words, tail) = data.as_chunks::<8>();
    assert!(tail.is_empty());
    let mut words = words.iter().map(|b| u64::from_le_bytes(*b));
    let mut out = vec![vec![]; targets.len()];
    for _ in 0..count {
        for (i, _) in targets.iter().enumerate() {
            assert_eq!(words.next(), Some(i as u64));
            let rax = words.next().unwrap();
            let flags = words.next().unwrap();
            let mut home = [0; 32];
            for slot in home.chunks_exact_mut(8) {
                slot.copy_from_slice(&words.next().unwrap().to_le_bytes());
            }
            out[i].push(Sample { rax, flags, home });
        }
    }
    assert!(words.next().is_none());
    out
}

#[derive(Debug, Clone, Copy, Default)]
struct Sample {
    rax: u64,
    flags: u64,
    home: [u8; 32],
}

impl Sample {
    fn difference(&self, other: &Self, mask: u64) -> Option<String> {
        if self.rax != other.rax {
            return Some(format!("RAX {:#x} != {:#x}", self.rax, other.rax));
        }
        let changed = (self.flags ^ other.flags) & mask;
        if changed != 0 {
            return Some(format!("RFLAGS changed bits {changed:#x}"));
        }
        self.home
            .iter()
            .zip(other.home)
            .position(|(&a, b)| a != b)
            .map(|i| format!("home byte {i}: {:#x} != {:#x}", self.home[i], other.home[i]))
    }
}

#[test]
fn execution_pilot_integer_controls() {
    let sample = Sample::default();
    let mask_full = mask("sum64", 1);
    let wrong_result = Sample { rax: 1, ..sample };
    let wrong_carry = Sample { flags: 1, ..sample };
    let mut wrong_slot = sample;
    wrong_slot.home[31] = 1;
    assert!(
        sample
            .difference(&wrong_result, mask_full)
            .unwrap()
            .contains("RAX")
    );
    assert!(
        sample
            .difference(&wrong_slot, mask_full)
            .unwrap()
            .contains("byte 31")
    );
    assert!(
        sample
            .difference(&wrong_carry, mask_full)
            .unwrap()
            .contains("RFLAGS")
    );
    assert!(sample.difference(&wrong_carry, mask("shl8", 8)).is_none());
    assert!(sample.difference(&wrong_carry, mask("shl8", 0)).is_some());
}

#[test]
fn execution_pilot_integers() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let args = inputs();
    let stream: Vec<_> = args
        .iter()
        .flat_map(|&(x, y)| [x, y])
        .flat_map(u64::to_le_bytes)
        .collect();
    fs::write(dir.join("inputs.bin"), &stream).unwrap();
    fs::write(dir.join("pilot.c"), include_str!("../native/pilot.c")).unwrap();
    let native: Vec<_> = names().map(|_| Target::Native).collect();
    let original = link(dir, &native, None);
    let a = Analyzer::new(&original).unwrap();
    let image = Image::new(&a).unwrap();
    let section = a.map().headers.image_size;
    let sources = check_links(&original, &native, None);
    let expected = observe(dir, &native, args.len());
    let hash = sha256(&original);
    functions::inventory(
        &original,
        &names()
            .map(|name| (name, entry(&a, name)))
            .collect::<Vec<_>>(),
    );
    let input_hash = sha256(&stream);

    let report = |i: usize,
                  route: &str,
                  dest: Option<u32>,
                  output: Option<&str>,
                  target: &Target,
                  observations: &[Sample]| {
        let name = names().nth(i).unwrap();
        let generated = matches!(route, "structural" | "ssa" | "mixed");
        let mut checks = 0;
        let mut outcomes = Vec::new();
        assert_eq!(observations.len(), args.len());
        for (j, (&(x, y), &seen)) in args.iter().zip(observations).enumerate() {
            let reference = expected[i][j];
            if let Some(reason) = reference.difference(&seen, mask(name, y)) {
                panic!(
                    "{route} {name} input {j} ({x:#x}, {y:#x}): {reason}, expected {reference:x?} got {seen:x?}"
                );
            }
            checks += mask(name, y).count_ones();
            outcomes.extend(seen.rax.to_le_bytes());
            outcomes.extend((seen.flags & mask(name, y)).to_le_bytes());
            outcomes.extend(seen.home);
        }
        let conditional = match target {
            Target::Ssa(body) => Some(body.memory_equivalence.is_some()),
            Target::Structural(_) => Some(false),
            _ => None,
        };
        let backend = match target {
            Target::Structural(_) => Some("structural"),
            Target::Ssa(_) => Some("ssa"),
            _ => None,
        };
        let detail = serde_json::json!({"backend":backend,"input_sha256":input_hash, "rva":dest, "defined_flags":checks,"home_bytes":observations.len()*32,
                    "observation_sha256":sha256(&outcomes),
                    "retained":if let Target::Structural(f)=target {Some(f.retained)}else{None}});
        let row = serde_json::json!({
            "case":name,"route":route,"image_sha256":hash,"output_sha256":output,
            "discovered":true,"emitted":generated.then_some(true),"linked":generated.then_some(true),
            "executed":true,"matched":(route!="native").then_some(observations.len()),
            "total":observations.len(),"held_out":HELD,
            "paths":["return"],"conditional":conditional,"detail":detail
        });
        println!("VOLCANICA_PILOT {row}");
    };
    for (i, name) in names().enumerate() {
        report(
            i,
            "native",
            sources[i],
            Some(&hash),
            &native[i],
            &expected[i],
        );
        report(
            i,
            "ir",
            sources[i],
            None,
            &native[i],
            &interpret(&a, name, &args),
        );
    }
    let run_batch = |route: &str, targets: &[Target]| {
        let linked = link(dir, targets, Some(section));
        let output = sha256(&linked);
        let destinations = check_links(&linked, targets, Some(section));
        let actual = observe(dir, targets, args.len());
        for (i, t) in targets.iter().enumerate() {
            report(
                i,
                route,
                destinations[i],
                Some(output.as_str()),
                t,
                &actual[i],
            );
        }
    };
    let relocate = |name: &str, next: &mut u32| {
        let fragment = image
            .lift(entry(&a, name))
            .and_then(|s| s.relocate(*next))
            .unwrap_or_else(|e| panic!("{name}: {e:#}"));
        *next = fragment.end_rva.next_multiple_of(16);
        Target::Structural(Box::new(fragment))
    };
    let mut next = section;
    let structural: Vec<_> = names().map(|name| relocate(name, &mut next)).collect();
    run_batch("structural", &structural);

    let mut targets: Vec<_> = names()
        .map(|name| {
            let body = compile_independent(&a, entry(&a, name), 2)
                .unwrap_or_else(|e| panic!("new SSA stop in {name}: {e:#}"));
            body.source.verify().unwrap();
            body.generated.verify().unwrap();
            assert!(
                body.fragment
                    .fixups
                    .iter()
                    .all(|f| matches!(f.target, Reference::Local { .. }))
            );
            assert!(body.memory_equivalence.is_none(), "new condition in {name}");
            Target::Ssa(Box::new(body))
        })
        .collect();
    run_batch("ssa", &targets);

    next = section;
    for ((name, backend), t) in manifest().zip(&mut targets) {
        match backend {
            Some("structural") => *t = relocate(name, &mut next),
            None => {
                let Target::Ssa(body) = t else { unreachable!() };
                next = (next + body.fragment.bytes.len() as u32).next_multiple_of(16);
            }
            other => panic!("unknown mixed backend {other:?}"),
        }
    }
    run_batch("mixed", &targets);
}

// These malformed variants are only inspected, never invoked. The
// positive cases use the same ABI as the linked integer batch.
#[test]
fn execution_pilot_requires_stack_and_dividend_proofs() {
    let temp = tempfile::tempdir().unwrap();
    let mut asm = String::from(".text\n");
    for (name, body) in [
        ("bad_byte", "xor %edx,%edx\ndivb %cl"),
        ("bad_word", "cbw\nidivw %cx"),
        ("stale_high", "cwd\nmovb %cl,%dh\nidivw %cx"),
        ("twice", "movzbl %al,%eax\ndivb %cl\ndivb %cl"),
        ("rotate_save", "rclq %cl,%rbx"),
        ("atomic_pc", "lock xaddq %rax,(%rsp)"),
        ("atomic_unset", "lock cmpxchgl %r10d,8(%rsp)"),
        ("atomic_short", "movl %ecx,8(%rsp)\nlock xaddq %rax,8(%rsp)"),
        ("atomic_save", "movq %rcx,8(%rsp)\nlock xaddq %rbx,8(%rsp)"),
        (
            "bits_missing",
            "movq %rax,16(%rsp)\nandl $127,%edx\nsubq $64,%rdx\nbtcq %rdx,16(%rsp)",
        ),
        (
            "bits_pc",
            "movq %rax,8(%rsp)\nandl $127,%edx\nsubq $64,%rdx\nbtcq %rdx,8(%rsp)",
        ),
        (
            "bits_alias",
            "andl $127,%ecx\nsubq $64,%rdx\nbtcq %rdx,16(%rsp)",
        ),
        (
            "bits_unsigned",
            "andl $127,%edx\nsubl $64,%edx\nbtcq %rdx,16(%rsp)",
        ),
        (
            "bits_unbounded",
            "andl $-1,%edx\nsubq $64,%rdx\nbtcq %rdx,16(%rsp)",
        ),
        (
            "bits_ok",
            "movq %rcx,16(%rsp)\nmovq %rcx,24(%rsp)\nandl $127,%r8d\nsubq $64,%r8\nbtsq %r8,24(%rsp)",
        ),
    ] {
        writeln!(
            asm,
            ".globl {name}\n.seh_proc {name}\n{name}:\n.seh_endprologue\n{body}\nret\n.seh_endproc"
        )
        .unwrap();
    }
    for (name, disp) in [("valid_frame", 16), ("short_frame", 8), ("past_frame", 24)] {
        writeln!(
            asm,
            ".globl {name}\n.seh_proc {name}\n{name}:
push %rbp
.seh_pushreg rbp
sub $32,%rsp
.seh_stackalloc 32
lea 16(%rsp),%rbp
.seh_setframe rbp,16
.seh_endprologue
mov %rcx,%rax
lea {disp}(%rbp),%rsp
pop %rbp
ret
.seh_endproc"
        )
        .unwrap();
    }
    fs::write(temp.path().join("proofs.s"), asm).unwrap();
    let bytes = assembly_image(temp.path(), "proofs");
    let a = Analyzer::new(&bytes).unwrap();
    let compile = |name| compile_independent(&a, entry(&a, name), 4);
    for name in ["bad_byte", "bad_word", "stale_high", "twice"] {
        let error = compile(name).unwrap_err();
        assert!(
            format!("{error:#}").contains("unproven high half"),
            "{name}: {error:#}"
        );
    }
    for name in ["short_frame", "past_frame"] {
        let error = compile(name).unwrap_err();
        assert!(
            format!("{error:#}").contains("incorrect frame release"),
            "{name}: {error:#}"
        );
    }
    for name in [
        "rotate_save",
        "atomic_pc",
        "atomic_unset",
        "atomic_short",
        "atomic_save",
        "bits_missing",
        "bits_pc",
        "bits_alias",
        "bits_unsigned",
        "bits_unbounded",
    ] {
        assert!(compile(name).is_err(), "accepted {name}");
    }
    let bits = compile("bits_ok").unwrap();
    let access = bits.stack_accesses.last().unwrap();
    assert_eq!((access.entry_offset, access.bytes), (16, 16));
    assert!(access.read && access.write && bits.memory_equivalence.is_none());
    let frame = compile("valid_frame").unwrap();
    assert_eq!(frame.frame.frame_pointer, Some(-24));
    assert_eq!(frame.frame.allocation, 32);
}
