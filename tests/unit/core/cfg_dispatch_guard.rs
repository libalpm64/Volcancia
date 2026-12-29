use super::*;
use crate::cfg::Analyzer;

#[path = "split_fixture.rs"]
mod fixture;
use fixture::{CODE, PDATA, SECTION, image};

const HANDLER: usize = CODE + 0x80;
const RECORD: usize = PDATA + 0x80;

fn sample(inline: bool, split: bool) -> Vec<u8> {
    let mut file = image();
    file[PDATA + 8..PDATA + 12].copy_from_slice(&0x2080u32.to_le_bytes());
    for (i, word) in [
        9u32,
        0x1080,
        0x1002,
        if split { 0x1006 } else { 0x100c },
        0x100c,
    ]
    .into_iter()
    .enumerate()
    {
        let at = RECORD + i * 4;
        file[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    // Handler prefix followed by equivalent handler-data or RIP-relative bounds.
    let mut code = vec![
        0x56, 0x57, 0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x9c, 0x48, 0x83,
        0xec, 0x40, 0x49, 0x8b, 0x40, 0x78, 0x49, 0x8b, 0x98, 0xf8, 0, 0, 0,
    ];
    if !inline {
        code.extend([0x49, 0x8b, 0x71, 8, 0x4d, 0x8b, 0x59, 0x38]);
    }
    for i in 0..=if split { 2 } else { 1 } {
        let middle = split && i == 1;
        if inline {
            code.extend([0x4c, 0x8d, 0x15]);
            let bound = if i == 0 {
                0x1002
            } else if middle {
                0x1006
            } else {
                0x100c
            };
            code.extend((bound - 0x1080 - code.len() as i32 - 4).to_le_bytes());
        } else {
            match i {
                0 => code.extend([0x45, 0x8b, 0x13]),
                _ => code.extend([0x45, 0x8b, 0x53, 4 * i]),
            }
            code.extend([0x4e, 0x8d, 0x14, 0x16]);
        }
        code.extend([0x4c, 0x39, 0xd3]);
        if i == 0 {
            code.extend([0x0f, 0x82]);
            code.extend((0x78 - code.len() as i32 - 4).to_le_bytes());
        } else {
            code.push(if middle { 0x72 } else { 0x73 });
            code.push(if middle { 0x70 } else { 0x78 } - code.len() as u8 - 1);
        }
    }
    file[HANDLER..HANDLER + code.len()].copy_from_slice(&code);
    file
}

fn read(file: &[u8]) -> Option<DispatchGuard> {
    HandlerIndex::new(&Analyzer::new(file).ok()?).dispatch_guard(0x1000)
}

#[test]
fn dispatch_bounds_are_diagnostic_only() {
    for inline in [true, false] {
        for split in [true, false] {
            let file = sample(inline, split);
            let a = Analyzer::new(&file).unwrap();
            let index = HandlerIndex::new(&a);
            assert_eq!(
                index.dispatch_guard(0x1000),
                Some(DispatchGuard {
                    owner_rva: 0x1000,
                    handler_rva: 0x1080,
                    data_rva: (!inline).then_some(0x2088),
                    begin_rva: 0x1002,
                    begin_exclusive: false,
                    split_rva: split.then_some(0x1006),
                    end_rva: 0x100c,
                })
            );
            assert!(index.dispatch_guard(0x1002).is_none());
            let g = a.at(0x1000).unwrap();
            assert_eq!(
                index.table(&g).unwrap_err().to_string(),
                "unsupported handler flags"
            );
        }
    }
}

#[test]
fn distinguish_exclusive_bounds_and_extra_reads() {
    let mut file = sample(false, false);
    file[HANDLER + 47] = 0x86; // JBE rel32
    assert!(read(&file).unwrap().begin_exclusive);
    file[HANDLER + 47] = 0x82;
    // Insert MOV ECX,[R11+8] before the second LEA and adjust its JAE.
    file.copy_within(HANDLER + 56..HANDLER + 65, HANDLER + 60);
    file[HANDLER + 56..HANDLER + 60].copy_from_slice(&[0x41, 0x8b, 0x4b, 8]);
    file[HANDLER + 68] -= 4;
    let guard = read(&file).unwrap();
    assert_eq!(guard.end_rva, 0x100c);
    assert_eq!(guard.split_rva, None);
    // The extra load cannot draw from the next UNWIND_INFO.
    file[PDATA + 20..PDATA + 24].copy_from_slice(&0x2090u32.to_le_bytes());
    assert!(read(&file).is_none());
}

#[test]
fn reject_inconsistent_dispatch_metadata_and_code() {
    let file = sample(false, true);
    for (at, value) in [
        (RECORD, 0x19),       // termination flag
        (RECORD + 4, 0x1000), // handler in a runtime row
        (RECORD + 8, 0xfff),
        (RECORD + 12, 0x1002),
        (RECORD + 12, 0x100c),
        (RECORD + 16, 0x100d),
        (PDATA + 20, 0x2090), // another record overlaps the final limit
        (SECTION + 36, 0xe0000020),
        (SECTION + 76, 0xc0000040), // writable sections
    ] {
        let mut bad = file.clone();
        bad[at..at + 4].copy_from_slice(&u32::to_le_bytes(value));
        assert!(read(&bad).is_none(), "{at:#x} {value:#x}");
    }
    // Mutate the context slot, image base, metadata slot, CMP, and both outer branches.
    for i in [24, 31, 35, 45, 47, 48, 76, 77] {
        let mut bad = file.clone();
        bad[HANDLER + i] ^= 1;
        assert!(read(&bad).is_none(), "{i}");
    }
    let mut bad = sample(true, false);
    bad[HANDLER + 31..HANDLER + 35].copy_from_slice(&i32::MIN.to_le_bytes());
    assert!(read(&bad).is_none());
}
