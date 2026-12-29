use super::*;

const OPT: usize = 0x80 + 24;
const TEXT: usize = OPT + 240;
const DATA: usize = TEXT + 40;

fn cookie_image() -> [u8; 0x600] {
    // Two file-backed sections. The owner, wrapper, tail checker and
    // comparison each have a distinct runtime record.
    let mut file = [0u8; 0x600];
    file[..2].copy_from_slice(b"MZ");
    file[0x80..0x84].copy_from_slice(b"PE\0\0");
    for (at, value) in [
        (60, 0x80u32),
        (0x84, 0x0002_8664),
        (0x94, 240),
        (OPT, 0x20b),
        (OPT + 56, 0x3000),
        (OPT + 60, 0x200),
        (OPT + 108, 16),
        (OPT + 112 + 3 * 8, 0x2000),
        (OPT + 116 + 3 * 8, 48),
        (TEXT + 8, 0x200),
        (TEXT + 12, 0x1000),
        (TEXT + 16, 0x200),
        (TEXT + 20, 0x200),
        (TEXT + 36, 0x6000_0020),
        (DATA + 8, 0x200),
        (DATA + 12, 0x2000),
        (DATA + 16, 0x200),
        (DATA + 20, 0x400),
        (DATA + 36, 0x4000_0040),
    ] {
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    for (i, value) in [
        0x1000u32, 0x1018, 0x2040, 0x1040, 0x105d, 0x2060, 0x1080, 0x10e4, 0x2070, 0x1100, 0x111e,
        0x2080,
    ]
    .into_iter()
    .enumerate()
    {
        let at = 0x400 + i * 4;
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    file[0x440..0x454].copy_from_slice(&[
        0x1a, 19, 3, 0, 1, 0x16, 0, 6, 4, 0x42, 0, 0, 0x40, 0x10, 0, 0, 32, 0, 0, 0,
    ]);
    file[0x460..0x46a].copy_from_slice(&[2, 4, 3, 0, 1, 0x16, 0, 6, 4, 0x42]);
    file[0x470..0x47c].copy_from_slice(&[2, 6, 4, 0, 6, 0x16, 0, 6, 6, 0x32, 2, 0x30]);
    file[0x480] = 1;
    file[0x200..0x218].copy_from_slice(&[
        0x48, 0x83, 0xec, 0x28, 0x48, 0x8b, 5, 0xf5, 0x10, 0, 0, 0x48, 0x33, 0xc4, 0x48, 0x89,
        0x44, 0x24, 32, 0x48, 0x83, 0xc4, 0x28, 0xc3,
    ]);
    file[0x240..0x25d].copy_from_slice(&REGISTER_WRAPPER);
    file[0x24f] = 0x2d;
    file[0x280..0x2e4].copy_from_slice(&V2_TAIL_CHECKER);
    file[0x2e0] = 0x1c;
    file[0x300..0x31e].copy_from_slice(&[
        0x48, 0x3b, 0x0d, 0xf9, 0x0f, 0, 0, 0x75, 0x10, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1,
        0xff, 0xff, 0x75, 1, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9, 2, 0, 0, 0,
    ]);
    file[0x320] = 0xcc;
    file
}

fn check(bytes: &[u8]) -> Result<CookieHandler> {
    let a = Analyzer::new(bytes)?;
    let owner = a.map().lookup(0x1000).unwrap().range;
    assert!(a.cookie_handler(owner).is_err());
    a.region_cookie_handler(owner)
}

#[test]
fn v2_cookie_requires_recorded_wrapper_tail_and_comparison() {
    let mut file = cookie_image();
    let proof = check(&file).unwrap();
    assert_eq!(
        (proof.handler_rva, proof.cookie_rva, proof.slot),
        (0x1040, 0x2100, 32)
    );
    for (at, value) in [
        (0x440, 0x19),      // ordinary v1 owner
        (0x450, 40),        // beyond allocation
        (0x450, 33),        // encoded descriptor
        (0x24f, 0x2e),      // call into helper interior
        (0x41c, 0xe3),      // truncated helper extent
        (0x474, 5),         // wrong epilogue size
        (0x280 + 21, 0xf0), // altered descriptor mask
        (0x280 + 72, 0x0a), // altered internal branch
        (0x2e0, 0x1d),      // tail into comparison interior
        (0x308, 0x11),      // changed failure target
        (0x31d, 0x7f),      // failure jump out of image
        (TEXT + 39, 0xe0),  // mutable executable section
        (DATA + 39, 0xc0),  // mutable unwind records
    ] {
        let mut bad = file;
        bad[at] = value;
        assert!(check(&bad).is_err(), "offset {at:#x}");
    }

    // A loader fixup touching the matched code invalidates its proof.
    let directory = OPT + 112 + 5 * 8;
    file[directory..directory + 8].copy_from_slice(&[0, 0x21, 0, 0, 12, 0, 0, 0]);
    file[0x500..0x50c].copy_from_slice(&[0, 0x10, 0, 0, 12, 0, 0, 0, 0x80, 0xa0, 0, 0]);
    assert!(check(&file).is_err());
}

#[test]
fn v2_cookie_checker_rejects_every_non_displacement_mutation() {
    let code = &V2_TAIL_CHECKER;
    let end = code.len();
    assert_eq!(handler_target(0x1000, code, code, end).unwrap(), 0x1064);
    for i in 0..end {
        assert!(handler_target(0x1000, &code[..i], code, end).is_err());
        let mut changed = *code;
        changed[i] ^= 1;
        assert_eq!(
            handler_target(0x1000, &changed, code, end).is_ok(),
            i >= end - 4
        );
    }
    assert!(handler_target(u32::MAX, code, code, end).is_err());
}

#[test]
fn v2_call_checker_proves_comparison_and_failure_records_together() {
    let mut file = cookie_image();
    // Extend the exception directory to include a reporting helper and
    // its external call destination. The owner and cookie are unchanged.
    file[OPT + 116 + 3 * 8] = 72;
    file.copy_within(0x440..0x454, 0x4a0);
    for (offset, value) in [
        (0x408, 0x20a0u32),
        (0x410, 0x105e),
        (0x41c, 0x10e0),
        (0x428, 0x1114),
        (0x430, 0x1120),
        (0x434, 0x1150),
        (0x438, 0x2090),
        (0x43c, 0x1160),
        (0x440, 0x1161),
        (0x444, 0x2098),
    ] {
        file[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    file[0x460..0x46a].copy_from_slice(&V2_CALL_FRAME);
    file[0x470..0x47a].copy_from_slice(&V2_CALL_FRAME);
    file[0x480..0x486].copy_from_slice(&[1, 14, 1, 0, 14, 0x42]);
    file[0x490..0x496].copy_from_slice(&[2, 4, 1, 0, 4, 0x62]);
    file[0x498] = 1;
    file[0x25d] = 0xcc;
    file[0x280..0x2df].copy_from_slice(&CALL_CHECKER);
    file[0x280 + 61..0x280 + 73].copy_from_slice(&FRAME_BYTE_LOAD);
    file[0x280 + 86] = 0x26;
    file[0x2df] = 0xcc;
    file[0x300..0x314].copy_from_slice(&[
        0x48, 0x3b, 0x0d, 0xf9, 0xf, 0, 0, 0x75, 1, 0xc3, 0x48, 0x83, 0xec, 0x28, 0xe8, 0x0d, 0, 0,
        0, 0xcc,
    ]);
    file[0x320..0x350].copy_from_slice(&[
        0x48, 0x83, 0xec, 0x38, 0x48, 0x8b, 0x44, 0x24, 0x38, 0x48, 0x8b, 0xd1, 0x4c, 0x8b, 0x0d,
        0xc5, 0xf, 0, 0, 0xb9, 1, 0, 0, 0, 0x4c, 0x8b, 5, 0xc1, 0xf, 0, 0, 0x48, 0x89, 0x44, 0x24,
        0x28, 0x48, 0x83, 0x64, 0x24, 0x20, 0, 0xe8, 0x11, 0, 0, 0, 0xcc,
    ]);
    file[0x360] = 0xcc;
    let proof = check(&file).unwrap();
    assert_eq!(
        (proof.handler_rva, proof.cookie_rva, proof.slot),
        (0x1040, 0x2100, 32)
    );
    for (at, value) in [
        (0x25d, 0x90),      // wrong wrapper terminator
        (0x476, 1),         // wrong checker epilogue
        (0x280 + 70, 9),    // changed internal branch
        (0x280 + 86, 0x27), // interior comparison call
        (0x2df, 0x90),      // wrong helper terminator
        (0x303, 0xf1),      // comparison refers to a different slot
        (0x308, 2),         // wrong failure branch
        (0x30f, 0x0e),      // reporting helper interior
        (0x32f, 0xc4),      // mismatched adjacent global
        (0x33b, 0xc9),      // mismatched cookie global
        (0x34b, 0x12),      // unrecorded failure destination
        (0x494, 5),         // changed reporting frame
    ] {
        let mut bad = file;
        bad[at] = value;
        assert!(check(&bad).is_err(), "offset {at:#x}");
    }
}

#[test]
fn v2_push_tail_requires_matched_unwind_branch_and_compare() {
    for extend in [true, false] {
        let mut file = cookie_image();
        let mut code = v2_push_template(extend);
        let size = code.len();
        code[size - 4..].copy_from_slice(&(0x80u32 - size as u32).to_le_bytes());
        file[0x280..0x280 + size].copy_from_slice(&code);
        file[0x41c] = 0x80 + size as u8;
        file[0x470..0x47a].copy_from_slice(&[2, 2, 3, 0, 6, 0x16, 0, 6, 2, 0x30]);
        if !extend {
            file[0x428] = 0x1f;
            file[0x480..0x48c].copy_from_slice(&[2, 0, 4, 0, 1, 6, 10, 6, 5, 6, 0, 6]);
            file[0x308] = 0x11;
            file[0x313..0x31f]
                .copy_from_slice(&[2, 0x90, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9, 1, 0, 0, 0]);
            file[0x320..0x328].copy_from_slice(&[0xb9, 2, 0, 0, 0, 0xcd, 0x29, 0xcc]);
        }
        let proof = check(&file).unwrap();
        assert_eq!((proof.cookie_rva, proof.slot), (0x2100, 32));
        for at in [
            0x41c,
            0x474,
            0x479,
            0x280 + 13,
            0x280 + 68,
            0x280 + size - 4,
            0x308,
            0x313,
            0x314,
        ] {
            let mut bad = file;
            bad[at] ^= 1;
            assert!(check(&bad).is_err(), "offset {at:#x}, cdqe={extend}");
        }
        if !extend {
            file[0x320] ^= 1;
            assert!(check(&file).is_err());
        }
    }
}

#[test]
fn native_compare_requires_a_zero_pop_and_matched_report_globals() {
    let mut compare = [
        0x48, 0x3b, 0x0d, 0, 0, 0, 0, 0x75, 0x12, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1, 0xff,
        0xff, 0x75, 3, 0xc2, 0, 0, 0x48, 0xc1, 0xc9, 0x10, 0xe9, 0, 0, 0, 0,
    ];
    compare[3..7].copy_from_slice(&0x1ff9i32.to_le_bytes());
    compare[28..32].copy_from_slice(&0xfe0i32.to_le_bytes());
    let pair = (0x3000, 0x2000);
    assert_eq!(native_compare(0x1000, &compare).unwrap(), pair);
    for i in 0..compare.len() {
        let mut bad = compare;
        bad[i] ^= 1;
        assert_ne!(native_compare(0x1000, &bad).ok(), Some(pair));
        assert!(native_compare(0x1000, &compare[..i]).is_err());
    }
    let mut report = [
        0x48, 0x83, 0xec, 0x38, 0x4c, 0x8b, 0x0d, 0, 0, 0, 0, 0x4c, 0x8b, 0x05, 0, 0, 0, 0, 0x48,
        0x83, 0x64, 0x24, 0x20, 0, 0x48, 0x8b, 0xd1, 0xb9, 0xf7, 0, 0, 0, 0xff, 0x15, 0, 0, 0, 0,
        0xcc,
    ];
    for (end, target) in [(11, 0x3008i32), (18, 0x3000), (38, 0x1800)] {
        report[end - 4..end].copy_from_slice(&(target - 0x2000 - end as i32).to_le_bytes());
    }
    assert_eq!(native_report(pair.1, &report, pair.0).unwrap(), 0x1800);
    assert!(native_report(pair.1, &report, pair.0 + 8).is_err());
    for i in 0..report.len() {
        let mut bad = report;
        bad[i] ^= 1;
        assert_ne!(native_report(pair.1, &bad, pair.0).ok(), Some(0x1800));
        assert!(native_report(pair.1, &report[..i], pair.0).is_err());
    }
}

fn scoped_cookie_image() -> [u8; 0x600] {
    let mut file = cookie_image();
    file[OPT + 68] = 1;
    for (at, value) in [
        (OPT + 112 + 8, 0x2140u32),
        (OPT + 116 + 8, 40),
        (0x540, 0x2170),
        (0x54c, 0x2190),
        (0x550, 0x2120),
        (0x570, 0x21b0),
        (0x520, 0x21b0),
        (0x40c, 0x1080),
        (0x410, 0x10df),
        (0x414, 0x2070),
        (0x418, 0x1100),
        (0x41c, 0x111e),
        (0x420, 0x2080),
        (0x424, 0x1140),
        (0x428, 0x11c5),
        (0x42c, 0x2090),
        (0x44c, 0x1140),
        (0x450, 1),
        (0x454, 0x1000),
        (0x458, 0x1013),
        (0x45c, 1),
        (0x460, 0x1017),
        (0x464, 33),
    ] {
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    file[0x590..0x59c].copy_from_slice(b"ntoskrnl.exe");
    file[0x5b2..0x5c6].copy_from_slice(b"__C_specific_handler");
    file[0x260..0x266].copy_from_slice(&[0xff, 0x25, 0xba, 0x10, 0, 0]);
    file[0x280..0x2df].copy_from_slice(&CALL_CHECKER);
    file[0x280 + 86] = 0x26;
    file[0x320..0x328].copy_from_slice(&[0xb9, 2, 0, 0, 0, 0xcd, 0x29, 0xcc]);
    file[0x470..0x47a].copy_from_slice(&[2, 4, 3, 0, 1, 0x16, 0, 6, 4, 0x42]);
    file[0x490..0x4ac].copy_from_slice(&[
        2, 25, 12, 0, 3, 0x16, 0, 6, 25, 0x74, 9, 0, 25, 0x64, 8, 0, 25, 0x54, 7, 0, 25, 0x34, 6,
        0, 25, 0x32, 21, 0xe0,
    ]);
    let mut wrapper = [
        0x48, 0x8b, 0xc4, 0x48, 0x89, 0x58, 0x08, 0x48, 0x89, 0x68, 0x10, 0x48, 0x89, 0x70, 0x18,
        0x48, 0x89, 0x78, 0x20, 0x41, 0x56, 0x48, 0x83, 0xec, 0x20, 0x4d, 0x8b, 0x51, 0x38, 0x48,
        0x8b, 0xf2, 0x4d, 0x8b, 0xf0, 0x48, 0x8b, 0xe9, 0x49, 0x8b, 0xd1, 0x48, 0x8b, 0xce, 0x49,
        0x8b, 0xf9, 0x41, 0x8b, 0x1a, 0x48, 0xc1, 0xe3, 0x04, 0x49, 0x03, 0xda, 0x4c, 0x8d, 0x43,
        0x04, 0xe8, 0, 0, 0, 0, 0x8b, 0x45, 0x04, 0x24, 0x66, 0xf6, 0xd8, 0xb8, 0x01, 0, 0, 0,
        0x1b, 0xd2, 0xf7, 0xda, 0x03, 0xd0, 0x85, 0x53, 0x04, 0x74, 0x11, 0x4c, 0x8b, 0xcf, 0x4d,
        0x8b, 0xc6, 0x48, 0x8b, 0xd6, 0x48, 0x8b, 0xcd, 0xe8, 0, 0, 0, 0, 0x48, 0x8b, 0x5c, 0x24,
        0x30, 0x48, 0x8b, 0x6c, 0x24, 0x38, 0x48, 0x8b, 0x74, 0x24, 0x40, 0x48, 0x8b, 0x7c, 0x24,
        0x48, 0x48, 0x83, 0xc4, 0x20, 0x41, 0x5e, 0xc3,
    ];
    for (at, target) in [(62, 0x1080i32), (102, 0x1060)] {
        wrapper[at..at + 4].copy_from_slice(&(target - 0x1140 - at as i32 - 4).to_le_bytes());
    }
    file[0x340..0x3c5].copy_from_slice(&wrapper);
    file
}

#[test]
fn v2_scoped_cookie_follows_the_table_and_preserves_its_descriptor() {
    let file = scoped_cookie_image();
    let verify = |bytes: &[u8]| -> Result<_> {
        let a = Analyzer::new(bytes)?;
        let graph = a.survey_graph(0x1000)?;
        let (_, table) = HandlerIndex::new(&a).static_c_table(&graph, |_, _| true)?;
        Ok(table)
    };
    let table = verify(&file).unwrap();
    let c = table.c_cookie().unwrap();
    assert_eq!((c.handler_rva, c.cookie_rva, c.slot), (0x1140, 0x2100, 32));
    let record = table.relocated_unwind(0x3000).unwrap().unwrap();
    assert_eq!(&record[20..24], &0x3000u32.to_le_bytes());
    assert_eq!(&record[32..36], &0x3017u32.to_le_bytes());
    assert_eq!(&record[36..], &33u32.to_le_bytes());
    for pos in [
        0x440,
        0x450,
        0x464,
        0x494,
        0x474,
        0x280 + 18,
        0x340 + 62,
        0x340 + 102,
        0x5b2,
        0x590,
        0x320,
    ] {
        let mut altered = file;
        altered[pos] ^= 1;
        assert!(verify(&altered).is_err(), "offset {pos:#x}");
    }
}

#[test]
fn gui_scoped_cookie_requires_wdf_and_exact_kernel_thunk() {
    let mut file = scoped_cookie_image();
    let verify = |bytes: &[u8]| -> Result<_> {
        let a = Analyzer::new(bytes)?;
        let g = a.survey_graph(0x1000)?;
        let fields = a.loader_fields()?;
        HandlerIndex::new(&a).static_c_table(&g, |lo, hi| {
            !fields
                .range(lo.saturating_sub(7)..hi)
                .any(|(&pc, &width)| pc + width > lo)
        })
    };
    file[OPT + 68] = 2;
    assert!(verify(&file).is_err());
    file[0x570..0x574].fill(0);
    for (at, value) in [
        (OPT + 116 + 8, 60u32),
        (0x540, 0x20c0),
        (0x4c0, 0x21b0),
        (0x554, 0x20d0),
        (0x560, 0x2180),
        (0x564, 0x2108),
        (0x4d0, 0x21ce),
        (0x4d8, 0x21e6),
        (0x508, 0x21ce),
        (0x510, 0x21e6),
    ] {
        file[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }
    file[0x580..0x58a].copy_from_slice(b"WDFLDR.SYS");
    file[0x5d0..0x5de].copy_from_slice(b"WdfVersionBind");
    file[0x5e8..0x5f8].copy_from_slice(b"WdfVersionUnbind");
    assert!(verify(&file).unwrap().1.c_cookie().is_some());
    for (at, value) in [
        (OPT - 1, 0x20), // DLL
        (OPT + 68, 3),
        (0x580, b'x'),
        (0x590, b'x'),
        (0x5b2, b'x'),
        (0x5d0, b'x'),
        (0x5e8, b'x'),
        (0x262, 0xa2), // WDF IAT instead of the C personality
    ] {
        let mut bad = file;
        bad[at] = value;
        assert!(verify(&bad).is_err(), "offset {at:#x}");
    }
    // The ordinary runtime provider is valid only on other paths.
    let mut bad = file;
    bad[0x590..0x5a0].copy_from_slice(b"vcruntime140.dll");
    assert!(verify(&bad).is_err());
}

#[test]
fn v2_native_dispatch_needs_a_verified_import_and_constant_filters() {
    let mut file = scoped_cookie_image();
    file[0x440] = 0x0a;
    file[0x44c..0x450].copy_from_slice(&0x1060u32.to_le_bytes());
    let verify = |bytes: &[u8]| -> Result<u32> {
        let a = Analyzer::new(bytes)?;
        let graph = a.survey_graph(0x1000)?;
        let table = HandlerIndex::new(&a).table(&graph)?.context("no C table")?;
        table.native_v2_dispatch(&a, &graph)
    };
    assert_eq!(verify(&file).unwrap(), 0x1060);
    for (at, value) in [
        (OPT + 68, 3), // non-native subsystem
        (0x440, 0x09), // v1
        (0x440, 0x1a), // additional unwind mode
        (0x450, 0),    // empty scope table
        (0x45c, 0),    // invalid filter
        (0x262, 0xbb), // thunk points inside the IAT cell
        (0x590, b'x'), // wrong provider
        (0x5b2, b'x'), // wrong symbol
    ] {
        let mut bad = file;
        bad[at] = value;
        assert!(verify(&bad).is_err(), "offset {at:#x}");
    }
    // Relocations cannot rewrite either the metadata or the verified thunk.
    let directory = OPT + 112 + 5 * 8;
    file[directory..directory + 8].copy_from_slice(&[0, 0x21, 0, 0, 12, 0, 0, 0]);
    for (page, offset) in [(0x10, 0x62), (0x20, 0x54)] {
        file[0x500..0x50c].copy_from_slice(&[0, page, 0, 0, 12, 0, 0, 0, offset, 0xa0, 0, 0]);
        assert!(verify(&file).is_err());
    }
}

#[test]
fn split_v1_primary_requires_independently_verified_v2_checker() {
    let mut file = cookie_image();
    file[OPT + 116 + 3 * 8] = 60;
    file[0x430..0x43c].copy_from_slice(&[0x20, 0x11, 0, 0, 0x22, 0x11, 0, 0, 0x80, 0x20, 0, 0]);
    file[0x440..0x450]
        .copy_from_slice(&[0x19, 19, 1, 0, 4, 0x42, 0, 0, 0x40, 0x10, 0, 0, 32, 0, 0, 0]);
    let verify = |bytes: &[u8]| -> Result<CookieHandler> {
        let a = Analyzer::new(bytes)?;
        let row = a.map().lookup(0x1000).unwrap().range;
        assert!(a.region_cookie_handler(row).is_err());
        a.split_cookie_descriptor(row)
    };
    let proof = verify(&file).unwrap();
    assert_eq!(
        (proof.handler_rva, proof.cookie_rva, proof.slot),
        (0x1040, 0x2100, 32)
    );
    for (offset, value) in [
        (0x440, 0x11),      // missing handler mode
        (0x44c, 40),        // excessive slot
        (0x460, 1),         // stale wrapper unwind
        (0x470, 1),         // stale helper unwind
        (0x24f, 0x2e),      // call into checker interior
        (0x280 + 72, 0x0a), // changed internal branch
        (0x308, 0x11),      // mismatched comparison
        (0x31a, 3),         // failure branch into report interior
        (TEXT + 39, 0xe0),
    ] {
        let mut bad = file;
        bad[offset] = value;
        assert!(verify(&bad).is_err(), "offset {offset:#x}");
    }
}

#[test]
fn split_v1_gs_binds_the_entire_direct_checker_path() {
    let mut file = cookie_image();
    file[OPT + 116 + 3 * 8] = 60;
    file[0x41c] = 0xdb;
    file[0x430..0x43c].copy_from_slice(&[0x20, 0x11, 0, 0, 0x22, 0x11, 0, 0, 0x80, 0x20, 0, 0]);
    file[0x440..0x450]
        .copy_from_slice(&[0x19, 19, 1, 0, 4, 0x42, 0, 0, 0x40, 0x10, 0, 0, 32, 0, 0, 0]);
    file[0x460..0x468].copy_from_slice(&[1, 4, 1, 0, 4, 0x42, 0, 0]);
    file[0x470..0x478].copy_from_slice(&[1, 2, 1, 0, 2, 0x30, 0, 0]);
    file[0x280..0x2db].copy_from_slice(&[
        0x40, 0x53, 0x45, 0x8b, 0x18, 0x48, 0x8b, 0xda, 0x41, 0x83, 0xe3, 0xf8, 0x4c, 0x8b, 0xc9,
        0x41, 0xf6, 0x00, 0x04, 0x4c, 0x8b, 0xd1, 0x74, 0x13, 0x41, 0x8b, 0x40, 0x08, 0x4d, 0x63,
        0x50, 0x04, 0xf7, 0xd8, 0x4c, 0x03, 0xd1, 0x48, 0x63, 0xc8, 0x4c, 0x23, 0xd1, 0x49, 0x63,
        0xc3, 0x4a, 0x8b, 0x14, 0x10, 0x48, 0x8b, 0x43, 0x10, 0x8b, 0x48, 0x08, 0x48, 0x8b, 0x43,
        0x08, 0xf6, 0x44, 0x01, 0x03, 0x0f, 0x74, 0x0b, 0x0f, 0xb6, 0x44, 0x01, 0x03, 0x83, 0xe0,
        0xf0, 0x4c, 0x03, 0xc8, 0x4c, 0x33, 0xca, 0x49, 0x8b, 0xc9, 0x5b, 0xe9, 0x25, 0x00, 0x00,
        0x00,
    ]);
    let proof = |bytes: &[u8]| -> Result<u32> {
        let a = Analyzer::new(bytes)?;
        a.split_unwind_end(a.map().lookup(0x1000).unwrap().range)
    };
    assert_eq!(proof(&file).unwrap(), 0x2050);
    // Two BND-prefixed conditionals, BND RET, and an unchanged direct
    // transfer to a distinct failure entry after the longer comparison.
    let mut bnd = file;
    bnd[0x428] = 0x21;
    bnd[0x430] = 0x24;
    bnd[0x434] = 0x26;
    bnd[0x324] = 0xcc;
    bnd[0x307..0x321].copy_from_slice(&[
        0xf2, 0x75, 0x12, 0x48, 0xc1, 0xc1, 0x10, 0x66, 0xf7, 0xc1, 0xff, 0xff, 0xf2, 0x75, 0x02,
        0xf2, 0xc3, 0x48, 0xc1, 0xc9, 0x10, 0xe9, 3, 0, 0, 0,
    ]);
    assert_eq!(proof(&bnd).unwrap(), 0x2050);
    for offset in [0x307, 0x309, 0x313, 0x315, 0x316, 0x31d, 0x428] {
        let mut bad = bnd;
        bad[offset] ^= 1;
        assert!(proof(&bad).is_err(), "BND offset {offset:#x}");
    }
    for (offset, value) in [
        (0x41c, 0xda),
        (0x475, 0x50),
        (0x28b, 0xf0),
        (0x31a, 3),
        (0x44c, 33),
        (0x2d7, 0x26),
        (TEXT + 39, 0xe0),
    ] {
        let mut bad = file;
        bad[offset] = value;
        assert!(proof(&bad).is_err(), "offset {offset:#x}");
    }
    let directory = OPT + 112 + 5 * 8;
    file[directory..directory + 8].copy_from_slice(&[0, 0x21, 0, 0, 12, 0, 0, 0]);
    file[0x500..0x50c].copy_from_slice(&[0, 0x10, 0, 0, 12, 0, 0, 0, 0x80, 0xa0, 0, 0]);
    assert!(proof(&file).is_err());
}
