const OPT: usize = 0x80 + 24;
pub const SECTION: usize = OPT + 240;
pub const CODE: usize = 0x200;
pub const PDATA: usize = 0x400;

// The ordinary primary cannot reach 1044 through the child entry at
// 1040. It has a separate direct transfer to that interior instruction.
// A completely unrelated callee at 1020 occupies the space in between.
pub fn image() -> Vec<u8> {
    let mut file = vec![0; 0x600];
    file[..2].copy_from_slice(b"MZ");
    file[0x80..0x84].copy_from_slice(b"PE\0\0");
    for (at, n) in [
        (60, 0x80u32),
        (0x84, 0x0002_8664),
        (0x94, 240),
        (OPT, 0x20b),
        (OPT + 56, 0x3000),
        (OPT + 60, 0x200),
        (OPT + 108, 16),
        (OPT + 112 + 3 * 8, 0x2000),
        (OPT + 116 + 3 * 8, 48),
        (SECTION + 8, 0x200),
        (SECTION + 12, 0x1000),
        (SECTION + 16, 0x200),
        (SECTION + 20, CODE as u32),
        (SECTION + 36, 0x6000_0020),
        (SECTION + 48, 0x200),
        (SECTION + 52, 0x2000),
        (SECTION + 56, 0x200),
        (SECTION + 60, PDATA as u32),
        (SECTION + 76, 0x4000_0040),
    ] {
        file[at..at + 4].copy_from_slice(&n.to_le_bytes());
    }
    file[OPT + 24..OPT + 32].copy_from_slice(&0x140000000u64.to_le_bytes());
    file[CODE..PDATA].fill(0xcc);
    file[CODE..CODE + 12].copy_from_slice(&[
        0x85, 0xc9, 0x74, 0x3c, 0x75, 0x3e, 0xe8, 0x15, 0, 0, 0, 0xc3,
    ]);
    file[CODE + 0x20] = 0xc3;
    file[CODE + 0x40..CODE + 0x49]
        .copy_from_slice(&[0xb0, 0xc3, 0xeb, 0xc2, 0x75, 0x0a, 0xeb, 0xbe, 0x90]);
    file[CODE + 0x50..CODE + 0x52].copy_from_slice(&[0xeb, 0xf4]);
    for (slot, word) in [
        0x1000u32, 0x100c, 0x2040, 0x1020, 0x1021, 0x2040, 0x1040, 0x1049, 0x2050, 0x1050, 0x1052,
        0x2060,
    ]
    .into_iter()
    .enumerate()
    {
        let at = PDATA + 4 * slot;
        file[at..at + 4].copy_from_slice(&word.to_le_bytes());
    }
    file[PDATA + 0x40] = 1;
    file[PDATA + 0x50] = 0x21;
    file[PDATA + 0x60] = 0x21;
    file.copy_within(PDATA..PDATA + 12, PDATA + 0x54);
    file.copy_within(PDATA + 24..PDATA + 36, PDATA + 0x64);
    file
}
