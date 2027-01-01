//! Legacy XMM destination, XMM or memory source, optional imm8.
//! The memory width is independent of the register view. Two-byte
//! keys below include the 38 or 3A escape after the common 0F.
pub(super) struct Form {
    pub name: &'static str,
    pub prefix: u8,
    pub opcode: u16,
    pub mem_bits: u16,
    pub memory_only: bool,
    pub immediate: bool,
}

impl Form {
    pub(super) fn source_bits(&self, register: bool) -> Option<u16> {
        if register {
            (!self.memory_only).then_some(128)
        } else {
            Some(self.mem_bits)
        }
    }
}

// The two directions share a prefix and memory width. Register-to-register
// moves encode with the load opcode, even when decoded from the store form.
// (prefix, load opcode, store opcode, mnemonic, memory bits)
pub(super) const MOVES: &[(u8, u8, u8, &str, u16)] = &[
    (0, 0x10, 0x11, "movups", 128),
    (0, 0x28, 0x29, "movaps", 128),
    (0x66, 0x10, 0x11, "movupd", 128),
    (0x66, 0x28, 0x29, "movapd", 128),
    (0x66, 0x6f, 0x7f, "movdqa", 128),
    (0xf3, 0x6f, 0x7f, "movdqu", 128),
    (0xf2, 0x10, 0x11, "movsd", 64),
    (0xf3, 0x10, 0x11, "movss", 32),
];

// One group digit per packed immediate shift. All rows decode in SSE and
// VEX. The last two columns give VEX selection and optional EVEX pp + W.
// Register counts have separate entries in forms! below.
macro_rules! shifts {
    ($($op:literal $digit:literal $name:literal $selected:literal $($pp:literal)?;)*) => {
        pub(super) const SHIFTS: &[(u8, u8, &str)] = &[$(($op, $digit, $name)),*];
        pub(super) const VEX_SHIFTS: &[(u8, u8, &str, bool)] = &[
            $(($op, $digit, concat!("v", $name), $selected)),*
        ];
        pub(super) const EVEX_SHIFTS: &[(&str, u8, u8, u8)] = &[
            $($( (concat!("v", $name), $pp, $op, $digit), )?)*
        ];
    };
}
shifts! {
    0x71 2 "psrlw"  false;
    0x71 4 "psraw"  false;
    0x71 6 "psllw"  true 1;
    0x72 2 "psrld"  true 1;
    0x72 4 "psrad"  true;
    0x72 6 "pslld"  true 1;
    0x73 2 "psrlq"  true 129;
    0x73 3 "psrldq" true 1;
    0x73 6 "psllq"  true 129;
    0x73 7 "pslldq" true 1;
}

macro_rules! forms {
    ($($prefix:literal $op:literal $name:literal $bits:literal $src:ident $imm:literal $($mode:ident)?;)*) => {
        pub(super) fn decode(prefix:u8, opcode:u16) -> Option<Form> {
            let (name, mem_bits, memory_only, immediate) = match (prefix,opcode) {
                $(($prefix,$op) => ($name,$bits,forms!($src),$imm),)*
                _ => return None,
            };
            Some(Form{name,prefix,opcode,mem_bits,memory_only,immediate})
        }
        pub(super) fn encode(name:&str, selected:bool) -> Option<Form> {
            match name {
                $($name if selected || !forms!(restricted $($mode)?) => decode($prefix,$op),)*
                _ => None,
            }
        }
        #[cfg(test)]
        const FORMS: &[(u8,u16)] = &[$(($prefix,$op),)*];
    };
    (restricted selected) => { true };
    (restricted) => { false };
    (mem) => { true };
    (rm) => { false };
}

// The selected marker restricts encoding to the SSA selector.
forms! {
    0x66 0x60 "punpcklbw" 128 rm false;
    0x66 0x61 "punpcklwd" 128 rm false;
    0x66 0x62 "punpckldq" 128 rm false;
    0x66 0x63 "packsswb" 128 rm false selected;
    0x66 0x64 "pcmpgtb" 128 rm false;
    0x66 0x65 "pcmpgtw" 128 rm false selected;
    0x66 0x66 "pcmpgtd" 128 rm false;
    0x66 0x67 "packuswb" 128 rm false selected;
    0x66 0x68 "punpckhbw" 128 rm false;
    0x66 0x69 "punpckhwd" 128 rm false;
    0x66 0x6a "punpckhdq" 128 rm false;
    0x66 0x6b "packssdw" 128 rm false selected;
    0x66 0x6c "punpcklqdq" 128 rm false;
    0x66 0x6d "punpckhqdq" 128 rm false;
    0x66 0x70 "pshufd" 128 rm true;
    0xf2 0x70 "pshuflw" 128 rm true;
    0xf3 0x70 "pshufhw" 128 rm true selected;
    0x66 0x74 "pcmpeqb" 128 rm false;
    0x66 0x75 "pcmpeqw" 128 rm false;
    0x66 0x76 "pcmpeqd" 128 rm false;
    0x66 0xd1 "psrlw" 128 rm false selected;
    0x66 0xd2 "psrld" 128 rm false selected;
    0x66 0xd3 "psrlq" 128 rm false selected;
    0x66 0xd4 "paddq" 128 rm false;
    0x66 0xd5 "pmullw" 128 rm false selected;
    0x66 0xd8 "psubusb" 128 rm false selected;
    0x66 0xd9 "psubusw" 128 rm false selected;
    0x66 0xda "pminub" 128 rm false selected;
    0x66 0xdb "pand" 128 rm false;
    0x66 0xdc "paddusb" 128 rm false selected;
    0x66 0xdd "paddusw" 128 rm false selected;
    0x66 0xde "pmaxub" 128 rm false selected;
    0x66 0xdf "pandn" 128 rm false;
    0x66 0xe0 "pavgb" 128 rm false selected;
    0x66 0xe1 "psraw" 128 rm false selected;
    0x66 0xe2 "psrad" 128 rm false selected;
    0x66 0xe3 "pavgw" 128 rm false selected;
    0x66 0xe4 "pmulhuw" 128 rm false selected;
    0x66 0xe5 "pmulhw" 128 rm false selected;
    0x66 0xe8 "psubsb" 128 rm false selected;
    0x66 0xe9 "psubsw" 128 rm false selected;
    0x66 0xea "pminsw" 128 rm false selected;
    0x66 0xeb "por" 128 rm false;
    0x66 0xec "paddsb" 128 rm false selected;
    0x66 0xed "paddsw" 128 rm false selected;
    0x66 0xee "pmaxsw" 128 rm false selected;
    0x66 0xef "pxor" 128 rm false;
    0x66 0xf1 "psllw" 128 rm false selected;
    0x66 0xf2 "pslld" 128 rm false selected;
    0x66 0xf3 "psllq" 128 rm false selected;
    0x66 0xf4 "pmuludq" 128 rm false;
    0x66 0xf5 "pmaddwd" 128 rm false selected;
    0x66 0xf6 "psadbw" 128 rm false selected;
    0x66 0xf8 "psubb" 128 rm false;
    0x66 0xf9 "psubw" 128 rm false;
    0x66 0xfa "psubd" 128 rm false;
    0x66 0xfb "psubq" 128 rm false;
    0x66 0xfc "paddb" 128 rm false;
    0x66 0xfd "paddw" 128 rm false;
    0x66 0xfe "paddd" 128 rm false;
    0x00 0x14 "unpcklps" 128 rm false selected;
    0x00 0x15 "unpckhps" 128 rm false selected;
    0x00 0x54 "andps" 128 rm false selected;
    0x00 0x55 "andnps" 128 rm false selected;
    0x00 0x56 "orps" 128 rm false selected;
    0x00 0x57 "xorps" 128 rm false;
    0x00 0x58 "addps" 128 rm false selected;
    0x00 0x59 "mulps" 128 rm false selected;
    0x00 0x5c "subps" 128 rm false selected;
    0x00 0x5d "minps" 128 rm false selected;
    0x00 0x5e "divps" 128 rm false selected;
    0x00 0x5f "maxps" 128 rm false selected;
    0x66 0x14 "unpcklpd" 128 rm false;
    0x66 0x15 "unpckhpd" 128 rm false;
    0x66 0x54 "andpd" 128 rm false;
    0x66 0x55 "andnpd" 128 rm false selected;
    0x66 0x56 "orpd" 128 rm false selected;
    0x66 0x57 "xorpd" 128 rm false;
    0x66 0x58 "addpd" 128 rm false selected;
    0x66 0x59 "mulpd" 128 rm false selected;
    0x66 0x5c "subpd" 128 rm false selected;
    0x66 0x5d "minpd" 128 rm false selected;
    0x66 0x5e "divpd" 128 rm false selected;
    0x66 0x5f "maxpd" 128 rm false selected;
    0x66 0x7c "haddpd" 128 rm false selected;
    0xf3 0x5b "cvttps2dq" 128 rm false selected;
    0xf2 0x58 "addsd" 64 rm false;
    0xf3 0x58 "addss" 32 rm false;
    0xf2 0x59 "mulsd" 64 rm false;
    0xf3 0x59 "mulss" 32 rm false;
    0xf2 0x5c "subsd" 64 rm false;
    0xf3 0x5c "subss" 32 rm false;
    0xf2 0x5d "minsd" 64 rm false;
    0xf3 0x5d "minss" 32 rm false;
    0xf2 0x5e "divsd" 64 rm false;
    0xf3 0x5e "divss" 32 rm false;
    0xf2 0x5f "maxsd" 64 rm false;
    0xf3 0x5f "maxss" 32 rm false;
    0x00 0x2e "ucomiss" 32 rm false;
    0x66 0x2e "ucomisd" 64 rm false;
    0x00 0x2f "comiss" 32 rm false;
    0x66 0x2f "comisd" 64 rm false;
    0xf2 0x5a "cvtsd2ss" 64 rm false;
    0xf3 0x5a "cvtss2sd" 32 rm false;
    0x00 0x5b "cvtdq2ps" 128 rm false;
    0x66 0x5b "cvtps2dq" 128 rm false;
    0x00 0x5a "cvtps2pd" 64 rm false;
    0x66 0x5a "cvtpd2ps" 128 rm false;
    0x66 0xe6 "cvttpd2dq" 128 rm false;
    0xf2 0xe6 "cvtpd2dq" 128 rm false;
    0xf3 0xe6 "cvtdq2pd" 64 rm false selected;
    0xf3 0x12 "movsldup" 128 rm false;
    0xf3 0x16 "movshdup" 128 rm false;
    0x66 0x16 "movhpd" 64 mem false;
    0xf2 0xf0 "lddqu" 128 mem false;
    0x00 0xc6 "shufps" 128 rm true;
    0x66 0xc6 "shufpd" 128 rm true;
    0x00 0xc2 "cmpps" 128 rm true;
    0x66 0xc2 "cmppd" 128 rm true;
    0xf3 0xc2 "cmpss" 32 rm true;
    0xf2 0xc2 "cmpsd" 64 rm true;
    0x00 0x51 "sqrtps" 128 rm false;
    0x66 0x51 "sqrtpd" 128 rm false;
    0xf3 0x51 "sqrtss" 32 rm false;
    0xf2 0x51 "sqrtsd" 64 rm false;
    0x00 0x52 "rsqrtps" 128 rm false;
    0xf3 0x52 "rsqrtss" 32 rm false;
    0x00 0x53 "rcpps" 128 rm false;
    0xf3 0x53 "rcpss" 32 rm false;
    0xf2 0x7c "haddps" 128 rm false;
    0xf2 0x7d "hsubps" 128 rm false;
    0x66 0x7d "hsubpd" 128 rm false;
    0x66 0x3804 "pmaddubsw" 128 rm false;
    0x66 0x380b "pmulhrsw" 128 rm false;
    0x66 0x3814 "blendvps" 128 rm false;
    0x66 0x3817 "ptest" 128 rm false;
    0x66 0x381c "pabsb" 128 rm false;
    0x66 0x381d "pabsw" 128 rm false;
    0x66 0x381e "pabsd" 128 rm false;
    0x66 0x3820 "pmovsxbw" 64 rm false;
    0x66 0x3821 "pmovsxbd" 32 rm false;
    0x66 0x3822 "pmovsxbq" 16 rm false;
    0x66 0x3823 "pmovsxwd" 64 rm false;
    0x66 0x3824 "pmovsxwq" 32 rm false;
    0x66 0x3825 "pmovsxdq" 64 rm false;
    0x66 0x3828 "pmuldq" 128 rm false;
    0x66 0x3829 "pcmpeqq" 128 rm false;
    0x66 0x382b "packusdw" 128 rm false;
    0x66 0x3830 "pmovzxbw" 64 rm false;
    0x66 0x3831 "pmovzxbd" 32 rm false;
    0x66 0x3832 "pmovzxbq" 16 rm false;
    0x66 0x3833 "pmovzxwd" 64 rm false;
    0x66 0x3834 "pmovzxwq" 32 rm false;
    0x66 0x3835 "pmovzxdq" 64 rm false;
    0x66 0x3837 "pcmpgtq" 128 rm false;
    0x66 0x3840 "pmulld" 128 rm false;
    0x66 0x3841 "phminposuw" 128 rm false;
    0xf2 0xd0 "addsubps" 128 rm false;
    0x66 0xd0 "addsubpd" 128 rm false;
    0x66 0x3800 "pshufb" 128 rm false selected;
    0x66 0x3801 "phaddw" 128 rm false;
    0x66 0x3802 "phaddd" 128 rm false;
    0x66 0x3803 "phaddsw" 128 rm false;
    0x66 0x3805 "phsubw" 128 rm false;
    0x66 0x3806 "phsubd" 128 rm false;
    0x66 0x3807 "phsubsw" 128 rm false;
    0x66 0x3838 "pminsb" 128 rm false;
    0x66 0x3839 "pminsd" 128 rm false;
    0x66 0x383a "pminuw" 128 rm false;
    0x66 0x383b "pminud" 128 rm false;
    0x66 0x383c "pmaxsb" 128 rm false;
    0x66 0x383d "pmaxsd" 128 rm false;
    0x66 0x383e "pmaxuw" 128 rm false;
    0x66 0x383f "pmaxud" 128 rm false;
    0x66 0x3a08 "roundps" 128 rm true;
    0x66 0x3a09 "roundpd" 128 rm true;
    0x66 0x3a0a "roundss" 32 rm true;
    0x66 0x3a0b "roundsd" 64 rm true;
    0x66 0x3a0c "blendps" 128 rm true;
    0x66 0x3a0d "blendpd" 128 rm true;
    0x66 0x3a0e "pblendw" 128 rm true selected;
    0x66 0x3a0f "palignr" 128 rm true selected;
    0x66 0x3a21 "insertps" 32 rm true;
}

#[cfg(test)]
#[path = "../../../tests/unit/x64/sse.rs"]
mod tests;
