//! Shared SIMD dispatch and proof permissions. A mnemonic chooses a candidate
//! lowering only. Operand shapes, modifiers and frame bounds are checked at
//! the point of use. Unknown names get no permissions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lift {
    Scalar,
    Wide,
    Integer,
    Lanes,
    // Specialized forms (including immediate shifts) stay in the lifter.
    Other,
}

// Keep caller inference strictly narrower than local frame analysis.
// JOIN and HOME describe different provenance checks and are independent.
const MOVE: u8 = 1;
const CALL_MOVE: u8 = 1 << 1;
const OP: u8 = 1 << 2;
const CALL_OP: u8 = 1 << 3;
const XMM: u8 = 1 << 4;
const SSE: u8 = 1 << 5;
const JOIN: u8 = 1 << 6;
const HOME: u8 = 1 << 7;

#[deny(unreachable_patterns)]
fn rule(name: &str) -> (Lift, u8) {
    use Lift::*;
    match name {
        "paddb" | "paddw" | "pand" | "pandn" | "pmuludq" | "por" | "pslld" | "psllw" | "psrad"
        | "psraw" | "psrld" | "psrlw" | "psubb" | "psubd" | "psubq" | "psubw" => {
            (Integer, CALL_OP | JOIN)
        }
        "andpd" => (Integer, CALL_OP | JOIN | HOME),
        "andnpd" | "andnps" => (Integer, OP | JOIN),
        "andps" | "orpd" | "orps" => (Integer, OP | JOIN | HOME),
        "addsubpd" | "addsubps" | "cvtpd2dq" | "cvtps2dq" | "phaddd" | "phsubd" => (Lanes, CALL_OP),
        "sqrtpd" | "sqrtps" => (Lanes, CALL_OP | JOIN),
        "blendvps" | "cvttpd2dq" | "cvttps2dq" | "haddpd" | "haddps" | "hsubpd" | "hsubps"
        | "pmaddwd" | "psubusw" | "rcpps" | "rsqrtps" => (Lanes, OP),
        "cvtdq2pd" | "cvtdq2ps" | "cvtpd2ps" | "cvtps2pd" | "maxpd" | "maxps" | "minpd"
        | "minps" | "movshdup" | "movsldup" | "packssdw" | "packsswb" | "packusdw" | "packuswb"
        | "pmaxub" | "pminub" | "pmullw" => (Lanes, OP | JOIN),
        "addpd" | "addps" | "divpd" | "divps" | "mulpd" | "mulps" | "subpd" | "subps" => {
            (Lanes, OP | JOIN | HOME)
        }
        "movaps" | "movd" | "movddup" | "movdqa" | "movdqu" | "movq" | "movups" => {
            (Other, CALL_MOVE | JOIN)
        }
        "movapd" | "movhps" | "movlps" | "movsd" | "movss" | "movupd" => {
            (Other, CALL_MOVE | JOIN | HOME)
        }
        "extractps" | "pabsb" | "pabsd" | "pabsw" | "paddsb" | "paddsw" | "paddusb" | "paddusw"
        | "pavgb" | "pavgw" | "pmaddubsw" | "pmaxsb" | "pmaxuw" | "pminsb" | "pminuw"
        | "pmovmskb" | "pmovsxbd" | "pmovsxbq" | "pmovsxbw" | "pmovsxdq" | "pmovsxwd"
        | "pmovsxwq" | "pmovzxbd" | "pmovzxbq" | "pmovzxbw" | "pmovzxdq" | "pmovzxwd"
        | "pmovzxwq" | "pmuldq" | "pmulhrsw" | "pmulhuw" | "pmulhw" | "psadbw" | "psubsb"
        | "psubsw" | "psubusb" => (Other, CALL_OP),
        "blendpd" | "blendps" | "movmskpd" | "movmskps" | "paddd" | "paddq" | "pblendw"
        | "pcmpeqb" | "pcmpeqd" | "pcmpeqw" | "pcmpgtb" | "pcmpgtd" | "pcmpgtw" | "pextrb"
        | "pextrd" | "pextrq" | "pextrw" | "pinsrb" | "pinsrd" | "pinsrq" | "pinsrw" | "pmaxsd"
        | "pmaxsw" | "pmaxud" | "pminsd" | "pminsw" | "pminud" | "pmulld" | "pshufb" | "pshufd"
        | "pshuflw" | "psllq" | "psrldq" | "psrlq" | "punpckhbw" | "punpckhdq" | "punpckhqdq"
        | "punpckhwd" | "punpcklbw" | "punpckldq" | "punpcklqdq" | "punpcklwd" | "pxor"
        | "shufps" | "unpckhpd" | "unpcklpd" | "xorpd" | "xorps" => (Other, CALL_OP | JOIN),
        "movhlps" | "shufpd" => (Other, CALL_OP | JOIN | HOME),
        "pcmpeqq" | "pcmpgtq" | "roundsd" | "roundss" => (Other, JOIN),
        "movhpd" | "movlpd" => (Other, MOVE | JOIN | HOME),
        "insertps" | "lddqu" | "palignr" | "phminposuw" | "ptest" | "roundps" => (Other, OP),
        "cmppd" | "cmpps" | "cmpsd" | "cmpss" | "pshufhw" | "pslldq" | "unpckhps" | "unpcklps" => {
            (Other, OP | JOIN)
        }
        "movlhps" => (Other, OP | JOIN | HOME),
        "vucomisd" | "vucomiss" => (Scalar, 0),
        "cvtsd2si" | "cvtss2si" => (Scalar, CALL_OP | JOIN),
        "comisd" | "comiss" | "ucomisd" | "ucomiss" => (Scalar, HOME | SSE),
        "addsd" | "addss" | "cvtsd2ss" | "cvtsi2sd" | "cvtsi2ss" | "cvtss2sd" | "cvttsd2si"
        | "cvttss2si" | "divsd" | "divss" | "mulsd" | "mulss" | "subsd" | "subss" => {
            (Scalar, JOIN | HOME | SSE)
        }
        "maxsd" | "maxss" | "minsd" | "minss" => (Scalar, JOIN | SSE),
        "rcpss" | "rsqrtss" | "sqrtsd" | "sqrtss" => (Scalar, OP | JOIN),
        "vcomisd" | "vcomiss" | "vcvtss2si" | "vcvttsd2si" => (Scalar, XMM),
        "vaddps" | "vaesenc" | "vaesenclast" | "vblendvps" | "vbroadcastss" | "vcmpps"
        | "vcvttps2dq" | "vdivps" | "vextracti128" | "vfmadd132ps" | "vfmadd213ps"
        | "vfmadd231ps" | "vfmsub213ps" | "vfmsub231ps" | "vfnmadd213ps" | "vfnmadd231ps"
        | "vmaxps" | "vmaxss" | "vmovntdq" | "vmovntps" | "vmovups" | "vmulps" | "vpbroadcastd"
        | "vpbroadcastq" | "vpclmulqdq" | "vpcmpeqb" | "vpcmpeqw" | "vpmovzxdq" | "vpmuludq"
        | "vpshufb" | "vpslldq" | "vpsllw" | "vroundps" | "vsubps" | "vtestps" | "vxorps" => {
            (Wide, 0)
        }
        "vaddpd" | "vaddsd" | "vaddss" | "vandnpd" | "vandpd" | "vandps" | "vcmpsd"
        | "vcvtdq2pd" | "vcvtdq2ps" | "vcvtpd2dq" | "vcvtps2pd" | "vcvtsd2ss" | "vcvtsi2ss"
        | "vcvtss2sd" | "vcvttpd2dq" | "vdivsd" | "vdivss" | "vfmadd132pd" | "vfmadd132sd"
        | "vfmadd213sd" | "vfmadd213ss" | "vfmadd231sd" | "vfmadd231ss" | "vfmsub132sd"
        | "vfmsub213sd" | "vfmsub213ss" | "vfmsub231sd" | "vfnmadd132sd" | "vfnmadd213sd"
        | "vfnmadd231sd" | "vhaddpd" | "vmovapd" | "vmovaps" | "vmovd" | "vmovdqa" | "vmovdqu"
        | "vmovlhps" | "vmovq" | "vmovsd" | "vmovss" | "vmulpd" | "vmulsd" | "vmulss" | "vorpd"
        | "vorps" | "vpaddd" | "vpaddq" | "vpand" | "vpcmpeqq" | "vpmovsxdq" | "vpor"
        | "vpshufd" | "vpslld" | "vpsllq" | "vpsrad" | "vpsrld" | "vpsrldq" | "vpsrlq"
        | "vpsubd" | "vpsubq" | "vpunpckldq" | "vpxor" | "vroundsd" | "vshufps" | "vsubsd"
        | "vsubss" | "vunpcklpd" | "vxorpd" => (Wide, XMM),
        _ => (Other, 0),
    }
}

pub(crate) fn lifting(name: &str) -> Lift {
    rule(name).0
}

pub fn vector_move(name: &str) -> bool {
    rule(name).1 & (MOVE | CALL_MOVE) != 0
}

pub fn caller_vector_move(name: &str) -> bool {
    rule(name).1 & CALL_MOVE != 0
}

pub fn vector_compute(name: &str) -> bool {
    rule(name).1 & (OP | CALL_OP) != 0
}

pub fn caller_vector_compute(name: &str) -> bool {
    rule(name).1 & CALL_OP != 0
}

pub fn fixed_xmm(name: &str) -> bool {
    rule(name).1 & XMM != 0
}

pub fn scalar_sse(name: &str) -> bool {
    rule(name).1 & SSE != 0
}

pub fn single_destination(name: &str) -> bool {
    rule(name).1 & JOIN != 0
}

pub fn explicit_home_operands(name: &str) -> bool {
    rule(name).1 & HOME != 0
}
