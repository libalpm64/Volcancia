use super::*;
use volcanica_x64::decode_typed;

#[test]
fn vector_origins_require_an_xmm_destination() {
    let frame = Frame {
        saved: vec![],
        allocation: 56,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let mut state = State::entry(&frame);
    state.saved.insert(-24, (0, 0));
    let mut summary = Summary::default();
    let original = state.clone();
    for bytes in [
        &[0x0f, 0x58, 0x01][..],      // addps xmm0,[rcx]
        &[0x66, 0x0f, 0x73, 0xf8, 8], // pslldq xmm0,8
        &[0xf3, 0x0f, 0x5b, 0xc1],    // cvttps2dq xmm0,xmm1
    ] {
        let i = decode_typed(bytes, 0).unwrap();
        assert!(state.origin_step(&frame, &i, &mut summary).unwrap());
        assert_eq!(state.regs, original.regs);
        assert_eq!(state.saved, original.saved);
        assert!(state.outputs.is_empty());
    }
    for bytes in [
        &[0x0f, 0x50, 0xc8][..], // movmskps ecx,xmm0
        &[0x0f, 0x11, 0x01],     // movups [rcx],xmm0
    ] {
        let i = decode_typed(bytes, 0).unwrap();
        assert!(!state.origin_step(&frame, &i, &mut summary).unwrap());
    }
}

#[test]
fn local_output_tracking_preserves_private_writes_without_exporting_argument_stores() {
    let frame = Frame {
        saved: vec![],
        allocation: 56,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    for local_only in [false, true] {
        let mut state = State::entry(&frame);
        state.local_only = local_only;
        let mut writes = BTreeSet::new();
        state
            .store(&frame, Some((0, 8)), 8, None, &mut writes)
            .unwrap();
        state
            .store(&frame, Some((STACK, -24)), 4, None, &mut writes)
            .unwrap();
        assert_eq!(writes, (-24..-20).collect());
        assert_eq!(state.outputs.len(), if local_only { 0 } else { 8 });
    }
}
