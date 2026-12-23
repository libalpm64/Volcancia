use super::*;
use volcanica_x64::decode_typed;

#[test]
fn vector_reads_preserve_caller_state_without_creating_writes() {
    let frame = Frame {
        saved: vec![],
        allocation: 88,
        frame_pointer: None,
        frame_offset: 0,
        prologue: vec![],
    };
    let step = |state: State, bytes: &[u8]| state.step(&frame, &decode_typed(bytes, 0).unwrap());
    let state = step(State::default(), &[0x48, 0x8d, 0x4c, 0x24, 0x20]).unwrap();
    assert_eq!(state.aliases[1], Some(32));
    let state = step(state, &[0x0f, 0x54, 0x31]).unwrap(); // andps xmm6,[rcx]
    assert_eq!(state.written, 0);
    let state = step(state, &[0x48, 0x89, 0x11]).unwrap(); // mov [rcx],rdx
    assert_eq!(state.written, 0xff);
    let again = step(state, &[0x0f, 0x54, 0xf0]).unwrap();
    assert!(state == again);
    assert!(step(state, &[0x0f, 0x50, 0xe0]).is_none()); // movmskps esp,xmm0
}
