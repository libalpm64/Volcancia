use super::*;

#[path = "split_fixture.rs"]
mod fixture;

fn image() -> Vec<u8> {
    let mut bytes = fixture::image();
    // Remove the fixture's independently witnessed jumps into the primary.
    bytes[fixture::CODE + 0x40..fixture::CODE + 0x52].fill(0xc3);
    bytes
}

fn analyze(code: &[u8]) -> PartialAnalysis {
    let mut bytes = image();
    let at = fixture::CODE;
    bytes[at..at + code.len()].copy_from_slice(code);
    let a = Analyzer::new(&bytes).unwrap();
    let p = a.partial_analysis(0x1000).unwrap();
    assert_eq!(
        p.known_bytes() + p.unknown_bytes() + p.unvisited_bytes(),
        12
    );
    p
}

#[test]
fn unknown_effect_stops_the_path_but_preserves_independent_targets() {
    let code = [0x74, 6, 0x0f, 0x20, 0xc0, 0x90, 0x90, 0x90, 0xc3];
    let p = analyze(&code);
    assert_eq!((p.known_count(), p.known_bytes()), (2, 3));
    assert_eq!((p.unknown_count(), p.unknown_bytes()), (1, 3));
    assert!(p.issues.is_empty());
    assert_eq!(p.unknown[0].rva, 0x1002);
    assert_eq!(p.unknown[0].kind, "control_register");
    assert_eq!(p.blocks[1].begin_rva, 0x1008);
    assert!(
        p.blocks[0]
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Fallthrough && e.resolution == Resolution::Undecoded)
    );
    assert!(
        p.blocks[0]
            .edges
            .iter()
            .any(|e| e.kind == EdgeKind::Taken && e.resolution == Resolution::Block)
    );
    assert_eq!(p.unvisited[0].begin_rva, 0x1005);
    assert_eq!(p.unvisited[0].end_rva, 0x1008);
}

#[test]
fn unknowns_never_become_strict_or_discovery_instructions() {
    let mut file = image();
    let start = fixture::CODE;
    // CR0 remains outside the relocation decoder as well as discovery.
    file[start..start + 5].copy_from_slice(&[0x40, 0x0f, 0x22, 0xc0, 0xc3]);
    let a = Analyzer::new(&file).unwrap();
    assert!(a.partial_analysis(0x1001).is_err());
    let p = a.partial_analysis(0x1000).unwrap();
    assert_eq!(p.unknown_bytes(), 4);
    assert!(p.blocks.is_empty());
    assert_eq!(p.unvisited_bytes(), 8);
    assert!(
        a.survey_graph(0x1000)
            .unwrap()
            .instructions()
            .next()
            .is_none()
    );
    assert!(!a.relocation_graph(0x1000).unwrap().issues.is_empty());
    assert!(x64::decode_slot(&file[start..], 0x1000).is_err());
}

#[test]
fn cr8_remains_opaque_outside_explicit_relocation_slots() {
    for (op, name) in [(0x20, "read_cr8"), (0x22, "write_cr8")] {
        let mut file = image();
        let start = fixture::CODE;
        file[start..start + 5].copy_from_slice(&[0x44, 0x0f, op, 0xc0, 0xc3]);
        let a = Analyzer::new(&file).unwrap();
        assert!(a.partial_analysis(0x1001).is_err());
        let p = a.partial_analysis(0x1000).unwrap();
        assert_eq!(p.unknown_bytes(), 4);
        assert!(p.blocks.is_empty());
        assert_eq!(p.unvisited_bytes(), 8);
        let survey = a.survey_graph(0x1000).unwrap();
        assert!(survey.instructions().next().is_none());
        assert!(x64::decode_typed(&file[start..], 0x1000).is_err());
        let layout = a.relocation_graph(0x1000).unwrap();
        assert!(layout.issues.is_empty());
        let first = &layout.instructions().next().unwrap().instruction;
        assert_eq!(first.mnemonic, name);
        assert!(first.is_system_effect());
    }
}

#[test]
fn exact_lengths_only_no_skip_or_scan_after_an_error() {
    for (bytes, len) in [
        (&[0x0f, 0x21, 0xc0][..], 3),
        (&[0xf3, 0x6c], 2),
        (&[0x66, 0xf3, 0x6d], 3),
        (&[0xf3, 0x66, 0x6f], 3),
        (&[0x0f, 0x32], 2),
    ] {
        assert_eq!(boundary(bytes, 0x1000).unwrap().len, len);
        for n in 0..bytes.len() {
            assert!(boundary(&bytes[..n], 0x1000).is_none());
        }
        let p = analyze(bytes);
        assert_eq!(p.known_count(), 0);
        assert_eq!(p.unknown_bytes(), u32::from(len));
    }
    for invalid in [
        &[0x0f, 0x20, 0x08][..], // memory form
        &[0x0f, 0x22, 0xc8],     // reserved register
        &[0x44, 0x0f, 0x21, 0xc0],
        &[0x66, 0x0f, 0x20, 0xc0],
        &[0xf3, 0xf3, 0x6d],
    ] {
        assert!(boundary(invalid, 0x1000).is_none());
    }
    let p = analyze(&[0x0f, 0x22, 0xc8, 0x90, 0xc3]);
    assert!(p.unknown.is_empty());
    assert_eq!(p.unvisited_bytes(), 12);
    assert_eq!(p.issues.len(), 1);
}

#[test]
fn reject_targets_inside_supported_or_opaque_instructions() {
    // Jump forward to +5 then back to a MOV which overlaps the second JMP.
    let mut bytes = image();
    bytes[fixture::CODE..fixture::CODE + 7]
        .copy_from_slice(&[0xeb, 3, 0x90, 0x48, 0x8b, 0xeb, 0xfc]);
    assert!(
        Analyzer::new(&bytes)
            .unwrap()
            .partial_analysis(0x1000)
            .is_err()
    );
    for code in [
        [0x74, 2, 0x0f, 0x20, 0xc0, 0xc3],
        [0x74, 2, 0x48, 0x8b, 0xc0, 0xc3],
    ] {
        let mut bytes = image();
        bytes[fixture::CODE..fixture::CODE + code.len()].copy_from_slice(&code);
        let a = Analyzer::new(&bytes).unwrap();
        assert!(a.partial_analysis(0x1000).is_err());
    }
}
