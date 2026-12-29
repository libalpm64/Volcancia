use super::*;
#[path = "split_fixture.rs"]
mod pe;

fn put(file: &mut [u8], offset: usize, words: &[u32]) {
    for (i, v) in words.iter().enumerate() {
        file[offset + 4 * i..offset + 4 * i + 4].copy_from_slice(&v.to_le_bytes());
    }
}

fn fixture() -> Vec<u8> {
    let mut file = pe::image();
    put(&mut file, pe::SECTION + 76, &[0xc0000040]);
    put(&mut file, pe::PDATA + 4, &[0x1012]);
    put(&mut file, pe::PDATA + 20, &[0x2070]);
    put(&mut file, 0x440, &[0x19, 0x1020, 0x2080]);
    file[0x470] = 1;
    file.copy_within(pe::PDATA..pe::PDATA + 12, 0x454);
    put(
        &mut file,
        0x480,
        &[0x19930522, 1, 0x20b0, 0, 0, 4, 0x20c0, 40, 0, 1],
    );
    put(&mut file, 0x4b0, &[u32::MAX, 0x1020]);
    put(
        &mut file,
        0x4c0,
        &[0x1000, u32::MAX, 0x1020, u32::MAX, 0x1040, 0, 0x1050, 0],
    );
    put(&mut file, pe::SECTION - 240 + 112 + 5 * 8, &[0x20f0, 12]);
    put(&mut file, 0x4f0, &[0x2000, 12, 0xa088]);
    file[pe::CODE..pe::CODE + 18].copy_from_slice(&[
        0x48, 0x89, 0x05, 0x76, 0x10, 0,
        0, // eight-byte store overlaps FuncInfo from three bytes before
        0x48, 0x8d, 0x15, 0x7a, 0x10, 0, 0, // materialize a pointer to FuncInfo
        0x48, 0x89, 0x01, 0xc3, // unresolved destination
    ]);
    file
}

fn report(bytes: &[u8]) -> Fh3MetadataReport {
    Analyzer::new(bytes).unwrap().fh3_metadata_report().unwrap()
}

#[test]
fn writable_chains_retain_exact_owners_and_explicit_stability_obligations() {
    let bytes = fixture();
    let result = report(&bytes);
    assert!(result.scan_complete, "{:?}", result.scan_limits);
    assert_eq!(result.descriptors.len(), 1);
    let d = &result.descriptors[0];
    assert!(d.writable && d.issues.is_empty(), "{:?}", d.issues);
    assert_eq!(
        d.members
            .iter()
            .map(|m| (m.begin_rva, m.parent_rva, m.root_rva, m.depth))
            .collect::<Vec<_>>(),
        [
            (0x1000, None, 0x1000, 0),
            (0x1040, Some(0x1000), 0x1000, 1),
            (0x1050, Some(0x1040), 0x1000, 2)
        ]
    );
    assert_eq!(
        d.thresholds.iter().map(|s| s.kind).collect::<Vec<_>>(),
        ["root", "external_cleanup", "chained", "chained"]
    );
    assert_eq!(d.write_sites, BTreeSet::from([0x1000]));
    assert_eq!(d.address_sites, BTreeSet::from([0x1007]));
    assert_eq!(d.loader_fields, BTreeSet::from([0x2088]));
    assert!(result.unresolved_writes >= 1);
    assert!(d.obligations.iter().any(|s| s.contains("immutable")));
    let a = Analyzer::new(&bytes).unwrap();
    assert!(
        a.relative_eh_with_switches(a.map().functions[0].range, &mut |_, _, _, _| Ok(()))
            .is_err()
    );
}

#[test]
fn absent_direct_stores_never_prove_stability() {
    let mut bytes = fixture();
    bytes[pe::CODE + 1] = 0x8b; // same address, read instead of store
    put(&mut bytes, 0x4cc, &[0]); // external PC no longer matches predecessor
    let result = report(&bytes);
    let d = &result.descriptors[0];
    assert!(d.write_sites.is_empty() && d.writable);
    assert_eq!(d.thresholds[1].kind, "unresolved");
    assert!(d.obligations.iter().any(|s| s.contains("immutable")));
    bytes[pe::SECTION + 79] = 0x40;
    let readonly = report(&bytes);
    assert!(!readonly.descriptors[0].writable);
    assert!(readonly.descriptors[0].tables.iter().all(|t| t.readonly));
}

#[test]
fn incomplete_and_malformed_inputs_do_not_become_evidence() {
    for (at, word) in [
        (0x484, u32::MAX),
        (0x488, 0x2084),
        (0x498, 0xffff_fffc),
        (0x4b0, 0),
        (0x4c8, 0x1000),
    ] {
        let mut bytes = fixture();
        put(&mut bytes, at, &[word]);
        let d = &report(&bytes).descriptors[0];
        assert!(!d.issues.is_empty(), "{at:#x}");
    }
    let mut bytes = fixture();
    put(&mut bytes, 0x45c, &[0x2070]); // correct begin/end, wrong unwind identity
    let result = report(&bytes);
    assert!(!result.scan_complete && result.skipped_rows >= 2);
    assert_eq!(result.descriptors[0].members.len(), 1);
    let bytes = fixture();
    let a = Analyzer::new(&bytes).unwrap();
    let mut d = report(&bytes).descriptors.remove(0);
    d.tables.clear();
    assert!(inspect(&a, &mut d, &mut 39).is_err());
    assert!(d.tables.is_empty());
}
