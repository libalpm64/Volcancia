//! Exercise the post-call result on a pinned, locally compiled library.
//! No application is loaded. Both implementations link to the same GCC helpers.
use super::*;
use volcanica::sha256;

#[test]
#[ignore = "requires the pinned GCC Zstd O2 ladder build"]
fn frame_header_callers() {
    let dir = tempfile::tempdir().unwrap();
    let work = dir.path();
    let src = Path::new("target/ladder/zstd-O2");
    let image = fs::read(src.join("zstd.exe")).unwrap();
    assert_eq!(
        sha256(&image),
        "84fcdb879ff92e493b2fb19480e366937cde2fb0964fc1c72aa93c399659a826"
    );
    let a = Analyzer::new(&image).unwrap();
    let mut generated = String::from("\n.text\n");
    for (at, name) in [
        (0xa7df0, "ZSTD_estimateDStreamSize_fromFrame"),
        (0xa89b0, "ZSTD_findDecompressedSize"),
        (0xa9870, "ZSTD_getDecompressedSize"),
        (0xa9990, "ZSTD_getFrameContentSize"),
    ] {
        let body = compile_independent(&a, at, 2).unwrap();
        assert!(
            body.stack_writes
                .iter()
                .any(|w| w.callee_rva == Some(0xa99e0) && w.bytes == 48 && w.guard.is_some())
        );
        emit_with_symbols(
            &format!("vc_{name}"),
            &body,
            &[
                (0xa99e0, "ZSTD_getFrameHeader_advanced"),
                (0xa8aa0, "ZSTD_findFrameSizeInfo"),
            ],
            &mut generated,
        );
    }
    let sources = [
        "debug.s",
        "entropy_common.s",
        "error_private.s",
        "fse_decompress.s",
        "xxhash.s",
        "zstd_common.s",
        "huf_decompress.s",
        "zstd_ddict.s",
        "zstd_decompress_block.s",
        "zstd_decompress.s",
    ];
    let mut sources_bytes = Vec::new();
    for file in sources {
        let mut data = fs::read(src.join(file)).unwrap();
        sources_bytes.extend_from_slice(&(data.len() as u64).to_le_bytes());
        sources_bytes.extend_from_slice(&data);
        // Keep the local findFrameSizeInfo symbol in the same translation unit.
        if file == "zstd_decompress.s" {
            data.extend_from_slice(generated.as_bytes());
        }
        fs::write(work.join(file), data).unwrap();
    }
    assert_eq!(
        sha256(&sources_bytes),
        "e25a100b6d132071ce6fde5e9f7fca1430f26e8adb7cc69c445a1b8f5b0c0f95"
    );
    fs::write(
        work.join("check.c"),
        include_str!("../native/conditional_zstd.c"),
    )
    .unwrap();
    let mut args = vec!["-O2", "check.c", "-o", "check.exe"];
    args.extend(sources);
    run(work, Path::new("gcc"), &args);
    run(work, &work.join("check.exe"), &[]);
}
