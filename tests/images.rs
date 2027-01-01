use std::fs;
use std::process::Command;

use volcanica::{ImageMap, unwind::Operation};

const NT: usize = 0x80;
const OPT: usize = NT + 24;
const DIR: usize = OPT + 112;
const SECTIONS: usize = OPT + 240;
const TABLE: usize = 0x400;
const INFO: usize = 0x420;

fn put16(data: &mut [u8], offset: usize, value: u16) {
    data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}

fn put(data: &mut [u8], offset: usize, value: u32) {
    data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

// A PE-shaped parser fixture, never executed. Directory RVAs deliberately differ from file offsets.
fn image() -> Vec<u8> {
    let mut b = vec![0; 0x600];
    b[..2].copy_from_slice(b"MZ");
    put(&mut b, 60, NT as u32);
    b[NT..NT + 4].copy_from_slice(b"PE\0\0");
    put16(&mut b, NT + 4, 0x8664);
    put16(&mut b, NT + 6, 2);
    put16(&mut b, NT + 20, 240);
    put16(&mut b, OPT, 0x20b);
    put(&mut b, OPT + 16, 0x1000);
    put(&mut b, OPT + 56, 0x3000);
    put(&mut b, OPT + 60, 0x200);
    put(&mut b, OPT + 108, 16);
    put(&mut b, DIR + 24, 0x2000);
    put(&mut b, DIR + 28, 12);
    for (at, rva, raw) in [(SECTIONS, 0x1000, 0x200), (SECTIONS + 40, 0x2000, 0x400)] {
        put(&mut b, at + 8, 0x300);
        put(&mut b, at + 12, rva);
        put(&mut b, at + 16, 0x200);
        put(&mut b, at + 20, raw);
    }
    put(&mut b, SECTIONS + 36, 0x6000_0020);
    b[0x200..0x205].copy_from_slice(&[0x53, 0x48, 0x83, 0xec, 0x20]);
    put(&mut b, TABLE, 0x1000);
    put(&mut b, TABLE + 4, 0x1010);
    put(&mut b, TABLE + 8, 0x2020);
    b[INFO..INFO + 8].copy_from_slice(&[1, 5, 2, 0, 5, 0x32, 1, 0x30]);
    b
}

#[test]
fn renamed_sidecar_accepts_only_the_same_legacy_version() {
    let mut map = ImageMap::analyze(&image()).unwrap();
    assert_eq!(map.schema, "volcanica.identity.x64.v1");
    map.schema = "volcanca.identity.x64.v1".into();
    let restored = ImageMap::from_json(&serde_json::to_vec(&map).unwrap()).unwrap();
    assert_eq!(restored.schema, "volcanica.identity.x64.v1");
    map.schema = "volcanca.identity.x64.v2".into();
    assert!(ImageMap::from_json(&serde_json::to_vec(&map).unwrap()).is_err());
}

#[test]
fn map_round_trip_and_half_open_boundaries() {
    let map = ImageMap::analyze(&image()).unwrap();
    assert!(map.findings.is_empty());
    assert_eq!(map.gaps[0].begin_rva, 0x1010);
    assert_eq!(map.gaps[0].end_rva, 0x1200); // excludes zero-fill
    let json = serde_json::to_vec(&map).unwrap();
    let mut loaded = ImageMap::from_json(&json).unwrap();
    assert!(loaded.lookup(0xfff).is_none());
    assert!(loaded.lookup(0x1010).is_none());
    assert_eq!(loaded.lookup(0x100f).unwrap().original_rva, 0x1000);
    let function = loaded.lookup(0x1000).unwrap();
    assert_eq!(function.instructions[1].text, "sub rsp, 0x20");
    assert_eq!(function.unwind.as_ref().unwrap().stack_bytes, 40);
    assert_eq!(loaded.to_rva(0x180001005, 0x180000000), Some(0x1005));
    assert_eq!(loaded.to_rva(0x180003000, 0x180000000), None);
    assert_eq!(loaded.to_rva(1, 2), None);
    loaded.functions[0].original_rva += 1;
    assert!(ImageMap::from_json(&serde_json::to_vec(&loaded).unwrap()).is_err());
}

#[test]
fn odd_slot_padding_and_handler() {
    let mut b = image();
    b[INFO..INFO + 8].copy_from_slice(&[0x19, 1, 1, 0, 1, 0x30, 0xff, 0xff]);
    put(&mut b, INFO + 8, 0x1060);
    let map = ImageMap::analyze(&b).unwrap();
    let u = map.functions[0].unwind.as_ref().unwrap();
    assert!(u.exception_handler && u.termination_handler);
    assert_eq!(u.handler_rva, Some(0x1060));
    assert_eq!(u.codes[0].op, Operation::Push { register: 3 });
}

#[test]
fn chained_entry_saves_and_cycles() {
    let mut b = image();
    b[INFO..INFO + 8].copy_from_slice(&[0x21, 0, 2, 0, 0, 0x34, 2, 0]);
    put(&mut b, INFO + 8, 0x1040);
    put(&mut b, INFO + 12, 0x1060);
    put(&mut b, INFO + 16, 0x2040);
    b[0x440] = 1;
    let map = ImageMap::analyze(&b).unwrap();
    assert!(map.findings.is_empty());
    assert_eq!(
        map.functions[0]
            .unwind
            .as_ref()
            .unwrap()
            .chain
            .unwrap()
            .begin_rva,
        0x1040
    );
    put(&mut b, INFO + 16, 0x2020);
    let map = ImageMap::analyze(&b).unwrap();
    assert!(map.findings[0].reason.contains("cycle"));
}

#[test]
fn v2_epilogue_slots_do_not_consume_prologue_codes() {
    let mut b = image();
    for (prefix, expected) in [([3, 0x16, 0, 6], 0x100d), ([2, 6, 7, 6], 0x1009)] {
        b[INFO..INFO + 4].copy_from_slice(&[2, 5, 4, 0]);
        b[INFO + 4..INFO + 8].copy_from_slice(&prefix);
        b[INFO + 8..INFO + 12].copy_from_slice(&[5, 0x32, 1, 0x30]);
        let map = ImageMap::analyze(&b).unwrap();
        assert!(map.findings.is_empty());
        let u = map.functions[0].unwind.as_ref().unwrap();
        assert_eq!(u.epilogues[0].begin_rva, expected);
        assert_eq!(u.stack_bytes, 40);
    }
    b[INFO + 6] = 0x20;
    assert!(
        ImageMap::analyze(&b).unwrap().findings[0]
            .reason
            .contains("epilogue")
    );
}

#[test]
fn name_aliases_survive_and_forwarders_are_excluded() {
    let mut b = image();
    put(&mut b, DIR, 0x2080);
    put(&mut b, DIR + 4, 0x80);
    for (at, value) in [
        (0x494, 2),
        (0x498, 3),
        (0x49c, 0x20b0),
        (0x4a0, 0x20b8),
        (0x4a4, 0x20c4),
        (0x4b0, 0x1000),
        (0x4b4, 0x20f0),
        (0x4b8, 0x20d0),
        (0x4bc, 0x20d4),
        (0x4c0, 0x20d8),
    ] {
        put(&mut b, at, value);
    }
    put16(&mut b, 0x4c8, 1);
    b[0x4d0..0x4dc].copy_from_slice(b"ABC\0DEF\0GHI\0");
    let map = ImageMap::analyze(&b).unwrap();
    assert_eq!(map.names(0x1000), ["ABC", "DEF"]);
    assert_eq!(map.exports.len(), 1);
}

#[test]
fn bad_metadata_and_unknown_bytes_are_attributed() {
    for (offset, byte, reason) in [
        (INFO, 3, "version"),
        (INFO + 4, 3, "does not end"),
        (0x201, 0x62, "unsupported opcode"),
        (0x201, 0xc5, "unsupported VEX"),
        (INFO + 5, 0x71, "unsupported unwind"),
    ] {
        let mut b = image();
        b[offset] = byte;
        let map = ImageMap::analyze(&b).unwrap();
        assert_eq!(map.findings[0].function_rva, Some(0x1000));
        assert!(
            map.findings[0].reason.contains(reason),
            "{:?}",
            map.findings
        );
    }
    let mut b = image();
    put(&mut b, TABLE + 8, 0x2200);
    assert!(
        ImageMap::analyze(&b).unwrap().findings[0]
            .reason
            .contains("zero-fill")
    );
    put(&mut b, OPT + 108, 0);
    let map = ImageMap::analyze(&b).unwrap();
    assert!(map.functions.is_empty());
    assert!(map.findings[0].reason.contains("no exception directory"));
}

#[test]
fn reject_truncation_overlap_overflow_and_wrong_isa() {
    let b = image();
    for end in 0..b.len() {
        assert!(ImageMap::analyze(&b[..end]).is_err());
    }
    for (at, value) in [
        (60, u32::MAX),
        (NT + 4, 0x0002_aa64),
        (OPT + 108, 17),
        (SECTIONS + 52, 0x1100),
        (SECTIONS + 8, u32::MAX),
        (DIR + 28, 13),
        (DIR + 24, 0xffff_fffc),
    ] {
        let mut bad = b.clone();
        put(&mut bad, at, value);
        assert!(ImageMap::analyze(&bad).is_err());
    }
    let mut overlap = b;
    put(&mut overlap, DIR + 28, 24);
    overlap.copy_within(TABLE..TABLE + 12, TABLE + 12);
    assert!(ImageMap::analyze(&overlap).is_err());
    assert!(
        ImageMap::analyze(b"version https://git-lfs.github.com/spec/v1\n")
            .unwrap_err()
            .to_string()
            .contains("LFS")
    );
}

#[test]
fn sampled_paths_group_by_range_and_preserve_unknown_pcs_and_recursion() {
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("sample.exe");
    let samples = dir.path().join("samples.txt");
    fs::write(&binary, image()).unwrap();
    fs::write(&samples, "1002 1003\n1001 1004\n\n1011 1001\n").unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_volcanica"))
        .arg("stack")
        .arg(binary)
        .args(["--summary", "--input"])
        .arg(samples)
        .output()
        .unwrap();
    assert!(result.status.success());
    let summary = String::from_utf8(result.stdout).unwrap();
    assert!(summary.contains("3 samples   2 paths   1 unresolved"));
    assert!(summary.contains("66.7%  sub_00001000 -> sub_00001000"));
    assert!(summary.contains("33.3%  ?0x1011 -> sub_00001000"));
}

#[test]
fn cli_checks_strict_mode_aslr_return_pcs_and_no_clobber() {
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("sample.exe");
    let map = dir.path().join("sample.json");
    fs::write(&binary, image()).unwrap();
    let cli = || Command::new(env!("CARGO_BIN_EXE_volcanica"));
    let inspect = || {
        cli()
            .arg("inspect")
            .arg(&binary)
            .arg("--map")
            .arg(&map)
            .output()
            .unwrap()
    };
    assert!(inspect().status.success());
    assert!(!inspect().status.success());
    let result = cli()
        .arg("stack")
        .arg(&map)
        .args([
            "--sidecar",
            "--returns",
            "--base",
            "180000000",
            "180001010",
            "180001011",
            "0",
        ])
        .output()
        .unwrap();
    assert!(result.status.success());
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("sub_00001000+0xf"));
    assert!(text.contains("no runtime function"));
    assert!(text.contains("outside image"));
    let mut bad = image();
    bad[INFO] = 7;
    fs::write(&binary, &bad).unwrap();
    let result = cli()
        .arg("inspect")
        .arg(&binary)
        .arg("--strict")
        .output()
        .unwrap();
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stdout).contains("unsupported unwind version"));
    assert_eq!(fs::read(binary).unwrap(), bad);
}

#[cfg(all(target_os = "windows", target_arch = "x86_64"))]
#[test]
fn real_cli_has_analyzable_unwind_data() {
    let bytes = fs::read(env!("CARGO_BIN_EXE_volcanica")).unwrap();
    let map = ImageMap::analyze(&bytes).unwrap();
    assert!(map.functions.len() > 10);
    assert!(
        map.functions
            .iter()
            .any(|f| f.unwind.as_ref().is_some_and(|u| u.stack_bytes > 0))
    );
}

mod control_flow {
    use super::*;
    use volcanica::cfg::{Analyzer, EdgeKind, Evidence, Graph, Origin, Resolution, ScopeAction};
    use volcanica::x64::{Flow, Operand, decode_typed};

    fn program(code: &[u8]) -> Vec<u8> {
        let mut b = image();
        b[INFO + 1..INFO + 8].fill(0);
        put(&mut b, TABLE + 4, 0x1000 + code.len() as u32);
        b[0x200..0x200 + code.len()].copy_from_slice(code);
        b
    }

    mod investigations {
        use super::{Analyzer, program};
        use volcanica::ir::investigation::{Investigation, investigate};

        fn report(bytes: &[u8], focus: &str) -> Investigation {
            let image = program(bytes);
            let a = Analyzer::new(&image).unwrap();
            investigate(&a, 0x1000, focus, None, None, 2000).unwrap()
        }

        #[test]
        fn visits_distinguish_the_same_back_edge_and_selected_register() {
            // The two later trips enter the same block along the same edge.
            let code = [0x31, 0xc0, 0xff, 0xc0, 0x83, 0xf8, 3, 0x75, 0xf9, 0xc3];
            let x = report(&code, "before:1002:eax");
            let g = &x.full["cross_block"]["visit_states"];
            assert_eq!(g["return_rax"]["value"], 3, "{g}");
            assert_eq!(g["return_rax"]["known"], u64::MAX);
            assert_eq!(g["split_branches"], serde_json::json!([0x1007]));
            let mut values = Vec::new();
            for node in g["visits"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|v| v["block"] == 0x1002)
            {
                let bits = &node["selected"]["4098"];
                assert_eq!(bits["known"], u32::MAX);
                values.push(bits["value"].as_u64().unwrap());
            }
            assert_eq!(values, [0, 1, 2]);
            let visits = g["visits"].as_array().unwrap();
            let history: Vec<_> = visits
                .iter()
                .filter(|v| v["block"] == 0x1002)
                .map(|v| v["back_edges"]["4098"].as_str().unwrap())
                .collect();
            assert_eq!(history, ["never", "always", "always"]);
        }

        #[test]
        fn visits_reuse_an_equal_state_without_losing_loop_history() {
            // No counter changes. The same return state has paths with
            // and without a back edge. Termination is not guaranteed.
            let r = report(&[0x85, 0xc9, 0x75, 0xfc, 0xb8, 7, 0, 0, 0, 0xc3], "rax");
            let g = &r.full["cross_block"]["visit_states"];
            assert!(g.get("limit").is_none());
            assert_eq!(g["return_rax"]["value"], 7);
            let ret = g["visits"]
                .as_array()
                .unwrap()
                .iter()
                .find(|v| v["return_rax"].is_object())
                .unwrap();
            assert_eq!(ret["back_edges"]["4096"], "mixed", "{g}");
        }

        #[test]
        fn visits_keep_phi_bytes_from_the_correct_iteration() {
            // The byte at rsp+8 changes on each trip, the byte at rsp+9 survives.
            let code = [
                0x66, 0xc7, 0x44, 0x24, 8, 0, 0x12, 0x0f, 0xb7, 0x44, 0x24, 8, 0x3d, 2, 0x12, 0, 0,
                0x74, 8, 0xfe, 0x44, 0x24, 8, 0x31, 0xc0, 0xeb, 0xec, 0xc3,
            ];
            let r = report(&code, "rax");
            let g = &r.full["cross_block"]["visit_states"];
            let words: Vec<_> = g["visits"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(|v| v["loads"].as_object())
                .flat_map(|loads| loads.values().map(|v| v["value"].as_u64().unwrap()))
                .collect();
            assert_eq!(g["return_rax"]["value"], 0x1202, "{g}");
            assert_eq!(g["return_rax"]["known"], u64::MAX);
            // Each INC also reads its old byte before writing the new one.
            assert_eq!(words, [0x1200, 0, 0x1201, 1, 0x1202]);
        }

        #[test]
        fn visits_preserve_correlated_register_pairs_after_a_join() {
            // (eax,edx) is either (3,2) or (5,4). Both pairs subtract to one.
            let code = [
                0x85, 0xc9, 0x74, 12, 0xb8, 3, 0, 0, 0, 0xba, 2, 0, 0, 0, 0xeb, 10, 0xb8, 5, 0, 0,
                0, 0xba, 4, 0, 0, 0, 0x29, 0xd0, 0xc3,
            ];
            let r = report(&code, "rax");
            let g = &r.full["cross_block"]["visit_states"];
            assert_eq!(g["return_rax"]["known"], u64::MAX, "{g}");
            assert_eq!(g["return_rax"]["value"], 1);
            assert_eq!(
                g["visits"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter(|v| v["return_rax"].is_object())
                    .count(),
                2
            );
        }

        #[test]
        fn visit_limits_and_unknown_calls_suppress_the_return_meet() {
            // The first branch can return immediately, or keep incrementing.
            let a = report(
                &[
                    0x31, 0xc0, 0x85, 0xc9, 0x74, 4, 0xff, 0xc0, 0xeb, 0xf8, 0xc3,
                ],
                "rax",
            );
            let g = &a.full["cross_block"]["visit_states"];
            assert_eq!(g["limit"], "states_per_block");
            assert!(g["return_rax"].is_null());
            let b = report(
                &[
                    0x85, 0xc9, 0x74, 7, 0xb8, 7, 0, 0, 0, 0xeb, 2, 0xff, 0xd2, 0xc3,
                ],
                "rax",
            );
            let g = &b.full["cross_block"]["visit_states"];
            assert_eq!(g["stops"], 1, "{g}");
            assert!(g["return_rax"].is_null());
            assert!(
                g["visits"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v["stop"] == "unknown_transfer" && v["next"] == serde_json::json!([]))
            );
        }

        #[test]
        fn condition_first_visit_and_back_edge_separately() {
            // The loop executes exactly once. Only the second store
            // can reach the indirect operand on an exiting visit.
            let mut code = [
                0x48, 0x89, 0x4c, 0x24, 0x28, 0xb8, 1, 0, 0, 0, 0x85, 0xc0, 0x74, 9, 0x48, 0x89,
                0x54, 0x24, 0x28, 0x31, 0xc0, 0xeb, 0xf3, 0xff, 0x54, 0x24, 0x28, 0xc3,
            ];
            let x = report(&code, "rax");
            let slot = &x.full["cross_block"]["indirect"][0]["slot"];
            assert_eq!(
                slot["possible_store_sites"],
                serde_json::json!(["0x1000", "0x100e"])
            );
            assert_eq!(slot["after_branch_checks"], serde_json::json!(["0x100e"]));
            assert_eq!(slot["excluded_edge_pairs"].as_array().unwrap().len(), 1);
            // A first visit with EAX zero exits immediately. The back edge
            // is locally consistent with exit but no path can reach its store.
            code[6] = 0;
            let x = report(&code, "rax");
            assert_eq!(
                x.full["cross_block"]["indirect"][0]["slot"]["after_branch_checks"],
                serde_json::json!(["0x1000"])
            );
            assert_eq!(
                x.full["cross_block"]["indirect"][0]["slot"]["writer_changes"][0]["arms"][0]["known_branch_taken"],
                true
            );
        }

        #[test]
        fn reload_and_cancel_same_slice_before_an_address_use() {
            let mut code = [
                0x83, 0xe2, 2, // and edx,2
                0x48, 0x89, 0x54, 0x24, 0x28, // mov [rsp+28],rdx
                0x66, 0x2b, 0x54, 0x24, 0x28, // sub dx,[rsp+28]
                0x48, 0x09, 0xca, // or rdx,rcx
                0x48, 0x89, 0x54, 0x24, 0x30, // mov [rsp+30],rdx
                0x48, 0x8b, 0x44, 0x24, 0x30, 0xc3,
            ];
            let known = report(&code, "after:1008:dx");
            assert_eq!(
                known.full["cross_block"]["known_bits"]["0x1008"]["known"],
                65535
            );
            let x = report(&code, "before:101a:rax");
            let trace = &x.full["cross_block"]["word_traces"]["0x101a"];
            assert_eq!(trace["stop"], "block_input_or_call");
            assert_eq!(trace["chain"].as_array().unwrap().len(), 3);
            code[12] = 0x29;
            let shifted = report(&code, "after:1008:dx");
            assert_ne!(
                shifted.full["cross_block"]["known_bits"]["0x1008"]["known"],
                65535
            );
        }

        #[test]
        fn loop_copies_and_indirect_slots_are_independent_of_path_cuts() {
            // Save RCX, seed a pointer slot and optionally replace it in
            // the loop. The call's post-state must stay independent.
            let mut code = [
                0x48, 0x89, 0x4c, 0x24, 0x28, 0x48, 0x89, 0x54, 0x24, 0x30, 0x85, 0xc0, 0x74, 9,
                0x4c, 0x89, 0x44, 0x24, 0x30, 0xff, 0xc8, 0xeb, 0xf3, 0x48, 0x8b, 0x4c, 0x24, 0x28,
                0xff, 0x54, 0x24, 0x30, 0x48, 0x83, 0x38, 0, 0xc3,
            ];
            let x = report(&code, "rax");
            let links = &x.full["cross_block"];
            let s = &links["indirect"][0];
            assert_eq!(s["register_copies"]["rcx"]["form"], "entry.rcx");
            assert_eq!(
                s["slot"]["possible_store_sites"],
                serde_json::json!(["0x1005", "0x100e"])
            );
            assert_eq!(s["slot"]["all_bytes_accounted_for"], true);
            assert_eq!(
                s["continuation_direct_accesses"][0]["address_register"],
                "rax"
            );
            assert_eq!(
                links["selected"]["0x1024"]["form"],
                "after_call(0x101c).rax"
            );
            assert_eq!(x.full["status"], "unresolved");
            assert_eq!(
                x.compact["cross_block"]["indirect"]["target_verified"],
                false
            );
            // A one-byte overlap is enough to invalidate the full RCX proof.
            code[18] = 0x2f;
            let x = report(&code, "before:101c:rcx");
            assert!(x.full["cross_block"]["selected"]["0x101c"].is_null());
            let x = report(&code, "before:101c:cl");
            assert_eq!(
                x.full["cross_block"]["selected"]["0x101c"]["form"],
                "extract(entry.rcx, 0, 8)"
            );
            // A possible alias on the back edge must block both proofs.
            code[14..19].copy_from_slice(&[0x4c, 0x89, 0x00, 0x90, 0x90]);
            let x = report(&code, "before:101c:rcx");
            let site = &x.full["cross_block"]["indirect"][0];
            assert!(site["register_copies"]["rcx"].is_null());
            assert_eq!(site["slot"]["all_bytes_accounted_for"], false);
        }

        #[test]
        fn post_call_read_can_set_flags_without_changing_the_return() {
            // call rcx / cmp qword ptr [rax],0 / mov rbx,rax / ret
            let result = report(
                &[0xff, 0xd1, 0x48, 0x83, 0x38, 0, 0x48, 0x89, 0xc3, 0xc3],
                "rax",
            );
            let path = &result.full["cross_block"]["indirect"][0]["post_call"]["paths"][0];
            assert_eq!(result.full["status"], "unresolved");
            let out = &path["outputs"];
            assert_eq!(out["rax"]["form"], "post.rax");
            assert_eq!(out["rbx"]["form"], "post.rax");
            let read = &path["accesses"][0];
            assert_eq!(read["address"]["form"], "post.rax");
            assert_eq!(read["bits"], 64);
            assert_eq!(
                read["output_bits_from_read"],
                serde_json::json!({
                    "pf":"0xff","sf":"0x8000000000000000","zf":"0xffffffffffffffff"
                })
            );
            assert_eq!(read["guard_edges"], serde_json::json!([]));
            for flag in ["af", "cf", "of"] {
                assert_eq!(out[flag]["constant"], 0);
            }
            assert_eq!(
                result.compact["cross_block"]["indirect"]["post_call"]["reads"],
                1
            );
        }

        #[test]
        fn post_call_guards_and_joins_keep_their_own_values() {
            // Branch on the read and rejoin with a different RAX on each arm.
            let code = [
                0xff, 0xd1, 0x48, 0x83, 0x38, 0, 0x74, 7, 0xb8, 7, 0, 0, 0, 0xeb, 5, 0xb8, 9, 0, 0,
                0, 0xc3,
            ];
            let result = report(&code, "rax");
            let post = &result.full["cross_block"]["indirect"][0]["post_call"];
            let paths = post["paths"].as_array().unwrap();
            assert_eq!(paths.len(), 2, "{post}");
            for path in paths {
                let g = &path["guards"][0];
                assert_eq!(path["accesses"][0]["guard_edges"][0], g["edge"]);
                assert_eq!(
                    path["outputs"]["rax"]["constant"],
                    if g["when"] == true { 9 } else { 7 }
                );
            }
            assert_eq!(
                result.compact["cross_block"]["indirect"]["post_call"]["paths"],
                2
            );
        }

        #[test]
        fn post_call_memory_starts_fresh_and_requires_all_lanes() {
            // A store before the call cannot determine a read after it.
            let before = report(
                &[
                    0x48, 0x89, 0x4c, 0x24, 8, 0xff, 0xd1, 0x48, 0x8b, 0x44, 0x24, 8, 0xc3,
                ],
                "rax",
            )
            .full;
            let path = &before["cross_block"]["indirect"][0]["post_call"]["paths"][0];
            assert_eq!(path["accesses"][0]["address"]["relative_to"], "post.rsp");
            assert_eq!(path["accesses"][0]["address"]["offset"], 8);
            assert!(
                path["outputs"]["rax"]["form"]
                    .as_str()
                    .unwrap()
                    .starts_with("read@")
            );
            for overwrite in [false, true] {
                let mut code = vec![0xff, 0xd1, 0x48, 0x89, 0x4c, 0x24, 8];
                if overwrite {
                    code.extend([0xc6, 0x44, 0x24, 10, 0]);
                }
                code.extend([0xeb, 0, 0x48, 0x8b, 0x44, 0x24, 8, 0xc3]);
                let full = report(&code, "rax").full;
                let p = &full["cross_block"]["indirect"][0]["post_call"]["paths"][0];
                let effects = p["accesses"].as_array().unwrap();
                let load = effects.last().unwrap();
                assert_eq!(load["kind"], "read");
                assert_eq!(load["forwarded_from"] == effects[0]["ssa"], !overwrite);
                assert_eq!(p["outputs"]["rax"]["form"] == "post.rcx", !overwrite);
            }
        }

        #[test]
        fn post_call_stores_and_addresses_remain_observable() {
            // rdx = [rax] / [rcx] = rdx / rax = [rdx]
            let full = report(
                &[
                    0xff, 0xd1, 0x48, 0x8b, 0x10, 0x48, 0x89, 0x11, 0x48, 0x8b, 0x02, 0xc3,
                ],
                "rax",
            )
            .full;
            let accesses = &full["cross_block"]["indirect"][0]["post_call"]["paths"][0]["accesses"];
            assert_eq!(accesses[0]["later_uses"][0]["as"], "value");
            assert_eq!(accesses[0]["later_uses"][1]["as"], "address");
            assert_eq!(accesses[0]["later_uses"][1]["ssa"], accesses[2]["ssa"]);
            assert_eq!(accesses[1]["kind"], "write");
        }

        #[test]
        fn post_call_analysis_stops_at_another_call_or_a_cycle() {
            let twice = report(&[0xff, 0xd1, 0xff, 0xd2, 0xc3], "rax").full;
            let sites = &twice["cross_block"]["indirect"];
            assert_eq!(
                sites[0]["post_call"]["stops"][0]["reason"],
                "unknown_transfer"
            );
            assert_eq!(sites[0]["post_call"]["paths"], serde_json::json!([]));
            assert_eq!(
                sites[1]["post_call"]["paths"][0]["outputs"]["rax"]["form"],
                "post.rax"
            );
            let cyclic = report(&[0xff, 0xd1, 0x85, 0xc0, 0x75, 0xfc, 0xc3], "rax").full;
            let post = &cyclic["cross_block"]["indirect"][0]["post_call"];
            assert_eq!(post["paths"].as_array().unwrap().len(), 1);
            assert_eq!(post["stops"][0]["reason"], "cycle");
        }

        #[test]
        fn relevant_call_and_independent_overwrite() {
            // A continuation is structurally visible. The previous RAX
            // cannot silently flow through the unmodeled call.
            let open = report(&[0xff, 0xd1, 0xc3], "rax").full;
            assert_eq!(open["status"], "unresolved");
            assert_eq!(open["cases"][0]["requires"]["rva"], "0x1000");
            assert_eq!(open["nodes"][0]["op"], "boundary rax");
            let local = report(&[0xff, 0xd1, 0xb8, 7, 0, 0, 0, 0xc3], "eax").full;
            assert_eq!(local["status"], "conditional");
            assert_eq!(local["cases"][0]["form"], "u32(7)");
            assert_eq!(local["cases"][0]["blockers"].as_array().unwrap().len(), 0);
            let before = report(&[0x48, 0x89, 0x4c, 0x24, 8, 0xff, 0xd1, 0xc3], "write:1000").full;
            assert_eq!(before["status"], "symbolic");
            assert_eq!(before["cases"][0]["form"], "entry.rcx");
            assert_eq!(before["cases"][0]["destination"], "entry.rsp + 0x8");
            assert_eq!(before["context"]["frontiers"], 1);
        }

        #[test]
        fn different_writers_and_omitted_nodes() {
            // Each branch has a different writer at the same frame offset.
            let bytes = [
                0x48, 0x89, 0x4c, 0x24, 8, 0x85, 0xd2, 0x74, 5, 0x48, 0x89, 0x54, 0x24, 8, 0x48,
                0x8b, 0x44, 0x24, 8, 0xc3,
            ];
            let report = report(&bytes, "rax");
            let cases = report.full["cases"].as_array().unwrap();
            assert_eq!(cases.len(), 2);
            assert_eq!(cases[0]["form"], "entry.rcx");
            assert_eq!(cases[1]["form"], "entry.rdx");
            assert_ne!(
                cases[0]["guards"][0]["taken"],
                cases[1]["guards"][0]["taken"]
            );
            assert!(serde_json::to_vec(&report.compact).unwrap().len() <= 4000);
            assert_eq!(
                report.compact["omitted_nodes"].as_u64().unwrap() as usize
                    + report.compact["evidence"].as_array().unwrap().len(),
                report.full["nodes"].as_array().unwrap().len()
            );
        }

        #[test]
        fn partial_overwrites_and_call_barriers() {
            let mixed = report(
                &[
                    0x48, 0x89, 0x4c, 0x24, 8, // save RCX
                    0x88, 0x54, 0x24, 9, // overwrite only byte 1 with DL
                    0x48, 0x8b, 0x44, 0x24, 8, 0xc3,
                ],
                "rax",
            )
            .full;
            assert_eq!(mixed["status"], "symbolic");
            let load = mixed["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|n| n["op"] == "load")
                .unwrap();
            assert_eq!(load["inputs"].as_array().unwrap().len(), 3);
            for (i, b) in load["byte_sources"].as_array().unwrap().iter().enumerate() {
                assert_eq!(b["writer"], load["inputs"][if i == 1 { 2 } else { 1 }]);
                assert_eq!(b["offset"], if i == 1 { 0 } else { i });
            }
            assert!(load["form"].as_str().unwrap().starts_with("le64("));
            for mid in [
                vec![0xff, 0xd2],
                vec![0x48, 0x89, 0x11],
                vec![0x0f, 0xae, 0xe8],
                vec![0xf0, 0x01, 0x14, 0x24], // LOCK ADD [rsp],edx
            ] {
                let mut bytes = vec![0x48, 0x89, 0x4c, 0x24, 8];
                bytes.extend(mid);
                bytes.extend([0x48, 0x8b, 0x44, 0x24, 8, 0xc3]);
                let r = report(&bytes, "rax");
                assert_eq!(r.full["status"], "unresolved");
                assert_ne!(r.full["cases"][0]["form"], "entry.rcx");
                let read = r.full["nodes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|n| n["op"] == "load")
                    .unwrap();
                assert!(
                    read["byte_sources"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .all(|v| v.is_null())
                );
            }
        }

        #[test]
        fn partial_word_preserves_the_one_known_writer_across_rsp_adjustments() {
            let r = report(
                &[
                    0x88, 0x54, 0x24, 9, // mov [rsp+9],dl
                    0x48, 0x83, 0xec, 8, 0x0f, 0xb7, 0x44, 0x24, 16, 0x48, 0x83, 0xc4, 8, 0xc3,
                ],
                "eax",
            )
            .full;
            let load = r["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|n| n["op"] == "load")
                .unwrap();
            assert_eq!(r["status"], "unresolved");
            assert_eq!(load["slot"], 8);
            assert!(load["byte_sources"][0].is_null());
            assert!(load["byte_sources"][1]["writer"].is_string());
            assert!(load["form"].as_str().unwrap().starts_with("le16(?, "));
        }

        #[test]
        fn branch_flags_follow_actual_reads_and_incoming_definitions() {
            // CMP ECX,EDX. The unconditional jump forces a block parameter.
            for (jcc, names) in [
                (0x70, vec!["of"]),
                (0x72, vec!["cf"]),
                (0x74, vec!["zf"]),
                (0x76, vec!["cf", "zf"]),
                (0x78, vec!["sf"]),
                (0x7a, vec!["pf"]),
                (0x7c, vec!["sf", "of"]),
                (0x7e, vec!["zf", "sf", "of"]),
            ] {
                for op in [jcc, jcc + 1] {
                    let r = report(&[0x39, 0xd1, 0xeb, 0, op, 1, 0xc3, 0xc3], "branch:1004").full;
                    assert!(r["branch"]["loop"].is_null());
                    assert_eq!(r["branch"]["flags"].as_array().unwrap().len(), names.len());
                    for name in &names {
                        let id = &r["cases"][0]["flag_sources"][name];
                        assert!(id.is_string());
                        assert!(
                            r["nodes"]
                                .as_array()
                                .unwrap()
                                .iter()
                                .any(|n| n["id"] == *id && n["rva"] == "0x1000")
                        );
                    }
                }
            }
            // INC redefines ZF but preserves the carry of CMP.
            let r = report(
                &[0x39, 0xd1, 0xff, 0xc1, 0x76, 1, 0xc3, 0xc3],
                "branch:1004",
            )
            .full;
            let src = &r["cases"][0]["flag_sources"];
            assert!(src["cf"].as_str().unwrap().contains(".i1000."));
            assert!(src["zf"].as_str().unwrap().contains(".i1002."));
        }

        #[test]
        fn loop_reload_keeps_an_earlier_byte_version_and_replaces_the_other() {
            // Store a word once, then change only its low byte per iteration.
            // JE reads the comparison's ZF. A separate DEC / JNE bounds the loop.
            let r = report(
                &[
                    0x66, 0x89, 0x54, 0x24, 8, // 1000  mov [rsp+8],dx
                    0x88, 0x4c, 0x24, 8, // 1005  mov [rsp+8],cl
                    0x0f, 0xb7, 0x44, 0x24, 8, // 1009  movzx eax,word [rsp+8]
                    0x66, 0x3d, 1, 1, // 100e  cmp ax,0x101
                    0x74, 4, 0xff, 0xc9, 0x75, 0xed, 0xc3,
                ],
                "branch:1012",
            );
            assert_eq!(r.full["branch"]["loop"]["header"], "0x1005");
            assert_eq!(r.full["branch"]["flags"][0], "zf");
            let cases = serde_json::json!({
                "image_sha256":r.full["subject"]["image_sha256"],"entry_rva":0x1000,"branch_rva":0x1012,
                "cases":[{"name":"retain high","registers":{"rcx":3,"rdx":256}}]
            });
            let out = r
                .branch_replay(&serde_json::to_vec(&cases).unwrap())
                .unwrap();
            let events = out["cases"][0]["events"].as_array().unwrap();
            assert_eq!(events.len(), 3);
            for (i, e) in events.iter().enumerate() {
                let load = &e["loads"][0];
                assert_eq!(load["bytes"][0]["value"], 3 - i);
                assert_eq!(load["bytes"][0]["writer"]["rva"], "0x1005");
                assert_eq!(load["bytes"][0]["writer"]["visit"], e["visit"]);
                assert_eq!(load["bytes"][1]["writer"]["visit"], 1);
                assert_eq!(load["bytes"][1]["writer"]["rva"], "0x1000");
                assert_eq!(load["bytes"][1]["writer"]["offset"], 1);
                assert_eq!(e["taken"], i == 2);
            }
        }

        #[test]
        fn branch_cases_keep_unknown_flags_and_limits_separate() {
            use serde_json::json;
            let replay = |r: Investigation, site: u32, cases: serde_json::Value| {
                let input = json!({"entry_rva":0x1000,"image_sha256":r.full["subject"]["image_sha256"],
                    "branch_rva":site,"cases":cases});
                r.branch_replay(&serde_json::to_vec(&input).unwrap())
                    .unwrap()
            };
            // TEST clears CF and OF and leaves AF undefined. A supplied
            // concrete AF must never turn partial agreement into a pass.
            let r = report(&[0x85, 0xc9, 0x7a, 1, 0xc3, 0xc3], "branch:1002");
            let out = replay(
                r,
                0x1002,
                json!([
                    {"name":"unknown","registers":{}},
                    {"name":"partial","registers":{"rcx":3},"observed":[{"flags":{"af":0},"loads":{},"taken":true}]}
                ]),
            );
            assert_eq!(out["cases"][0]["stop"]["kind"], "unknown_condition");
            assert_eq!(out["cases"][1]["comparison"], "partial");
            let flags = &out["cases"][1]["events"][0]["flags"];
            assert_eq!(flags["pf"], 1);
            assert!(flags["af"].is_null());
            // ROR by two explicitly leaves OF undefined, even with a known ECX.
            let r = report(&[0xc1, 0xc9, 2, 0x70, 1, 0xc3, 0xc3], "branch:1003");
            assert_eq!(r.full["status"], "unresolved");
            let out = replay(
                r,
                0x1003,
                json!([{"name":"undefined","registers":{"rcx":1}}]),
            );
            assert_eq!(out["cases"][0]["stop"]["kind"], "unknown_condition");
            assert_eq!(out["cases"][0]["events"], json!([]));
            // DEC ECX / JNE back to entry. Distinguish a bound from a bypass.
            let r = report(&[0xff, 0xc9, 0x75, 0xfc, 0xc3], "branch:1002");
            assert_eq!(r.full["branch"]["loop"]["header"], "0x1000");
            let out = replay(
                r,
                0x1002,
                json!([
                    {"name":"too long","registers":{"rcx":0}},
                    {"name":"too many events","registers":{"rcx":65}},
                    {"name":"two","registers":{"rcx":2}}
                ]),
            );
            assert_eq!(out["cases"][0]["stop"]["kind"], "step_limit");
            assert_eq!(out["cases"][1]["stop"]["kind"], "trace_limit");
            assert_eq!(out["cases"][2]["events"][1]["iteration"], 2);
            assert_eq!(out["cases"][2]["comparison"], "unobserved");
        }

        #[test]
        fn only_join_equivalent_paths() {
            // The same two paths with a different zero test. Subtracting
            // a third field need not preserve the result when field B is zero.
            let layout =
                serde_json::from_str(include_str!("../examples/checkout-layout.json")).unwrap();
            for offset in [4, 8] {
                let code = program(&[
                    0x8b, 1, 0x8b, 0x51, 4, 0x85, 0xd2, 0x74, 3, 0x2b, 0x41, offset, 0xc3,
                ]);
                let a = Analyzer::new(&code).unwrap();
                let r = investigate(&a, 0x1000, "eax", None, Some(&layout), 2000).unwrap();
                assert_eq!(r.full["cases"].as_array().unwrap().len(), 2);
                assert_eq!(r.full["derived"].is_object(), offset == 4);
            }
        }

        #[test]
        fn carry_and_overflow_have_distinct_projection_rules() {
            let ror = |count| report(&[0x48, 0xc1, 0xc8, count, 0xc3], "of").full;
            for count in [1, 65] {
                let full = ror(count);
                assert_eq!(full["status"], "symbolic");
                assert!(full["cases"][0]["blockers"].as_array().unwrap().is_empty());
            }
            assert_eq!(ror(0)["cases"][0]["form"], "entry.of");
            assert_eq!(ror(2)["cases"][0]["form"], "undefined");
            assert_eq!(ror(2)["status"], "unresolved");
            // Unverified call, then a memory comparison against zero. CF
            // depends on completion, but no particular byte value is needed.
            let code = [0xff, 0xd1, 0x48, 0x83, 0x38, 0, 0xc3];
            let cf = report(&code, "cf").full;
            assert_eq!(cf["status"], "conditional");
            assert_eq!(cf["cases"][0]["form"], "0");
            assert_eq!(report(&code, "zf").full["status"], "unresolved");
        }

        #[test]
        fn carry_projections_stop_on_arbitrary_bytes_and_calls() {
            // Saving DL is insufficient to prove the upper seven bits zero.
            let raw = report(
                &[0x88, 0x54, 0x24, 8, 0x9f, 0x0a, 0x64, 0x24, 8, 0x9e, 0xc3],
                "cf",
            )
            .carry
            .unwrap();
            assert_eq!(raw["restores"][0]["kind"], "unresolved");
            let closed = report(
                &[
                    0x0f, 0x92, 0x44, 0x24, 8, 0xff, 0xd1, 0x9f, 0x80, 0xe4, 0xfe, 0x0a, 0x64,
                    0x24, 8, 0x9e, 0xc3,
                ],
                "cf",
            )
            .carry
            .unwrap();
            assert_eq!(closed["restores"][0]["kind"], "unresolved");
            assert!(closed["restores"][0]["loads"][0]["store_rva"].is_null());
            // SBB with identical registers materializes zero or all ones.
            let masks = report(&[0x48, 0x39, 0xd1, 0x19, 0xc0, 0xc3], "cf")
                .carry
                .unwrap();
            assert_eq!(masks["summary"]["roles"]["borrow_mask"], 1);
            assert_eq!(masks["consumers"][0]["producer"]["op"], "cmp");
        }

        #[test]
        fn repeated_blocks_do_not_bind_the_last_occurrence() {
            use volcanica::ir::investigation::observation::{Replay, Sample};
            // Two visits to the same load. A static definition cannot identify
            // which occurrence an observation would belong to.
            let image = program(&[0xba, 2, 0, 0, 0, 0x8b, 1, 0xff, 0xca, 0x75, 0xfa, 0xc3]);
            let a = Analyzer::new(&image).unwrap();
            let layout = serde_json::from_value(serde_json::json!({"register":"rcx","fields":[
                {"offset":0,"bits":32,"name":"reading"}]}))
            .unwrap();
            let g = investigate(&a, 0x1000, "eax", None, Some(&layout), 2000).unwrap();
            let sample = Sample {
                image_sha256: &a.map().sha256,
                entry_rva: 0x1000,
                trace_sha256: &volcanica::sha256(b"loop"),
                event: 2,
                object: 1,
                allocated: 1,
                released: 3,
                ptr: 0x10000,
                bytes: &7u32.to_le_bytes(),
                known: &[255; 4],
                observed_eax: 7,
            };
            let layer = Replay::new(&g).unwrap().apply(&sample).unwrap();
            assert_eq!(layer["comparison"], "matched");
            assert_eq!(layer["selection"], "ambiguous");
            assert!(layer["selected"].is_null());
            assert!(layer["values"].as_object().unwrap().is_empty());
        }

        #[test]
        fn loops_are_bounded_and_bad_queries_fail() {
            let bytes = program(&[0x90, 0x48, 0xff, 0xc9, 0x75, 0xfb, 0x48, 0x89, 0xc8, 0xc3]);
            let a = Analyzer::new(&bytes).unwrap();
            let inspect = |focus| investigate(&a, 0x1000, focus, None, None, 2000);
            let r = inspect("rax").unwrap();
            assert_eq!(r.full["status"], "bounded");
            assert!(
                !r.full["limits"]["path_limits"]
                    .as_array()
                    .unwrap()
                    .is_empty()
            );
            assert!(inspect("write:1000").is_err());
            assert!(inspect("nosuchregister").is_err());
        }
    }

    fn walk(code: &[u8]) -> Graph {
        let b = program(code);
        let analyzer = Analyzer::new(&b).unwrap();
        let g = analyzer.at(0x1000).unwrap();
        let mut covered = vec![0; code.len()];
        for block in &g.blocks {
            let mut pc = block.begin_rva;
            for loc in &block.instructions {
                assert_eq!(loc.rva, pc);
                pc += u32::from(loc.instruction.len);
            }
            assert_eq!(pc, block.end_rva);
            for at in block.begin_rva..pc {
                covered[(at - 0x1000) as usize] += 1;
            }
        }
        for span in &g.unvisited {
            for at in span.begin_rva..span.end_rva {
                covered[(at - 0x1000) as usize] += 1;
            }
        }
        assert!(covered.iter().all(|&n| n == 1));
        for edge in g.edges().filter(|e| e.resolution == Resolution::Block) {
            assert!(
                g.blocks
                    .iter()
                    .any(|b| Some(i64::from(b.begin_rva)) == edge.target_rva)
            );
        }
        g
    }

    #[test]
    fn backward_split_recursion_and_unreachable_padding() {
        // nop, nop, jne -3, ret, padding
        let g = walk(&[0x90, 0x90, 0x75, 0xfd, 0xc3, 0x62]);
        assert_eq!(g.blocks.len(), 3);
        assert_eq!(g.blocks[0].edges[0].kind, EdgeKind::Fallthrough);
        assert_eq!(g.blocks[1].edges[0].target_rva, Some(0x1001));
        assert_eq!(g.blocks[1].edges[1].target_rva, Some(0x1004));
        assert_eq!(g.unvisited_bytes(), 1);
        assert!(g.issues.is_empty());
        let g = walk(&[0xe8, 0xfb, 0xff, 0xff, 0xff, 0xc3]);
        assert_eq!(g.call_ending_at(0x1005).unwrap().target_rva, Some(0x1000));
        assert_eq!(g.blocks[0].edges[1].kind, EdgeKind::Continuation);
        assert_eq!(g.instructions().count(), 2);
    }

    #[test]
    fn unknown_encoding_or_overlap_stops_only_the_affected_path() {
        let g = walk(&[0x75, 0x02, 0x62, 0xcc, 0xc3]);
        assert_eq!(g.issues[0].at_rva, 0x1002);
        assert_eq!(g.instructions().count(), 2);
        assert_eq!(g.unvisited_bytes(), 2);
        assert_eq!(g.blocks[0].edges[1].resolution, Resolution::Undecoded);
        let into_middle = walk(&[0x48, 0x89, 0xc1, 0xeb, 0xfc]);
        assert!(into_middle.issues[0].reason.contains("inside"));
        assert_eq!(into_middle.unresolved_edges(), 1);
        let later_overlap = walk(&[0xeb, 2, 0x48, 0x89, 0xeb, 0xfc]);
        assert!(later_overlap.issues[0].reason.contains("overlaps"));
        assert_eq!(later_overlap.instructions().count(), 2);
        let short = walk(&[0xe9, 0, 0, 0]);
        assert_eq!(short.unvisited_bytes(), 4);
        assert!(short.issues[0].reason.contains("truncated"));
    }

    #[test]
    fn jumps_calls_and_exits_remain_distinct() {
        let g = walk(&[0xff, 0xd0, 0xff, 0xe0, 0x90]);
        assert_eq!(
            g.call_ending_at(0x1002).unwrap().resolution,
            Resolution::Indirect
        );
        assert!(g.call_ending_at(0x1004).is_none());
        assert_eq!(g.blocks[1].edges.len(), 1);
        assert_eq!(g.blocks[1].edges[0].kind, EdgeKind::Jump);
        assert_eq!(g.unvisited_bytes(), 1);
        assert_eq!(
            walk(&[0xeb, 0x10]).blocks[0].edges[0].resolution,
            Resolution::ExecutableGap
        );
        assert_eq!(
            walk(&[0x90]).blocks[0].edges[0].resolution,
            Resolution::RangeEnd
        );
        let g = walk(&[0xe9, 0xfa, 0xef, 0xff, 0xff]);
        assert_eq!(g.blocks[0].edges[0].target_rva, Some(-1));
        assert_eq!(g.blocks[0].edges[0].resolution, Resolution::Invalid);
        for code in [
            &[0x0f, 0x0b, 0x90][..],
            &[0xcc, 0x90],
            &[0xc2, 0x10, 0, 0x90],
        ] {
            let g = walk(code);
            assert_eq!(g.unvisited_bytes(), 1);
            assert_eq!(g.edges().count(), 0);
        }
    }

    #[test]
    fn typed_operands_include_encoded_widths_and_effective_addresses() {
        let inst = decode_typed(&[0x4f, 0x8b, 0x54, 0xe5, 0x80], 0).unwrap();
        assert_eq!(
            inst.operands[1],
            Operand::Memory {
                address_bits: 64,
                base: Some("r13"),
                index: Some("r12"),
                scale: 8,
                segment: None,
                bits: 64,
                displacement: -128
            }
        );
        let inst = decode_typed(&[0x83, 0xc0, 0xff], 0).unwrap();
        assert_eq!(
            inst.operands[1],
            Operand::Immediate {
                raw: 255,
                encoded_bits: 8,
                sign_extended: true
            }
        );
        let inst = decode_typed(&[0xe9, 0x10, 0, 0, 0], u32::MAX).unwrap();
        assert_eq!(inst.direct_target(), Some(i64::from(u32::MAX) + 21));
        assert_eq!(inst.flow, Flow::Jump);
        assert!(decode_typed(&[0xf0, 0x01, 0xc1], 0).is_err());
        assert!(decode_typed(&[0x66; 16], 0).is_err());
        for (bytes, expected) in [
            (&[0xf0, 0x0f, 0xc1, 0x08][..], "lock xadd [rax], ecx"),
            (&[0x65, 0x67, 0x48, 0x8b, 0], "mov rax, gs:[eax]"),
            (&[0x0f, 0xb6, 0x01], "movzx eax, byte ptr [rcx]"),
            (&[0x66, 0xf3, 0xab], "rep stosw"),
            (&[0x66, 0x0f, 0x6c, 0xc0], "punpcklqdq xmm0, xmm0"),
            (&[0xdb, 0x28], "fld tbyte ptr [rax]"),
            (&[0x66, 0x81, 0xff, 1, 0], "cmp di, 0x1"),
        ] {
            assert_eq!(decode_typed(bytes, 0).unwrap().to_string(), expected);
            for i in 0..bytes.len() {
                assert!(decode_typed(&bytes[..i], 0).is_err());
            }
        }
    }

    #[test]
    fn import_slot_is_an_annotation_and_never_a_branch_target() {
        let mut b = program(&[0xff, 0x15, 0xfa, 0x10, 0, 0, 0xc3]);
        put(&mut b, DIR + 8, 0x2050);
        put(&mut b, DIR + 12, 40);
        put(&mut b, 0x450, 0x2080);
        put(&mut b, 0x45c, 0x20a0);
        put(&mut b, 0x460, 0x2100);
        put(&mut b, 0x480, 0x20b0);
        b[0x488..0x490].copy_from_slice(&0x8000_0000_0000_000bu64.to_le_bytes());
        b[0x4a0..0x4a6].copy_from_slice(b"x.dll\0");
        b[0x4b2..0x4b7].copy_from_slice(b"Read\0");
        let analyzer = Analyzer::new(&b).unwrap();
        assert_eq!(analyzer.imports()[&0x2100], "x.dll!Read");
        assert_eq!(analyzer.imports()[&0x2108], "x.dll!#11");
        let g = analyzer.at(0x1003).unwrap();
        let call = g.call_ending_at(0x1006).unwrap();
        assert_eq!(call.slot_rva, Some(0x2100));
        assert_eq!(call.target_rva, None);
        assert_eq!(call.resolution, Resolution::Indirect);
        use volcanica::ir::{self, Location, TargetExpr};
        let f = ir::lift_at(&analyzer, 0x1000).unwrap();
        let run = f
            .run(
                &std::collections::BTreeMap::from([(Location::ImageBase, 0x100000)]),
                256,
            )
            .unwrap();
        assert_eq!((run.loads, run.stores, run.return_rva), (0, 0, None));
        let stop = run.frontier.unwrap();
        assert!(!stop.verified);
        assert_eq!(stop.continuation_rva, Some(0x1006));
        assert!(
            matches!(stop.target, TargetExpr::ImportTarget { address, slot_rva: 0x2100, ref symbol }
            if address.value == 0x102100 && symbol == "x.dll!Read")
        );
        put(&mut b, DIR + 12, 20);
        let bad = Analyzer::new(&b).unwrap();
        let f = ir::lift_at(&bad, 0x1000).unwrap();
        assert!(matches!(
            f.run(&Default::default(), 256)
                .unwrap()
                .frontier
                .unwrap()
                .target,
            TargetExpr::Memory { .. }
        ));
        assert!(bad.imports().is_empty());
        assert!(bad.map().findings[0].reason.contains("unterminated"));
        assert_eq!(bad.at(0x1000).unwrap().blocks.len(), 2);
    }

    #[test]
    fn cfg_cli_json_dot_and_strict_reports() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("graph.exe");
        let b = program(&[0xff, 0xd0, 0xc3]);
        fs::write(&path, &b).unwrap();
        let run = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_volcanica"))
                .arg("cfg")
                .arg(&path)
                .args(args)
                .output()
                .unwrap()
        };
        let list = run(&["--all", "--unresolved"]);
        assert!(list.status.success());
        let text = String::from_utf8(list.stdout).unwrap();
        assert!(text.contains("range 0x1000  0x1000  Call -> indirect"));
        assert!(!text.contains("Continuation ->"));
        let json = run(&["--all", "--json", "--strict"]);
        assert!(!json.status.success());
        let value: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
        assert_eq!(value["sha256"], volcanica::sha256(&b));
        assert_eq!(
            value["graphs"][0]["blocks"][0]["edges"][0]["resolution"],
            "indirect"
        );
        let dot = run(&["0x1001", "--dot"]);
        assert!(dot.status.success());
        assert!(String::from_utf8_lossy(&dot.stdout).contains("n1000 -> n1002"));
        assert!(!run(&["0x1003"]).status.success());
        fs::write(&path, program(&[0xc3])).unwrap();
        assert!(run(&["1000", "--strict"]).status.success());
    }

    fn call_gap(body: &[u8]) -> Vec<u8> {
        let mut b = program(&[0xe8, 0x1b, 0, 0, 0, 0xc3]);
        b[0x220..0x220 + body.len()].copy_from_slice(body);
        b
    }

    #[test]
    fn gap_tail_region_needs_both_the_entry_and_the_dispatch_slot() {
        // JNZ to the recorded entry, otherwise JMP [RIP+disp32].
        let mut b = call_gap(&[0x75, 0xde, 0x48, 0xff, 0x25, 0x57, 0x11, 0, 0]);
        let base = 0x180000000u64;
        b[OPT + 24..OPT + 32].copy_from_slice(&base.to_le_bytes());
        put(&mut b, SECTIONS + 40 + 36, 0x4000_0040);
        put(&mut b, DIR + 80, 0x2080);
        put(&mut b, DIR + 84, 148);
        put(&mut b, 0x480, 148);
        put(&mut b, 0x480 + 144, 0x100);
        b[0x480 + 120..0x480 + 128].copy_from_slice(&(base + 0x2180).to_le_bytes());
        let a = Analyzer::new(&b).unwrap();
        let g = a.at(0x1020).unwrap();
        assert_eq!(g.origin, Origin::FramelessRegion);
        assert_eq!(g.range.end_rva, 0x1029);
        let jump = g.edges().find(|e| e.kind == EdgeKind::Jump).unwrap();
        assert_eq!(jump.resolution, Resolution::Indirect);
        assert_eq!(jump.target_rva, None);
        assert_eq!(jump.slot_rva, Some(0x2180));
        assert_eq!(
            a.at(0x1000)
                .unwrap()
                .call_ending_at(0x1005)
                .unwrap()
                .resolution,
            Resolution::InferredEntry
        );
        for (offset, byte) in [
            (0x221, 0xdf),              // interior of CALL
            (0x225, 0x5f),              // a different slot
            (0x480, 147),               // truncated record
            (0x480 + 145, 0),           // not instrumented
            (0x480 + 120, 0x81),        // unaligned slot
            (SECTIONS + 40 + 39, 0xc0), // writable metadata
        ] {
            let mut invalid = b.clone();
            invalid[offset] = byte;
            let a = Analyzer::new(&invalid).unwrap();
            assert!(a.at(0x1020).is_err(), "{offset:#x}");
        }
    }

    #[test]
    fn gap_frame_screen_tracks_all_exchange_destinations() {
        for body in [
            &[0xf0, 15, 0xc1, 0x11, 0xc3][..], // lock xadd [rcx],edx
            &[0xf0, 15, 0xb1, 0x19, 0xc3],     // cmpxchg reads ebx
            &[0x87, 0x01, 0xc3],               // xchg [rcx],eax
            &[0x66, 15, 0x74, 0xc6, 0xc3],     // pcmpeqb xmm0,xmm6
            &[0xf7, 0xf3, 0xc3],               // div ebx
        ] {
            let b = call_gap(body);
            let a = Analyzer::new(&b).unwrap();
            let graph = a.at(0x1020).unwrap();
            assert_eq!(graph.origin, Origin::FramelessRegion);
            assert!(!volcanica::cfg::preserves_frame(
                &graph.instructions().next().unwrap().instruction
            ));
            let image = volcanica::codegen::structural::Image::new(&a).unwrap();
            let f = image.lift(0x1020).unwrap().relocate(0x4020).unwrap();
            assert_eq!(f.bytes, body);
        }
        for body in [
            &[0xf0, 15, 0xc1, 0x19, 0xc3][..],   // xadd writes ebx
            &[0x48, 0x87, 0x21, 0xc3],           // xchg writes rsp
            &[0x87, 0xc3, 0xc3],                 // xchg writes ebx
            &[0xf0, 15, 0xb1, 0x14, 0x24, 0xc3], // cmpxchg [rsp],edx
            &[0xf0, 15, 0xc1, 0x14, 0x24, 0xc3], // xadd [rsp],edx
            &[0x66, 15, 0x74, 0xf0, 0xc3],       // pcmpeqb xmm6,xmm0
            &[0x75, 1, 0xc3, 0x87, 0x19, 0xc3],  // clobber on just one arm
        ] {
            let b = call_gap(body);
            assert!(Analyzer::new(&b).unwrap().at(0x1020).is_err(), "{body:x?}");
        }
    }

    #[test]
    fn gap_delay_import_slot_never_resolves_the_pointer() {
        let mut bytes = call_gap(&[0xff, 0x25, 0xda, 0x10, 0, 0]); // jmp [rip + 0x10da] => 2100
        put(&mut bytes, SECTIONS + 40 + 36, 0x4000_0040);
        put(&mut bytes, DIR + 13 * 8, 0x2080);
        put(&mut bytes, DIR + 13 * 8 + 4, 64);
        put(&mut bytes, 0x480, 1);
        put(&mut bytes, 0x484, 0x20c0);
        put(&mut bytes, 0x48c, 0x2100);
        put(&mut bytes, 0x490, 0x2120);
        bytes[0x4c0..0x4c6].copy_from_slice(b"x.dll\0");
        put(&mut bytes, 0x500, 0x1000);
        bytes[0x520..0x528].copy_from_slice(&(1u64 << 63 | 7).to_le_bytes());
        let a = Analyzer::new(&bytes).unwrap();
        let g = a.at(0x1020).unwrap();
        let edge = g.edges().next().unwrap();
        assert_eq!(edge.resolution, Resolution::Indirect);
        assert_eq!((edge.slot_rva, edge.target_rva), (Some(0x2100), None));
        assert!(!a.imports().contains_key(&0x2100));
        for (pos, bad) in [
            (0x480, 0),
            (0x48c, 0x2101),
            (0x490, 0x2100),
            (0x508, 1),
            (0x4a0, 2),
            (0x520, 0x10000),
        ] {
            let mut broken = bytes.clone();
            put(&mut broken, pos, bad);
            assert!(Analyzer::new(&broken).unwrap().at(0x1020).is_err());
        }
    }

    #[test]
    fn gap_cycle_needs_a_return_and_all_dependencies() {
        let mut b = program(&[0xe8, 0x1b, 0, 0, 0, 0xe8, 0x26, 0, 0, 0, 0xc3]);
        b[0x220..0x223].copy_from_slice(&[0x75, 14, 0xc3]);
        b[0x230..0x232].copy_from_slice(&[0xeb, 0xee]);
        let a = Analyzer::new(&b).unwrap();
        for pc in [0x1020, 0x1030] {
            assert_eq!(a.at(pc).unwrap().origin, Origin::FramelessRegion);
        }
        // Another path reaches unseeded 1010, invalidating the whole cycle.
        b[0x230..0x234].copy_from_slice(&[0x75, 0xee, 0xeb, 0xdc]);
        let a = Analyzer::new(&b).unwrap();
        for pc in [0x1020, 0x1030] {
            assert!(a.at(pc).is_err());
        }
    }

    #[test]
    fn gap_dispatch_checks_all_tables_together() {
        let arm = [
            0x83, 0xe0, 1, 0x48, 0x8d, 0x15, 0x54, 0x10, 0, 0, 0x48, 0x63, 4, 0x82, 0x48, 1, 0xd0,
            0xff, 0xe0,
        ];
        let mut bytes = call_gap(&[0x75, 19]);
        bytes[0x222..0x235].copy_from_slice(&arm);
        bytes[0x235..0x248].copy_from_slice(&arm);
        bytes[0x23b] = 0x49; // second table at 2088
        bytes[0x248..0x24c].fill(0xc3);
        put(&mut bytes, SECTIONS + 40 + 36, 0x4000_0040);
        for n in 0..4 {
            put(
                &mut bytes,
                0x480 + 4 * n,
                (0x1048 + n as u32).wrapping_sub(0x2080 + 8 * (n as u32 / 2)),
            );
        }
        let a = Analyzer::new(&bytes).unwrap();
        assert_eq!(
            a.discovery().unwrap().candidates[&0x1020].table_roots.len(),
            4
        );
        put(&mut bytes, 0x480, 0x1038u32.wrapping_sub(0x2080));
        assert!(Analyzer::new(&bytes).unwrap().at(0x1020).is_err());
    }

    #[test]
    fn gap_dispatch_rechecks_the_guard_and_every_case() {
        let mut bytes = call_gap(&[
            0x83, 0xe0, 1, // and eax,1
            0x48, 0x8d, 0x15, 0x56, 0x10, 0, 0, // lea rdx,[rip+0x1056]
            0x48, 0x63, 0x04, 0x82, 0x48, 0x01, 0xd0, 0xff, 0xe0, // movsxd, add, jmp
            0xc3, 0xc3,
        ]);
        put(&mut bytes, SECTIONS + 40 + 36, 0x4000_0040);
        put(&mut bytes, 0x480, 0x1033u32.wrapping_sub(0x2080));
        put(&mut bytes, 0x484, 0x1034u32.wrapping_sub(0x2080));
        let a = Analyzer::new(&bytes).unwrap();
        let g = a.at(0x1020).unwrap();
        assert_eq!(g.origin, Origin::FramelessRegion);
        assert_eq!(g.range.end_rva, 0x1035);
        assert_eq!(g.blocks.len(), 3);
        assert!(
            g.edges()
                .any(|e| e.resolution == Resolution::Indirect && e.target_rva.is_none())
        );
        for target in [0x1023u32, 0x1024, 0x1000, 0x1200] {
            let mut bad = bytes.clone();
            put(&mut bad, 0x484, target.wrapping_sub(0x2080));
            assert!(Analyzer::new(&bad).unwrap().at(0x1020).is_err());
        }
        let mut writable = bytes.clone();
        put(&mut writable, SECTIONS + 40 + 36, 0xc000_0040);
        assert!(Analyzer::new(&writable).unwrap().at(0x1020).is_err());
        bytes[0x234..0x236].copy_from_slice(&[0x53, 0xc3]);
        assert!(Analyzer::new(&bytes).unwrap().at(0x1020).is_err());
    }

    #[test]
    fn gap_tail_requires_complete_isolated_return_slot() {
        let mut bytes = call_gap(&[0x75, 0xee, 0xc3]);
        bytes[0x208..0x220].fill(0xcc);
        bytes[0x210..0x217].copy_from_slice(&[0x66, 0x0f, 0x3a, 0x0a, 0xc0, 0x0a, 0xc3]);
        let a = Analyzer::new(&bytes).unwrap();
        assert_eq!(a.at(0x1020).unwrap().origin, Origin::FramelessRegion);
        let helper = &a.discovery().unwrap().candidates[&0x1010];
        assert!(helper.evidence.contains(&Evidence::PaddedTail));
        assert_eq!(helper.range.end_rva, 0x1017);
        for (offset, value) in [(0x20f, 0x90), (0x21f, 0x90), (0x214, 0xf0), (0x216, 0x90)] {
            let mut bad = bytes.clone();
            bad[offset] = value;
            assert!(Analyzer::new(&bad).unwrap().at(0x1020).is_err());
        }
    }

    #[test]
    fn aligned_tail_requires_the_entire_following_padding_slot() {
        let mut bytes = program(&[0xe8, 0x6b, 0, 0, 0, 0xc3]);
        bytes[0x270..0x273].copy_from_slice(&[0x75, 0xce, 0xc3]);
        bytes[0x230..0x270].fill(0xcc);
        bytes[0x240..0x24f].fill(0x90);
        bytes[0x24f] = 0xc3;
        let a = Analyzer::new(&bytes).unwrap();
        assert!(a.at(0x1070).is_ok());
        let helper = &a.discovery().unwrap().candidates[&0x1040];
        assert_eq!(helper.range.end_rva, 0x1050);
        assert!(a.discovery().unwrap().aligned_tail_dependency(0x1040));
        assert!(a.discovery().unwrap().aligned_tail_dependency(0x1070));
        assert!(helper.evidence.contains(&Evidence::PaddedTail));
        for offset in 0x250..0x260 {
            let mut bad = bytes.clone();
            bad[offset] = 0x90;
            assert!(Analyzer::new(&bad).unwrap().at(0x1070).is_err());
        }
    }

    #[test]
    fn gap_vector_destinations_respect_nonvolatile_aliases() {
        for body in [
            &[0xc5, 0xfd, 0xef, 0xc6, 0xc3][..],
            &[0x66, 0x0f, 0xe6, 0xc6, 0xc3],
        ] {
            let b = call_gap(body);
            assert_eq!(
                Analyzer::new(&b).unwrap().at(0x1020).unwrap().origin,
                Origin::FramelessRegion
            );
            let mut bad = b.clone();
            bad[0x223] = 0xf0;
            assert!(Analyzer::new(&bad).unwrap().at(0x1020).is_err());
        }
    }

    #[test]
    fn gap_chains_require_independent_seeds_and_a_terminal_witness() {
        let mut b = program(&[0xe8, 0x1b, 0, 0, 0, 0xe8, 0x26, 0, 0, 0, 0xc3]);
        b[0x220..0x222].copy_from_slice(&[0xeb, 14]); // 1020 -> 1030
        b[0x230..0x233].copy_from_slice(&[0xcc, 15, 11]);
        let a = Analyzer::new(&b).unwrap();
        let thunk = a.at(0x1020).unwrap();
        assert_eq!(
            thunk.edges().next().unwrap().resolution,
            Resolution::InferredEntry
        );
        let fault = a.at(0x1030).unwrap();
        assert_eq!(fault.blocks.len(), 2);
        assert_eq!(fault.edges().count(), 0);
        assert_eq!(fault.range.end_rva, 0x1033);

        b[0x230..0x232].copy_from_slice(&[0xeb, 0xee]); // 1030 -> 1020
        let a = Analyzer::new(&b).unwrap();
        assert!(a.at(0x1020).is_err() && a.at(0x1030).is_err());
        b[0x220] = 0xc3;
        let a = Analyzer::new(&b).unwrap();
        assert_eq!(a.at(0x1030).unwrap().origin, Origin::FramelessRegion);

        // Without an independent seed, a plausible instruction at 1010
        // cannot establish the separate entry of a region across 1020.
        let mut b = call_gap(&[0xeb, 0xee]);
        b[0x210] = 0xc3;
        assert!(Analyzer::new(&b).unwrap().at(0x1020).is_err());
    }

    #[test]
    fn gap_tail_regions_require_an_exit_from_every_reached_block() {
        let b = call_gap(&[0x85, 0xc0, 0x75, 0xdc, 0xc3]);
        let a = Analyzer::new(&b).unwrap();
        assert_eq!(a.at(0x1020).unwrap().origin, Origin::FramelessRegion);
        for body in [
            &[0x75, 0xde, 0xeb, 0xfe][..],                     // closed local cycle
            &[0x75, 0xde, 0xff, 0xe0],                         // unresolved indirect jump
            &[0x53, 0xeb, 0xdd],                               // frame mutation
            &[0x75, 0xde, 0xe8, 0xd9, 0xff, 0xff, 0xff, 0xc3], // nested call
        ] {
            let b = call_gap(body);
            assert!(Analyzer::new(&b).unwrap().at(0x1020).is_err());
        }
    }

    #[test]
    fn leaf_candidate_requires_evidence_and_never_claims_padding() {
        let mut b = call_gap(&[0x75, 3, 0xc3, 0x90, 0x90, 0xc3]);
        b[0x240] = 0xc3; // Plausible entry, no incoming evidence.
        let a = Analyzer::new(&b).unwrap();
        let index = a.discovery().unwrap();
        let c = index.lookup(0x1021).unwrap();
        assert_eq!(c.origin, Origin::LeafCandidate);
        assert!(c.evidence.contains(&Evidence::DirectCall));
        assert_eq!(c.range.end_rva, 0x1026);
        assert_eq!(c.range.unwind_rva, None);
        assert!(a.map().lookup(0x1020).is_none());
        for rva in [0x1023, 0x1024, 0x1026, 0x1040] {
            assert!(index.lookup(rva).is_none());
            assert!(a.at(rva).is_err());
        }
        assert_eq!(a.at(0x1025).unwrap().unvisited_bytes(), 2);
        let caller = a.at(0x1000).unwrap();
        assert_eq!(caller.unresolved_edges(), 1);
        let call = caller.call_ending_at(0x1005).unwrap();
        assert_eq!(call.resolution, Resolution::InferredEntry);
        assert_eq!(call.target_owner_rva, Some(0x1020));
    }

    #[test]
    fn leaf_screen_distinguishes_multiply_sources_from_destinations() {
        // Reading RBX is valid in a leaf, writing it without a save is not.
        for code in [
            &[0x48, 0xf7, 0xe3, 0xc3][..], // mul rbx
            &[0x48, 0xf7, 0xeb, 0xc3],     // imul rbx
            &[
                0x66, 0x98, 0x98, 0x48, 0x98, 0x66, 0x99, 0x99, 0x48, 0x99, 0xc3,
            ],
        ] {
            let image = call_gap(code);
            let a = Analyzer::new(&image).unwrap();
            let f = volcanica::ir::lift_at(&a, 0x1020).unwrap();
            assert_eq!(f.origin, Origin::LeafCandidate);
            let caller = volcanica::ir::lift_at(&a, 0x1000).unwrap();
            assert_eq!(
                caller.frontier_counts()[&volcanica::ir::FrontierKind::InferredEntry],
                1
            );
        }
        let image = call_gap(&[0x48, 0x0f, 0xaf, 0xd9, 0xc3]); // imul rbx,rcx
        let a = Analyzer::new(&image).unwrap();
        assert!(a.discovery().unwrap().rejected.contains_key(&0x1020));
    }

    #[test]
    fn missing_table_keeps_finding_while_entry_point_supplies_evidence() {
        let mut b = program(&[0x89, 0xc8, 0xc3]);
        put(&mut b, DIR + 24, 0);
        put(&mut b, DIR + 28, 0);
        let a = Analyzer::new(&b).unwrap();
        assert!(a.map().functions.is_empty());
        assert!(
            a.map().findings[0]
                .reason
                .contains("no exception directory")
        );
        let c = a.discovery().unwrap().lookup(0x1000).unwrap();
        assert!(c.evidence.contains(&Evidence::EntryPoint));
        assert_eq!(a.at(0x1002).unwrap().instructions().count(), 2);
    }

    #[test]
    fn reject_unverified_effects_open_paths_and_conflicting_entries() {
        for code in [
            &[0x89, 0xc3, 0xc3][..],   // writes ebx
            &[0x48, 0x89, 0xc4, 0xc3], // writes rsp
            &[0x89, 0x04, 0x24, 0xc3], // writes [rsp]
            &[0x50, 0x58, 0xc3],
            &[0xc2, 8, 0],       // callee adjusted stack
            &[0xff, 0xd0, 0xc3], // call
            &[0xff, 0xe0],       // indirect jump
            &[0xcc],
            &[0x75, 1, 0xc3, 0xeb, 0xfe], // one branch loops forever
        ] {
            let b = call_gap(code);
            let a = Analyzer::new(&b).unwrap();
            assert!(!a.discovery().unwrap().rejected[&0x1020].reason.is_empty());
            assert!(a.at(0x1020).is_err());
        }
        // Two calls nominate 1020 and 1021, but the first instruction consumes both bytes.
        let mut b = program(&[0xe8, 0x1b, 0, 0, 0, 0xe8, 0x17, 0, 0, 0, 0xc3]);
        b[0x220..0x223].copy_from_slice(&[0x89, 0xc3, 0xc3]);
        let a = Analyzer::new(&b).unwrap();
        let index = a.discovery().unwrap();
        assert!(index.candidates.is_empty());
        for rva in [0x1020, 0x1021] {
            assert!(index.rejected[&rva].reason.contains("cuts"));
        }
    }

    #[test]
    fn cross_range_targets_cannot_establish_their_own_boundaries() {
        for (offset, resolution, resolved) in [
            (0, Resolution::OtherRange, true),
            (1, Resolution::InsideInstruction, false),
            (3, Resolution::OtherInstruction, true),
            (4, Resolution::UnvisitedTarget, false),
        ] {
            let mut b = call_gap(&[0x48, 0x89, 0xc1, 0xc3, 0x90, 0xc3]);
            b[0x201] += offset;
            put(&mut b, DIR + 28, 24);
            put(&mut b, TABLE + 12, 0x1020);
            put(&mut b, TABLE + 16, 0x1030);
            put(&mut b, TABLE + 20, 0x2020);
            let a = Analyzer::new(&b).unwrap();
            let g = a.at(0x1000).unwrap();
            let edge = g.call_ending_at(0x1005).unwrap();
            assert_eq!(edge.resolution, resolution);
            assert_eq!(edge.target_owner_rva, Some(0x1020));
            assert_eq!(g.unresolved_edges(), usize::from(!resolved));
            let callee = a.at(0x1020).unwrap();
            assert_eq!(callee.instructions().count(), 2);
            assert_eq!(callee.blocks.len(), if offset == 3 { 2 } else { 1 });
            assert_eq!(callee.unvisited_bytes(), 12);
        }
    }

    #[test]
    fn invalid_range_still_bounds_neighboring_search() {
        let mut b = call_gap(&[0x90, 0x90, 0xc3]);
        put(&mut b, DIR + 28, 24);
        put(&mut b, TABLE + 12, 0x1022);
        put(&mut b, TABLE + 16, 0x1300);
        put(&mut b, TABLE + 20, 0x2020);
        let a = Analyzer::new(&b).unwrap();
        assert!(!a.map().findings.is_empty());
        assert!(a.discovery().unwrap().rejected.contains_key(&0x1020));
        assert!(a.at(0x1020).is_err());
    }

    fn c_handler() -> Vec<u8> {
        let mut b = program(&[0x90, 0xc3]);
        b[INFO] = 0x19; // dispatch and unwind
        put(&mut b, INFO + 4, 0x1080);
        b[0x280..0x286].copy_from_slice(&[0xff, 0x25, 0x7a, 0x10, 0, 0]);
        put(&mut b, DIR + 8, 0x2050);
        put(&mut b, DIR + 12, 40);
        put(&mut b, 0x450, 0x2080);
        put(&mut b, 0x45c, 0x20a0);
        put(&mut b, 0x460, 0x2100);
        put(&mut b, 0x480, 0x20b0);
        b[0x4a0..0x4a6].copy_from_slice(b"x.dll\0");
        let symbol = b"__C_specific_handler\0";
        b[0x4b2..0x4b2 + symbol.len()].copy_from_slice(symbol);
        for (i, value) in [2, 0x1000, 0x1001, 1, 0x1001, 0x1000, 0x1002, 0x1001, 0]
            .into_iter()
            .enumerate()
        {
            put(&mut b, INFO + 8 + 4 * i, value);
        }
        b
    }

    #[test]
    fn recognized_c_scopes_are_separate_from_ordinary_flow() {
        let b = c_handler();
        let a = Analyzer::new(&b).unwrap();
        let g = a.at(0x1000).unwrap();
        assert!(g.issues.is_empty());
        assert_eq!(g.edges().count(), 0);
        let h = g.exception.unwrap().handler.unwrap();
        assert!(h.dispatch && h.unwind);
        assert_eq!(h.import_slot, Some(0x2100));
        assert_eq!(h.resolution, Resolution::InferredEntry);
        let scopes = h.scopes.unwrap();
        assert_eq!(scopes.len(), 2);
        assert!(matches!(
            scopes[0].action,
            ScopeAction::Except {
                filter_rva: None,
                landing_rva: 0x1001
            }
        ));
        assert!(matches!(
            scopes[1].action,
            ScopeAction::Finally {
                routine_rva: 0x1001
            }
        ));
        let thunk = &a.discovery().unwrap().candidates[&0x1080];
        assert_eq!(thunk.origin, Origin::ImportThunk);
        assert!(thunk.evidence.contains(&Evidence::Handler));
        assert_eq!(a.at(0x1080).unwrap().unresolved_edges(), 1);
    }

    #[test]
    fn malformed_scopes_report_errors_without_losing_handler_or_guessing_other_languages() {
        for (field, value) in [
            (8, 4097),
            (8, 100),
            (16, 0x1000),
            (20, 0x2000),
            (24, u32::MAX),
        ] {
            let mut b = c_handler();
            put(&mut b, INFO + field, value);
            let g = Analyzer::new(&b).unwrap().at(0x1000).unwrap();
            assert_eq!(g.issues[0].at_rva, 0x2028);
            assert!(g.issues[0].reason.contains("invalid C scope table"));
            let h = g.exception.unwrap().handler.unwrap();
            assert_eq!(h.import_slot, Some(0x2100));
            assert!(h.scopes.is_none());
        }
        let mut b = c_handler();
        put(&mut b, INFO + 8, u32::MAX);
        b[0x4b2] = b'X';
        let g = Analyzer::new(&b).unwrap().at(0x1000).unwrap();
        assert!(g.issues.is_empty());
        assert!(g.exception.unwrap().handler.unwrap().scopes.is_none());
    }

    #[test]
    fn chained_fragment_inherits_primary_handler_and_reports_cycles() {
        let mut b = program(&[0xc3]);
        b[INFO] = 0x21;
        put(&mut b, INFO + 4, 0x1040);
        put(&mut b, INFO + 8, 0x1050);
        put(&mut b, INFO + 12, 0x2040);
        b[0x440] = 9;
        put(&mut b, 0x444, 0x1080);
        b[0x280] = 0xc3;
        let a = Analyzer::new(&b).unwrap();
        let g = a.at(0x1000).unwrap();
        assert!(g.issues.is_empty());
        let info = g.exception.unwrap();
        assert_eq!(info.parents.len(), 1);
        assert_eq!(info.parents[0].begin_rva, 0x1040);
        let h = info.handler.unwrap();
        assert_eq!(h.owner_rva, 0x1040);
        assert_eq!(h.target_rva, 0x1080);
        assert!(h.dispatch && !h.unwind);
        assert!(
            a.discovery().unwrap().candidates[&0x1080]
                .evidence
                .contains(&Evidence::Handler)
        );
        put(&mut b, INFO + 12, 0x2020);
        let g = Analyzer::new(&b).unwrap().at(0x1000).unwrap();
        assert!(g.issues[0].reason.contains("cycle"));
        assert!(g.exception.is_none());
    }

    #[test]
    fn stack_and_cfg_cli_keep_inferred_pcs_distinct_from_returns_and_padding() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("sample.exe");
        let b = call_gap(&[0x75, 3, 0xc3, 0x90, 0x90, 0xc3]);
        fs::write(&path, &b).unwrap();
        let run = |cmd: &str, args: &[&str], success: bool| {
            let result = Command::new(env!("CARGO_BIN_EXE_volcanica"))
                .current_dir(dir.path())
                .arg(cmd)
                .arg(&path)
                .args(args)
                .output()
                .unwrap();
            assert_eq!(
                result.status.success(),
                success,
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            String::from_utf8(result.stdout).unwrap()
        };
        let report = run("cfg", &["--candidates", "--json"], true);
        let data: serde_json::Value = serde_json::from_str(&report).unwrap();
        assert_eq!(data["schema"], "volcanica.discovery.x64.v1");
        assert_eq!(data["candidates"]["4128"]["origin"], "leaf_candidate");
        assert_eq!(data["candidates"]["4128"]["evidence"][0], "direct_call");
        let one = run("cfg", &["1025", "--strict", "--json"], false);
        let data: serde_json::Value = serde_json::from_str(&one).unwrap();
        assert_eq!(data["schema"], "volcanica.cfg.x64.v2");
        assert_eq!(data["graphs"][0]["origin"], "leaf_candidate");
        assert!(data["graphs"][0]["range"]["unwind_rva"].is_null());
        let report = run("stack", &["1025", "1024", "--details"], true);
        assert!(report.contains("sub_00001020+0x5  [inferred LeafCandidate]"));
        assert!(report.contains("no runtime function"));
        assert!(!run("stack", &["1026", "--returns", "--details"], true).contains("inferred"));
        fs::write(
            dir.path().join("samples.txt"),
            "1020 1000\n1025 1001\n1023 1001\n",
        )
        .unwrap();
        let summary = run("stack", &["--summary", "--input", "samples.txt"], true);
        assert!(summary.contains("3 samples   2 paths   1 unresolved frames   2 inferred frames"));
        assert!(summary.contains("sub_00001020 [inferred] -> sub_00001000"));
        fs::write(&path, c_handler()).unwrap();
        let report = run("stack", &["1001", "--details"], true);
        assert!(report.contains("x.dll!__C_specific_handler"));
        assert_eq!(report.matches("[contains PC]").count(), 1);
        assert!(report.contains("[contains PC]  finally"));
        assert!(run("cfg", &["1000", "--dot"], true).contains("style=dotted"));
    }

    mod integer_ir {
        use super::*;
        use std::collections::BTreeMap;
        use volcanica::ir::{self, Bits, Exit, Location::*, Op, Type, Value};

        fn lift(code: &[u8]) -> ir::Function {
            ir::lift(&walk(code)).unwrap()
        }

        fn with_callee(body: &[u8]) -> Vec<u8> {
            let mut b = call_gap(body);
            put(&mut b, DIR + 28, 24);
            put(&mut b, TABLE + 12, 0x1020);
            put(&mut b, TABLE + 16, 0x1020 + body.len() as u32);
            put(&mut b, TABLE + 20, 0x2020);
            b
        }

        #[test]
        fn recovery_score_is_identical_for_live_and_saved_surveys() {
            let mut b = with_callee(&[0xb8, 7, 0, 0, 0, 0xc3]);
            b[0x205..0x20b].copy_from_slice(&[0x85, 0xc0, 0x74, 1, 0xc3, 0xc3]);
            put(&mut b, TABLE + 4, 0x100b);
            let dir = tempfile::tempdir().unwrap();
            std::fs::write(dir.path().join("fixture.dll"), b).unwrap();
            let run = |args: &[&str]| {
                let out = std::process::Command::new(env!("CARGO_BIN_EXE_volcanica"))
                    .current_dir(dir.path())
                    .args(args)
                    .output()
                    .unwrap();
                assert!(
                    out.status.success(),
                    "{}",
                    String::from_utf8_lossy(&out.stderr)
                );
            };
            run(&["survey", "fixture.dll", "--out", "live"]);
            run(&[
                "recovery",
                "live/survey.json",
                "--out",
                "saved",
                "--baseline",
                "live/recovery.json",
                "--fail-on-regression",
            ]);
            let file = |name: &str| std::fs::read(dir.path().join(name)).unwrap();
            assert_eq!(file("live/recovery.json"), file("saved/recovery.json"));
            let report: serde_json::Value =
                serde_json::from_slice(&file("live/recovery.json")).unwrap();
            let t = &report["totals"];
            assert_eq!(t["questions"]["caller_predicate"]["answered"], 1);
            assert_eq!(t["counts"]["all_answered_with_computation"], 1);
            assert_eq!(t["counts"]["entries_without_demand"], 1);
            let diff: serde_json::Value =
                serde_json::from_slice(&file("saved/changes.json")).unwrap();
            assert_eq!(diff["changes"], serde_json::json!([]));
        }

        #[test]
        fn survey_links_caller_comparisons_to_returned_values() {
            use ir::investigation::survey::survey;
            let mut b = with_callee(&[0xb8, 7, 0, 0, 0, 0xc3]); // eax = 7
            b[0x205..0x20b].copy_from_slice(&[0x85, 0xc0, 0x74, 1, 0xc3, 0xc3]);
            put(&mut b, TABLE + 4, 0x100b);
            let report = survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
            let p = &report.json["caller_predicates"][0];
            assert_eq!(p["branch"], 0x1007, "{p}");
            assert_eq!(p["target"], 0x100a);
            assert_eq!(p["fallthrough"], 0x1009);
            assert!(p["taken_if"].as_str().unwrap().contains("post.rax"));
            let projection = &p["bindings"]["rax"]["caller_binding"];
            assert_eq!(projection["value_status"], "constant", "{projection}");
            assert_eq!(projection["form"], "0x7");
            assert_eq!(&report.json["uses"][0]["propagation"], projection);
            assert_eq!(p["outcome"]["status"], "constant");
            assert_eq!(p["outcome"]["taken"], false);
            assert_eq!(p["outcome"]["next_rva"], 0x1009);
        }

        fn call_then_branch(body: &[u8], condition: &[u8]) -> serde_json::Value {
            let mut b = with_callee(body);
            b[0x205..0x205 + condition.len()].copy_from_slice(condition);
            put(&mut b, TABLE + 4, 0x1005 + condition.len() as u32);
            ir::investigation::survey::survey(&Analyzer::new(&b).unwrap(), 1)
                .unwrap()
                .json
        }

        #[test]
        fn survey_checks_the_branch_on_every_return_before_merging() {
            // The low two bits of {1,2} are both unknown after a merge.
            // Only a per-return comparison can prove that neither is zero.
            for right in [0, 2, 0x101] {
                let mut body = [
                    0x85, 0xc9, 0x74, 6, // test ecx,ecx; jz right
                    0xb8, 1, 0, 0, 0, 0xc3, 0xb8, 0, 0, 0, 0, 0xc3,
                ];
                body[11..15].copy_from_slice(&u32::to_le_bytes(right));
                let report = call_then_branch(&body, &[0x84, 0xc0, 0x74, 1, 0xc3, 0xc3]);
                let outcome = &report["caller_predicates"][0]["outcome"];
                let usage = &report["uses"][0];
                let p = &usage["propagation"];
                assert_eq!(p["status"], "open", "{p}");
                assert_eq!(p["known_bits"]["known"], !(1 ^ right as u64));
                assert_eq!(p["frames"][0]["return_bits"]["4137"]["value"], 1);
                assert_eq!(p["frames"][0]["return_bits"]["4143"]["value"], right);
                assert_eq!(outcome["by_return"][0]["taken"], false);
                assert_eq!(outcome["by_return"][1]["taken"], right == 0);
                if right == 0 {
                    assert_eq!(outcome["reason"], "different_outcomes");
                    assert!(outcome["taken"].is_null());
                } else {
                    assert_eq!(outcome["taken"], false, "{outcome}");
                    assert_eq!(outcome["next_rva"], 0x1009);
                }
                let low = &usage["consumed_bits"];
                if right == 0x101 {
                    assert_eq!(low["value_status"], "constant", "{low}");
                    assert_eq!(low["form"], "0x1");
                } else {
                    assert_eq!(low["status"], "open");
                }
            }
        }

        #[test]
        fn survey_pairs_correlated_registers_only_within_the_same_return() {
            // (eax,edx) = (1,1) or (2,2). Neither register alone is fixed.
            let mut body = [
                0x85, 0xc9, 0x74, 8, 0xb8, 1, 0, 0, 0, 0x89, 0xc2, 0xc3, 0xb8, 2, 0, 0, 0, 0x89,
                0xc2, 0xc3,
            ];
            for unknown in [false, true] {
                if unknown {
                    body[18] = 0xca; // mov edx,ecx (unknown to the analysis)
                }
                let report = call_then_branch(&body, &[0x39, 0xd0, 0x74, 1, 0xc3, 0xc3]);
                let outcome = &report["caller_predicates"][0]["outcome"];
                if unknown {
                    assert_eq!(outcome["reason"], "unknown_operand", "{outcome}");
                    assert!(outcome["taken"].is_null());
                } else {
                    assert_eq!(outcome["taken"], true, "{outcome}");
                    assert_eq!(outcome["next_rva"], 0x100a);
                }
            }
        }

        #[test]
        fn survey_recovers_shared_return_choice_and_keeps_agreeing_bits() {
            // Both incoming values have AL=0x5a and differ in AH.
            let body = [
                0x85, 0xc9, 0x74, 7, 0xb8, 0x5a, 1, 0, 0, 0xeb, 5, 0xb8, 0x5a, 2, 0, 0, 0xc3,
            ];
            let report = call_then_branch(&body, &[0x3c, 0x5a, 0x74, 1, 0xc3, 0xc3]);
            let u = &report["uses"][0];
            let p = &u["propagation"];
            assert_eq!(p["status"], "expression", "{u}");
            assert_eq!(p["known_bits"]["known"], !0x300u64);
            assert_eq!(p["known_bits"]["value"], 0x5a);
            assert_eq!(u["consumed_bits"]["value_status"], "constant");
            assert_eq!(u["consumed_bits"]["form"], "0x5a");
            assert!(p["form"].as_str().unwrap().contains(", 0x25a, 0x15a)"));
            assert_eq!(p["choices"][0]["site"], 0x1022);
            assert!(p["choices"][0]["taken"].is_null());
            assert_eq!(report["caller_predicates"][0]["outcome"]["taken"], true);
        }

        #[test]
        fn survey_uses_pre_call_arguments_to_specialize_a_nested_join() {
            let body = [
                0x85, 0xc9, 0x74, 9, // ecx == 0 -> second
                0x83, 0xf9, 1, 0x74, 11, // ecx == 1 -> third
                0x31, 0xc0, 0xeb, 12, // eax = 0
                0xb8, 1, 0, 0, 0, 0xeb, 5, // eax = 1
                0xb8, 2, 0, 0, 0, // eax = 2
                0xc3,
            ];
            for (arg, value) in [(0, 1), (1, 2), (9, 0)] {
                let mut b = with_callee(&body);
                let code = [
                    0xb9, arg, 0, 0, 0, 0xe8, 0x16, 0, 0, 0, 0x85, 0xc0, 0x74, 1, 0xc3, 0xc3,
                ];
                b[0x200..0x210].copy_from_slice(&code);
                put(&mut b, TABLE + 4, 0x1010);
                let report =
                    ir::investigation::survey::survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
                let u = &report.json["uses"][0]["propagation"];
                assert_eq!(u["value_status"], "constant", "{u}");
                assert_eq!(u["known_bits"]["value"], value);
                assert_eq!(u["choices"][0]["taken"], arg == 0);
                let outcome = &report.json["caller_predicates"][0]["outcome"];
                assert_eq!(outcome["taken"], value == 0, "{outcome}");
            }
        }

        #[test]
        fn survey_join_keeps_unknown_call_state_separate_from_the_bypass() {
            let body = [
                0x85, 0xc9, 0x74, 4, // skip call when ecx == 0
                0xff, 0xd2, 0xeb, 5, // call rdx, then jump to ret
                0xb8, 7, 0, 0, 0, 0xc3,
            ];
            let report = call_then_branch(&body, &[0x85, 0xc0, 0x74, 1, 0xc3, 0xc3]);
            let p = &report["uses"][0]["propagation"];
            assert_eq!(p["status"], "open", "{p}");
            assert!(p["form"].as_str().unwrap().contains("select("));
            assert!(p["form"].as_str().unwrap().contains("0x7"));
            assert_eq!(p["blockers"][0]["reason"], "external_or_unknown");
            assert_eq!(p["choices"][0]["site"], 0x1022);
            assert_eq!(p["known_bits"]["known"], 0);
            let cases = &p["value_cases"];
            assert_eq!(cases["coverage"], "some", "{p}");
            assert_eq!(cases["case_constants"], serde_json::json!([7]));
            assert_eq!(cases["known_cases"], 1);
            assert_eq!(cases["total_cases"], 2);
            let replay = &report["uses"][0]["cross_call"];
            assert_eq!(replay["closed"], false, "{replay}");
            assert_eq!(replay["paths_checked"], 1);
            assert_eq!(replay["cases"][0]["known_bits"]["value"], 7);
            assert!(replay["verified_known_bits"].is_null());
        }

        #[test]
        fn survey_loop_exit_uses_last_visit_and_keeps_loop_state_open() {
            // One route returns 0, another 1. The test depends on a
            // loop-carried ECX. Substituting the first ECX would be wrong.
            let body = [
                0x85, 0xc9, 0x74, 10, // test ecx,ecx; je zero
                0x83, 0xf9, 1, 0x74, 9, // cmp ecx,1; je one
                0x83, 0xe9, 2, 0xeb, 0xf2, // sub ecx,2; jmp loop
                0x31, 0xc0, 0xeb, 5, // zero
                0xb8, 1, 0, 0, 0, 0xc3, // one, shared ret
            ];
            let r = call_then_branch(&body, &[0x85, 0xc0, 0x74, 1, 0xc3, 0xc3]);
            let p = &r["uses"][0]["propagation"];
            assert_eq!(p["status"], "open", "{p}");
            assert_eq!(p["choices"][0]["last_visit"], 0x1020, "{p}");
            assert_eq!(p["blockers"][0]["source"]["reason"], "loop_state");
            assert_eq!(p["blockers"][0]["source"]["location"], "rcx");
            assert_eq!(p["known_bits"]["known"], !1u64);
            assert!(r["caller_predicates"][0]["outcome"]["taken"].is_null());
            let id = p["blockers"][0]["source"]["ssa"].to_string();
            let source = &r["read_sources"]["4128"][&id];
            assert_eq!(source["kind"], "loop_header", "{source}");
            assert_eq!(source["external"]["text"], "entry.rcx");
            assert!(source["derived"].is_null());
            assert_eq!(p["value_cases"]["coverage"], "all", "{p}");
            assert_eq!(
                p["value_cases"]["case_constants"],
                serde_json::json!([0, 1])
            );
        }

        #[test]
        fn survey_loop_cases_survive_computation_after_the_join() {
            // The immediate RET edge sees only the joined value. Replaying
            // the final visit under each condition recovers both sums.
            let body = [
                0x85, 0xc9, 0x74, 10, // test ecx,ecx; je zero
                0x83, 0xf9, 1, 0x74, 9, // cmp ecx,1; je one
                0x83, 0xe9, 2, 0xeb, 0xf2, // sub ecx,2; jmp loop
                0x31, 0xc0, 0xeb, 5, 0xb8, 1, 0, 0, 0, 0x83, 0xc0, 7, 0xeb, 0,
                0xc3, // add eax,7; jmp ret
            ];
            let r = call_then_branch(&body, &[0x85, 0xc0, 0x74, 1, 0xc3, 0xc3]);
            let p = &r["uses"][0]["propagation"];
            assert_eq!(p["status"], "open", "{p}");
            let paths = &p["path_cases"];
            assert_eq!(paths["coverage"], "all", "{p}");
            assert_eq!(paths["case_constants"], serde_json::json!([7, 8]));
            for c in paths["cases"].as_array().unwrap() {
                let guard = &c["when"][0];
                assert_eq!(guard["scope"]["root"], "callee");
                assert_eq!(guard["scope"]["entry"], 0x1020);
                assert_eq!(guard["last_visit"], 0x1020);
                assert_eq!(guard["site"], 0x1022);
                assert_eq!(c["value"], if guard["taken"] == true { 7 } else { 8 });
            }
        }

        #[test]
        fn survey_conditional_symbolic_result_keeps_its_input_and_scope() {
            let body = [
                0x85, 0xc9, 0x74, 10, // je zero
                0x83, 0xf9, 1, 0x74, 10, // je one
                0x83, 0xe9, 2, 0xeb, 0xf2, // step by -2
                0x48, 0x89, 0xd0, 0xeb, 5, // zero returns rdx
                0xb8, 1, 0, 0, 0, 0xc3, // one returns 1
            ];
            let r = call_then_branch(&body, &[0x48, 0x85, 0xc0, 0x74, 1, 0xc3, 0xc3]);
            let p = &r["uses"][0]["propagation"];
            assert_eq!(p["status"], "open", "{p}");
            let paths = &p["path_cases"];
            assert_eq!(paths["known_cases"], 1, "{p}");
            assert_eq!(paths["symbolic_cases"], 1, "{p}");
            assert_eq!(paths["coverage"], "some");
            let case = &paths["cases"][0];
            assert_eq!(case["expression"], "entry.rdx");
            assert!(case["value"].is_null());
            assert_eq!(case["when"][0]["scope"]["root"], "callee");
            assert_eq!(case["when"][0]["taken"], true);
        }

        #[test]
        fn survey_unreachable_counted_exit_does_not_supply_a_value() {
            let mut b = with_callee(&[
                0x31, 0xc0, 0x85, 0xc9, 0x74, 8, // xor eax,eax; test ecx,ecx; jz done
                0x83, 0xc0, 5, 0x83, 0xe9, 2, 0xeb, 0xf4, 0xc3,
            ]);
            let code = [
                0xb9, 3, 0, 0, 0, 0xe8, 0x16, 0, 0, 0, 0x85, 0xc0, 0x74, 1, 0xc3, 0xc3,
            ];
            b[0x200..0x210].copy_from_slice(&code);
            put(&mut b, TABLE + 4, 0x1010);
            let report = ir::investigation::survey::survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
            let u = &report.json["uses"][0]["propagation"];
            assert_eq!(u["status"], "open", "{u}");
            assert!(u["known_bits"]["known"] != u64::MAX);
        }

        #[test]
        fn survey_opaque_call_edge_never_supplies_its_pre_call_value() {
            let body = [
                0xb8, 7, 0, 0, 0, 0x85, 0xc9, 0x74, 2, // eax=7; test ecx,ecx; jz ret
                0xff, 0xd2, 0xc3, // call rdx; ret
            ];
            let r = call_then_branch(&body, &[0x85, 0xc0, 0x74, 1, 0xc3, 0xc3]);
            let p = &r["uses"][0]["propagation"];
            assert_eq!(p["status"], "open", "{p}");
            assert_eq!(p["blockers"][0]["reason"], "external_or_unknown");
            assert_eq!(p["known_bits"]["known"], 0);
            assert!(
                p["form"]
                    .as_str()
                    .unwrap()
                    .contains("after_call(0x1029).rax")
            );
        }

        #[test]
        fn survey_evaluates_shared_epilogue_loads_with_their_own_incoming_writes() {
            // Branch-specific writes feed the same stack load and RET.
            for right in [0, 2] {
                let body = [
                    0x85, 0xc9, 0x74, 10, 0xc7, 0x44, 0x24, 8, 1, 0, 0, 0, 0xeb, 8, 0xc7, 0x44,
                    0x24, 8, right, 0, 0, 0, 0x8b, 0x44, 0x24, 8, 0xc3,
                ];
                let report = call_then_branch(&body, &[0x85, 0xc0, 0x74, 1, 0xc3, 0xc3]);
                let ret = &report["entries"][1]["summary"]["returns"][0];
                let outcome = &report["caller_predicates"][0]["outcome"];
                let edges = &outcome["by_return"][0]["by_edge"];
                assert_eq!(edges.as_array().map(Vec::len), Some(2), "{outcome} {ret}");
                for i in 0..2 {
                    let input = &ret["incoming_cases"][i];
                    assert_eq!(input["edge"], edges[i]["edge"]);
                    assert_eq!(edges[i]["taken"], input["bits"]["rax"]["value"] == 0);
                }
                if right == 0 {
                    assert_eq!(outcome["reason"], "different_outcomes");
                    assert!(outcome["taken"].is_null());
                    assert_eq!(outcome["callee_branch"]["site"], 0x1022);
                    assert_eq!(outcome["callee_branch"]["relation"], "same");
                    let inverse = call_then_branch(&body, &[0x85, 0xc0, 0x75, 1, 0xc3, 0xc3]);
                    let link = &inverse["caller_predicates"][0]["outcome"]["callee_branch"];
                    assert_eq!(link["relation"], "inverted");
                    assert!(link["form"]["text"].as_str().unwrap().contains("entry.rcx"));
                } else {
                    assert_eq!(outcome["taken"], false);
                }
            }
        }

        #[test]
        fn survey_keeps_correlated_carry_and_zero_for_branches_and_moves() {
            // CF and ZF are complementary, so BE always holds.
            let body = [
                0x85, 0xc9, 0x74, 6, 0x31, 0xc0, 0x83, 0xf8, 1, 0xc3, 0x31, 0xc0, 0xc3,
            ];
            let report = call_then_branch(&body, &[0x76, 1, 0xc3, 0xc3]);
            let p = &report["caller_predicates"][0];
            assert_eq!(p["outcome"]["taken"], true, "{p}");
            for loc in ["cf", "zf"] {
                assert!(p["bindings"][loc]["caller_binding"]["flag"].is_null());
            }
            let report = call_then_branch(&body, &[0x0f, 0x46, 0xc2, 0xc3]);
            let s = &report["behavior"]["selections"][0];
            assert_eq!(s["selected_operand"], "source", "{s}");
            assert_eq!(s["outcome"]["by_return"].as_array().unwrap().len(), 2);
        }

        #[test]
        fn survey_carries_predicate_only_through_a_verified_bare_return() {
            use ir::investigation::survey::survey;
            for body in [&[0xc3][..], &[0xf8, 0xc3][..]] {
                let mut b = with_callee(&[0x48, 0x89, 0xd3, 0xc3]); // rbx = rdx
                b[0x205..0x211].copy_from_slice(&[
                    0x80, 0x3b, 0, // cmp byte ptr [rbx], 0
                    0xe8, 0x33, 0, 0, 0, // call 1040
                    0x74, 1, 0xc3, 0xc3, // je 1010
                ]);
                put(&mut b, TABLE + 4, 0x1011);
                b.copy_within(INFO..INFO + 8, 0x440);
                put(&mut b, DIR + 28, 36);
                for i in [8, 20, 32] {
                    put(&mut b, TABLE + i, 0x2040);
                }
                put(&mut b, TABLE + 24, 0x1040);
                put(&mut b, TABLE + 28, 0x1040 + body.len() as u32);
                b[0x240..0x240 + body.len()].copy_from_slice(body);
                let report = survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
                let tests = report.json["caller_predicates"].as_array().unwrap();
                if body.len() > 1 {
                    assert!(tests.is_empty(), "{tests:?}");
                    continue;
                }
                assert_eq!(tests.len(), 1);
                let p = &tests[0];
                assert_eq!(p["branch"], 0x100d);
                assert_eq!(p["bare_return"]["callee"], 0x1040);
                assert_eq!(
                    p["bindings"]["rbx"]["caller_binding"]["form"], "entry.rdx",
                    "{p}"
                );
                assert!(
                    p["taken_if"]
                        .as_str()
                        .unwrap()
                        .contains("read8(post.rbx)@0x1005")
                );
            }
        }

        #[test]
        fn survey_uses_saved_flag_bits_and_pre_call_nonvolatile_state() {
            use ir::investigation::survey::survey;
            // Preserve the original flags, copy CF into PF and restore.
            // Leaving the PF bit set in the mask makes its source ambiguous.
            for clear in [0xfb, 0xff] {
                let mut b = with_callee(&[
                    0x9c, 0x48, 0x8b, 0x04, 0x24, // pushfq, mov rax,[rsp]
                    0x48, 0x83, 0xe0, 1, // and rax,1
                    0x48, 0xc1, 0xe0, 2, // shl rax,2
                    0x48, 0x83, 0x24, 0x24, clear, // and qword [rsp],mask
                    0x48, 0x09, 0x04, 0x24, 0x9d, 0xc3, // or [rsp],rax, popfq, ret
                ]);
                b[0x200..0x20e].copy_from_slice(&[
                    0xbb, 5, 0, 0, 0, // ebx = 5, unused by the callee
                    0xe8, 0x16, 0, 0, 0, // call 1020
                    0x48, 0x89, 0xd8, 0xc3, // mov rax,rbx, ret
                ]);
                put(&mut b, TABLE + 4, 0x100e);
                let report = survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
                let ret = &report.json["entries"][1]["summary"]["returns"][0];
                let flags = &ret["outputs"];
                assert_eq!(flags["cf"]["text"], "entry.cf", "{ret}");
                if clear == 0xfb {
                    assert_eq!(flags["pf"]["text"], "entry.cf", "{ret}");
                    assert_eq!(ret["bit_proofs"]["pf"]["origin"]["location"], "cf");
                    assert!(ret["bit_proofs"]["pf"]["stores"].as_array().unwrap().len() >= 2);
                } else {
                    assert_eq!(flags["pf"]["status"], "open", "{ret}");
                }
                let u = &report.json["uses"][0];
                assert_eq!(u["read"]["location"], "rbx");
                assert_eq!(u["propagation"]["form"], "0x5", "{u}");
            }
        }

        #[test]
        fn survey_composes_cmov_conditions_until_the_caller_overwrites_flags() {
            use ir::investigation::survey::survey;
            let mut b = with_callee(&[0x31, 0xc0, 0xc3]); // xor eax,eax
            let code = [
                0x48, 0x0f, 0x4a, 0xcb, // cmovp rcx,rbx
                0x48, 0x0f, 0x4b, 0xcb, // cmovnp rcx,rbx
                0x0f, 0x4e, 0xc3, // cmovle eax,ebx
                0x85, 0xc9, // test ecx,ecx
                0x0f, 0x44, 0xc3, // cmove eax,ebx
                0xc3,
            ];
            b[0x205..0x205 + code.len()].copy_from_slice(&code);
            put(&mut b, TABLE + 4, 0x1005 + code.len() as u32);
            let report = survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
            let s = report.json["behavior"]["selections"].as_array().unwrap();
            assert_eq!(s.len(), 3, "{s:?}");
            assert_eq!(s[0]["selected_operand"], "source");
            assert_eq!(s[1]["selected_operand"], "destination");
            assert_eq!(s[2]["selected_operand"], "source");
            assert_eq!(s[2]["width"], 32);
            assert_eq!(s[2]["flag_evidence"].as_object().unwrap().len(), 3);
            assert!(s.iter().all(|v| v["status"] == "constant"), "{s:?}");
        }

        #[test]
        fn survey_rebuilds_a_split_spill_before_binding_the_call() {
            use ir::investigation::survey::survey;
            let mut b = with_callee(&[
                0x51, // push rcx
                0x88, 0x54, 0x24, 3, // mov byte [rsp+3], dl
                0x58, 0xc3, // pop rax, ret
            ]);
            // Different input bytes make reversed slices observable.
            let mut code = vec![0x48, 0xb9];
            code.extend(0x1122_3344_5566_7788u64.to_le_bytes());
            code.extend([
                0xba, 0xaa, 0, 0, 0, // mov edx,0xaa
                0xe8, 12, 0, 0, 0, // call 1020
                0x48, 0x85, 0xc0, 0xc3,
            ]); // test rax,rax
            b[0x200..0x200 + code.len()].copy_from_slice(&code);
            put(&mut b, TABLE + 4, 0x1000 + code.len() as u32);
            let report = survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
            let proof = &report.json["entries"][1]["summary"]["stack_reads"]["4133"]["value_proof"];
            let pieces = proof["pieces"].as_array().unwrap();
            assert_eq!(pieces.len(), 3, "{proof}");
            assert_eq!(pieces[0]["len"], 3);
            assert_eq!(pieces[1]["site"], 0x1021);
            assert_eq!(pieces[2]["byte"], 4);
            assert_eq!(proof["status"], "expression", "{proof}");
            let u = &report.json["uses"][0];
            assert_eq!(u["propagation"]["form"], "0x11223344aa667788", "{u}");
            assert_eq!(u["propagation"]["status"], "constant");
        }

        #[test]
        fn survey_stack_value_proofs_stop_at_aliases_and_fences() {
            use ir::investigation::survey::survey;
            for (barrier, reason) in [
                (&[0x48, 0x89, 0x11][..], "possible_alias"), // mov [rcx],rdx
                (&[0x0f, 0xae, 0xe8][..], "fence"),
                (&[0x48, 0x87, 0x11][..], "atomic"),
                (&[0xff, 0xd2][..], "unknown_call"),
            ] {
                let mut code = vec![0x51]; // push rcx
                code.extend(barrier);
                code.extend([0x58, 0xc3]);
                let b = program(&code);
                let report = survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
                let s = &report.json["entries"][0]["summary"];
                let load = (0x1001 + barrier.len()).to_string();
                let proof = &s["stack_reads"][load]["value_proof"];
                assert_eq!(proof["reason"], reason, "{s}");
                assert_eq!(proof["status"], "open");
                assert_eq!(s["returns"][0]["outputs"]["rax"]["status"], "open");
            }
        }

        #[test]
        fn survey_reuses_arithmetic_across_stack_adjustment_and_direct_call() {
            use ir::investigation::survey::survey;
            let mut b = with_callee(&[0xc3]);
            let code = [
                0x48, 0x83, 0xc1, 0x0b, // add rcx,11
                0x51, // push rcx
                0x48, 0x83, 0xec, 0x20, // sub rsp,32
                0xe8, 18, 0, 0, 0, // call 1020
                0x48, 0x8b, 0x44, 0x24, 0x20, // mov rax,[rsp+32]
                0x48, 0x83, 0xc4, 0x28, 0xc3,
            ];
            b[0x200..0x200 + code.len()].copy_from_slice(&code);
            put(&mut b, TABLE + 4, 0x1000 + code.len() as u32);
            let report = survey(&Analyzer::new(&b).unwrap(), 1).unwrap();
            let s = &report.json["entries"][0]["summary"];
            let read = &s["stack_reads"]["4110"];
            assert_eq!(read["value_proof"]["status"], "expression", "{read}");
            assert_eq!(read["value_proof"]["pieces"][0]["site"], 0x1004);
            let form = s["returns"][0]["outputs"]["rax"]["text"].as_str().unwrap();
            assert!(form.contains("entry.rcx") && form.contains("0xb"), "{form}");
        }

        #[test]
        fn survey_distinguishes_invariant_stack_data_from_loop_updates() {
            use ir::investigation::survey::survey;
            let b = program(&[
                0x48, 0x83, 0xc1, 0x0b, // add rcx,11
                0x51, // push rcx
                0x48, 0xff, 0xca, 0x75, 0xfb, // dec rdx, jne 1005
                0x58, 0xc3, // pop rax, ret
            ]);
            let doc = survey(&Analyzer::new(&b).unwrap(), 1).unwrap().json;
            let ret = &doc["entries"][0]["summary"];
            let proof = &ret["stack_reads"]["4106"]["value_proof"];
            assert_eq!(proof["invariant_writer"], true, "{ret}");
            assert_eq!(proof["status"], "expression", "{proof}");
            assert_eq!(proof["pieces"][0]["site"], 0x1004);

            let b = program(&[
                0x51, // push rcx
                0x48, 0x85, 0xd2, 0x74, 9, // test rdx,rdx, je 100f
                0x48, 0x89, 0x04, 0x24, // mov [rsp],rax
                0x48, 0xff, 0xca, 0xeb, 0xf2, // dec rdx, jmp 1001
                0x58, 0xc3,
            ]);
            let doc = survey(&Analyzer::new(&b).unwrap(), 1).unwrap().json;
            let ret = &doc["entries"][0]["summary"];
            let proof = &ret["stack_reads"]["4111"]["value_proof"];
            assert_eq!(proof["status"], "open", "{ret}");
            assert_eq!(proof["loop_sources"]["header"], 0x1001, "{proof}");
            assert_eq!(proof["loop_sources"]["initial_sites"][0], 0x1000);
            assert_eq!(proof["loop_sources"]["carried_sites"][0], 0x1006);
        }

        #[test]
        fn survey_only_closes_the_bits_read_by_the_caller() {
            use ir::investigation::survey::survey;
            let mut b = with_callee(&[0xc3]);
            let code = [
                0x48, 0x89, 0x10, // mov [rax],rdx (possible alias)
                0x48, 0x8b, 0x4c, 0x24, 0x20, // mov rcx,[rsp+32]
                0xb5, 0x5a, // mov ch,0x5a
                0xe8, 0x11, 0, 0, 0, // call 1020
                0x88, 0xe8, 0xc3, // mov al,ch, ret
            ];
            b[0x200..0x200 + code.len()].copy_from_slice(&code);
            put(&mut b, TABLE + 4, 0x1000 + code.len() as u32);
            let doc = survey(&Analyzer::new(&b).unwrap(), 1).unwrap().json;
            let u = &doc["uses"][0];
            assert_eq!(u["read"]["mask"], 0xff00, "{u}");
            assert_eq!(u["propagation"]["status"], "open");
            assert_eq!(u["consumed_bits"]["form"], "0x5a00", "{u}");
            assert_eq!(u["consumed_bits"]["status"], "constant");
        }

        #[test]
        fn survey_links_a_projected_register_to_the_spill_and_its_caller_read() {
            use ir::investigation::survey::survey;
            let mut b = with_callee(&[0x48, 0x89, 0xc8, 0xc3]); // rax = rcx
            let code = [
                0x48, 0x8d, 0x41, 0x0b, // lea rax,[rcx+11]
                0x50, 0x59, // push rax, pop rcx
                0xe8, 0x15, 0, 0, 0, // call 1020
                0x48, 0x89, 0xc2, 0xc3, // mov rdx,rax, ret
            ];
            b[0x200..0x200 + code.len()].copy_from_slice(&code);
            put(&mut b, TABLE + 4, 0x1000 + code.len() as u32);
            let doc = survey(&Analyzer::new(&b).unwrap(), 1).unwrap().json;
            let item = &doc["behavior"]["stack"]["caller_examples"][0];
            assert_eq!(item["input"], "rcx", "{}", doc["uses"][0]);
            assert_eq!(item["location"], "rax");
            assert_eq!(item["load"], 0x1005);
            let follow = |key: &str| {
                doc.pointer(item[key].as_str().unwrap().strip_prefix('#').unwrap())
                    .unwrap()
            };
            assert_eq!(
                follow("load_evidence")["value_proof"]["pieces"][0]["site"],
                0x1004
            );
            assert_eq!(follow("evidence")["read"]["at"], 0x100b);
        }

        #[test]
        fn survey_tracks_register_carry_and_caller_demand() {
            use ir::investigation::survey::survey;
            let mut b = with_callee(&[
                0xb9, 8, 0, 0, 0, // ecx = 8
                0x48, 0x85, 0xc9, 0x74, 17, // while rcx != 0
                0x48, 0x89, 0xc8, 0x48, 0x21, 0xd0, // rax = rcx & rdx
                0x48, 0x31, 0xca, 0x48, 0xd1, 0xe0, // rdx ^= rcx, rax <<= 1
                0x48, 0x89, 0xc1, 0xeb, 0xea, // rcx = rax, repeat
                0x48, 0x8b, 0x1a, 0x48, 0x85, 0xdb, 0xc3, // rbx = *rdx, test rbx
            ]);
            let continuation = [0x74, 1, 0xc3, 0xc3];
            b[0x205..0x209].copy_from_slice(&continuation);
            put(&mut b, TABLE + 4, 0x1009);
            let a = Analyzer::new(&b).unwrap();
            let report = survey(&a, 2).unwrap();
            assert_eq!(report.json, survey(&a, 1).unwrap().json);
            let use_site = &report.json["uses"][0];
            assert_eq!(use_site["read"]["location"], "zf");
            assert_eq!(use_site["read"]["role"], "branch");
            let callee = &report.json["entries"][1]["summary"];
            let pair = &callee["sums"][0]["pair"];
            assert_eq!(pair["conserved_bits"], 64, "{callee}");
            let expr = &callee["returns"][0]["outputs"]["rbx"];
            assert_eq!(expr["text"], "read64(u64(entry.rdx + 0x8))@0x103b");
            assert_eq!(use_site["status"], "expression");
        }

        #[test]
        fn survey_respects_subregister_writes_and_external_calls() {
            use ir::investigation::survey::survey;
            for (code, expected) in [
                (&[0xb1, 3, 0xff, 0xe1][..], Some(!255u64)), // mov cl,3 then jmp rcx
                (&[0x31, 0xc9, 0xff, 0xe1][..], None),       // xor ecx,ecx then jmp rcx
                (&[0xff, 0xd0, 0xff, 0xe1][..], None),       // intervening call rax
            ] {
                let mut b = with_callee(&[0xc3]);
                b[0x205..0x209].copy_from_slice(code);
                put(&mut b, TABLE + 4, 0x1009);
                let a = Analyzer::new(&b).unwrap();
                let report = survey(&a, 1).unwrap();
                let reads = report.json["uses"].as_array().unwrap();
                let rcx = reads
                    .iter()
                    .find(|r| r["site"] == 0x1000 && r["read"]["location"] == "rcx");
                assert_eq!(
                    rcx.map(|r| r["read"]["mask"].as_u64().unwrap()),
                    expected,
                    "{reads:?}"
                );
            }
        }

        #[test]
        fn stacked_flags_survive_edits_without_inventing_control_bits() {
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1fe0, 64).unwrap();
            let f = lift(&[0x9c, 0x58, 0xc3]);
            let inputs = BTreeMap::from([(Rsp, 0x2000), (ImageBase, 0x140000000)]);
            let r = f.run_with_memory(&inputs, &mem, 100).unwrap();
            assert_eq!(
                r.outputs[&Rax],
                Bits {
                    known: !(0x3c_7300 | 0xcd5),
                    value: 2
                }
            );
            // Save flags, replace CF from PF, restore after the logical
            // operations destroyed the processor's current status flags.
            let image = with_callee(&[
                0x9c, 0x48, 0x8b, 0x04, 0x24, 0x48, 0x83, 0xe0, 4, 0x48, 0xc1, 0xe8, 2, 0x48, 0x83,
                0x24, 0x24, 0xfe, 0x48, 0x09, 0x04, 0x24, 0x9d, 0xc3,
            ]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let a = f.flow().unwrap();
            let s = &a.control.calls[&0x1000];
            assert_eq!(s.results[&Cf].from_input, Some(s.inputs[&Pf]));
            let (opt, _) = f.optimize().unwrap();
            for pattern in 0..128u64 {
                let mut state = inputs.clone();
                for (i, flag) in ir::Location::FLAGS.into_iter().enumerate() {
                    state.insert(flag, (pattern >> i) & 1);
                }
                let (r, _) = f.run_checked(&opt, &state, &mem, 1000).unwrap();
                for loc in ir::Location::FLAGS {
                    let expected = if loc == Cf { Pf } else { loc };
                    assert_eq!(r.outputs[&loc].concrete(Type::I1), Some(state[&expected]));
                }
                assert_eq!(r.outputs[&Rsp].concrete(Type::I64), Some(0x2000));
            }
        }

        fn generated(code: &[u8]) -> Box<ir::backend::Fragment> {
            let bytes = program(code);
            let a = Analyzer::new(&bytes).unwrap();
            let outcome = ir::backend::compile(&a, 0x1000).unwrap();
            let ir::backend::Outcome::Compiled(f) = outcome else {
                panic!("expected fragment: {outcome:?}")
            };
            f
        }

        fn anchored(code: &[u8], full: bool) -> Vec<ir::backend::SourceSlot> {
            let bytes = program(code);
            let a = Analyzer::new(&bytes).unwrap();
            let f = ir::lift_at(&a, 0x1000).unwrap();
            let f = if full { f.optimize().unwrap().0 } else { f };
            ir::backend::source_layout(&a, &f).unwrap()
        }

        #[test]
        fn source_slots_keep_rvas_native_division_and_unverified_transfers() {
            let slots = anchored(&[0x48, 0x89, 0xc8, 0xc3], false);
            assert_eq!(slots[0].encoding.as_deref(), Some(&[0x48, 0x8b, 0xc1][..]));
            assert_eq!(slots[1].rva, 0x1003);
            let slots = anchored(&[0xba, 0, 0, 0, 0, 0x48, 0xf7, 0xf1, 0xc3], false);
            assert_eq!(slots[1].reason, Some("native_division"));
            assert!(slots[1].encoding.is_none());
            assert_eq!(slots[2].rva, 0x1008);
            let end = anchored(&[0x48, 0x8b, 1], false);
            assert_eq!(end.len(), 1);
            assert_eq!(end[0].encoding.as_deref(), Some(&[0x48, 0x8b, 1][..]));
            let indirect = anchored(&[0xff, 0xe0], false);
            assert_eq!(indirect[0].reason, Some("original_transfer"));
            assert!(indirect[0].encoding.is_none());
        }

        #[test]
        fn optimized_slots_cover_constant_and_zero_idiom_only_with_matching_flags() {
            for code in [&[0x31, 0xc0, 0xc3][..], &[0xb8, 1, 0, 0, 0, 0xc3]] {
                let slots = anchored(code, true);
                assert_eq!(slots.len(), 2);
                assert_eq!(slots[0].encoding.as_ref().unwrap().len(), code.len() - 1);
            }
            let bytes = program(&[0x31, 0xc0, 0xc3]);
            let a = Analyzer::new(&bytes).unwrap();
            let mut opt = ir::lift_at(&a, 0x1000).unwrap().optimize().unwrap().0;
            let block = opt.blocks.get_mut(&0x1000).unwrap();
            let d = block
                .definitions
                .iter_mut()
                .find(|d| d.op == Op::Undefined)
                .unwrap();
            d.op = Op::Constant { bits: 0 };
            assert!(ir::backend::source_layout(&a, &opt).is_err());
        }

        #[test]
        fn optimized_pop_preserves_load_and_requires_exact_rsp_adjustment() {
            let code = [0x55, 0x48, 0x89, 0xe5, 0xb8, 0x01, 0, 0, 0, 0x5d, 0xc3];
            let bytes = program(&code);
            let a = Analyzer::new(&bytes).unwrap();
            let mut opt = ir::lift_at(&a, 0x1000).unwrap().optimize().unwrap().0;
            let slots = ir::backend::source_layout(&a, &opt).unwrap();
            assert_eq!(slots[3].reason, Some("frame_or_padding"));
            let b = opt.blocks.get_mut(&0x1000).unwrap();
            assert!(
                b.definitions
                    .iter()
                    .any(|d| d.rva == 0x1009 && matches!(d.op, Op::Load { .. }))
            );
            b.definitions
                .iter_mut()
                .find(|d| d.op == Op::Constant { bits: 8 })
                .unwrap()
                .op = Op::Constant { bits: 16 };
            assert!(ir::backend::source_layout(&a, &opt).is_err());
        }

        #[test]
        fn backend_folds_width_changes_and_rechecks_leaf_results() {
            let code = [0x8b, 1, 0x48, 0x98, 0x48, 0x01, 0xd0, 0xc3]; // mov eax,[rcx], cdqe, add rax,rdx
            let f = generated(&code);
            assert_eq!((f.original_instructions, f.instructions.len()), (4, 3));
            assert_eq!(&f.bytes[..3], &[0x48, 0x63, 1]);
            let source = lift(&code);
            let target = lift(&f.bytes);
            for x in [0i32, -1, 42, i32::MIN, i32::MAX] {
                let mut m = ir::Snapshot::default();
                m.insert(0x2000, &x.to_le_bytes()).unwrap();
                for y in [0, 1, u64::MAX, 1 << 63] {
                    let args = BTreeMap::from([(Rcx, 0x2000), (Rdx, y)]);
                    let a = source.run_with_memory(&args, &m, 500).unwrap();
                    let b = target.run_with_memory(&args, &m, 500).unwrap();
                    assert_eq!(
                        (a.outputs, a.loads, a.written),
                        (b.outputs, b.loads, b.written)
                    );
                }
            }
        }

        #[test]
        fn backend_fixups_follow_shortening_and_pc_relative_data() {
            use ir::backend::Reference;
            let f = generated(&[0x74, 0x08, 0x90, 0x48, 0x8b, 0x05, 0x10, 0, 0, 0, 0xc3]);
            assert_eq!(f.bytes[1], 7);
            assert_eq!(f.instructions[0].decoded.direct_target(), Some(0x1009));
            assert!(matches!(
                f.fixups[0].target,
                Reference::Local { block_rva: 0x100a }
            ));
            assert!(matches!(
                f.fixups[1].target,
                Reference::Image { rva: 0x101a }
            ));
            assert_eq!(f.fixups[1].offset, 5);
            assert_eq!(f.bytes[5], 0x11);
            let f = generated(&[0x75, 0xfe, 0xc3]);
            assert_eq!(f.bytes, [0x75, 0xfe, 0xc3]);
        }

        #[test]
        fn backend_keeps_stops_traps_and_unsupported_effects_distinct() {
            use ir::backend::{Boundary, Outcome, compile};
            let f = generated(&[0xff, 0xe0]);
            assert_eq!(f.bytes, [0xcc]);
            assert!(matches!(f.boundaries[&0], Boundary::Frontier { .. }));
            let f = generated(&[0xcd, 0x29]);
            assert_eq!(f.bytes, [0xcd, 0x29]);
            assert!(matches!(
                f.boundaries[&0],
                Boundary::Trap {
                    vector: Some(0x29),
                    ..
                }
            ));
            let f = generated(&[0x48, 0x8b, 0x01]);
            assert_eq!(f.bytes, [0x48, 0x8b, 0x01]);
            assert!(f.check_end_boundary(None).is_err());
            assert!(f.check_end_boundary(Some(2)).is_err());
            f.check_end_boundary(Some(3)).unwrap();
            for code in [&[0xf3, 0xaa, 0xc3][..], &[0xdb, 0xe3, 0xc3]] {
                let bytes = program(code);
                assert!(matches!(
                    compile(&Analyzer::new(&bytes).unwrap(), 0x1000).unwrap(),
                    Outcome::Excluded(_)
                ));
            }
            let bytes = program(&[0x48, 0x01, 0xc8, 0xcc]);
            assert!(matches!(
                compile(&Analyzer::new(&bytes).unwrap(), 0x1000).unwrap(),
                Outcome::SpillRisk
            ));
        }

        #[test]
        fn backend_fails_closed_on_bad_frames_and_unproven_divide() {
            let bad_frame = with_callee(&[0xc3]);
            assert!(ir::backend::compile(&Analyzer::new(&bad_frame).unwrap(), 0x1000).is_err());
            let mut ok = bad_frame;
            let code = [
                0x48, 0x83, 0xec, 0x28, 0xe8, 0x17, 0, 0, 0, 0x48, 0x83, 0xc4, 0x28, 0xc3,
            ];
            ok[0x200..0x200 + code.len()].copy_from_slice(&code);
            put(&mut ok, TABLE + 4, 0x1000 + code.len() as u32);
            let ir::backend::Outcome::Compiled(f) =
                ir::backend::compile(&Analyzer::new(&ok).unwrap(), 0x1000).unwrap()
            else {
                panic!()
            };
            assert_eq!(f.rsp_deltas[&0x1000], -40);
            assert_eq!(f.rsp_deltas[&0x1009], 0);
            assert_eq!(f.allocation.checked_calls, 1);
            assert_eq!(f.instructions[1].decoded.direct_target(), Some(0x1020));
            let bad = program(&[0x48, 0xf7, 0xf1, 0xc3]);
            assert!(ir::backend::compile(&Analyzer::new(&bad).unwrap(), 0x1000).is_err());
            let f = generated(&[0x90, 0x90, 0xba, 0, 0, 0, 0, 0x48, 0xf7, 0xf1, 0xc3]);
            let guard = f
                .instructions
                .iter()
                .find(|s| s.decoded.mnemonic == "jrcxz")
                .unwrap();
            let target = guard.decoded.direct_target().unwrap() as u32 - 0x1000;
            assert!(matches!(
                f.boundaries[&target],
                ir::backend::Boundary::DivideError { width: 64, .. }
            ));
        }

        #[test]
        fn pressure_accounts_for_live_values_and_separate_register_banks() {
            let f = lift(&[0xcc]);
            let p = f.register_pressure().unwrap();
            let peak = p.summary.peak;
            assert_eq!(
                (peak.peak_live_values, peak.peak_gpr, peak.peak_xmm),
                (90, 14, 16)
            );
            assert!(p.summary.no_spill_candidate);
            let p = lift(&[0x48, 0x01, 0xc8, 0xcc]).register_pressure().unwrap();
            assert!(p.summary.would_spill_14_gpr);
            assert!(!p.summary.would_spill_xmm);
            // Backedge and fallthrough share the same parameter bindings.
            let f = lift(&[0x74, 0xfe, 0xc3]);
            let p = f.register_pressure().unwrap();
            assert_eq!(p.blocks.len(), 2);
            assert_eq!(p.summary.peak.peak_live_values, 8);
            assert_eq!(p.summary.peak.peak_gpr, 1);
            assert!(p.blocks.iter().all(|b| b.peak.peak_live_values == 8));
            // JNE adds a distinct inverted predicate alongside the outgoing ZF.
            let p = lift(&[0x75, 0xfe, 0xc3]).register_pressure().unwrap();
            assert_eq!(
                (p.summary.peak.peak_live_values, p.summary.peak.peak_gpr),
                (9, 2)
            );
        }

        #[test]
        fn pressure_separates_call_results_from_values_live_across_calls() {
            let mut image = with_callee(&[0xc3]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let p = f.backend_contract().unwrap();
            assert_eq!(p.calls[0].live_through, 0);
            assert!(p.summary.no_spill_candidate);
            assert_eq!(p.callees[&0x1000].summary.entry_rva, 0x1020);
            image[0x205] = 0xcc;
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let p = f.register_pressure().unwrap();
            assert!(p.callees.is_empty());
            let c = &p.calls[0];
            assert_eq!((c.live_through, c.gpr_through, c.xmm_through), (82, 13, 32));
            assert_eq!((c.excess_gpr, c.excess_xmm), (6, 22));
            assert!(c.volatile_homes.contains(&Rcx));
            assert!(!c.volatile_homes.contains(&Rax));
            assert!(c.volatile_homes.contains(&Vector { reg: 7, lane: 3 }));
            assert!(!c.volatile_homes.contains(&Vector { reg: 7, lane: 1 }));
            assert!(p.summary.would_require_spill);
            image[0x220] = 0xcc;
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let p = f.register_pressure().unwrap();
            assert!(!p.calls[0].has_return);
            assert_eq!(p.calls[0].live_through, 0);
        }

        #[test]
        fn backend_cli_is_static_json_and_reports_findings() {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("fixture.exe");
            fs::write(&path, program(&[0xf3, 0x48, 0xab, 0xc3])).unwrap();
            let out = Command::new(env!("CARGO_BIN_EXE_volcanica"))
                .arg("backend-contract")
                .arg(&path)
                .args(["--entry", "1000"])
                .output()
                .unwrap();
            assert!(out.status.success());
            let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(data["schema"], "volcanica.backend.x64.v1");
            assert_eq!(data["budget"]["gpr"], 14);
            assert_eq!(data["ir_findings"]["unsupported_memory_loop"], 1);
            assert_eq!(data["partial"], true);
            assert_eq!(data["function"]["blocks"][0]["peak_live_values"], 90);
            assert_eq!(data["function"]["no_spill_candidate"], true);
            assert!(data.get("execution").is_none());
        }

        #[test]
        fn direct_calls_check_stack_layout_return_slot_and_shared_budget() {
            let args = BTreeMap::from([(Rsp, 0x2000), (ImageBase, 0x140000000)]);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1ff8, 40).unwrap();
            // mov rax,[rsp] returns the saved absolute continuation.
            let image = with_callee(&[0x48, 0x8b, 4, 0x24, 0xc3]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let (opt, _) = f.optimize().unwrap();
            let (run, check) = f.run_checked(&opt, &args, &mem, 200).unwrap();
            assert_eq!(run.calls, BTreeMap::from([(0x1000, 1)]));
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(0x140001005));
            assert_eq!((run.loads, run.stores, run.written.len()), (2, 1, 8));
            assert!(
                f.run_with_memory(&args, &mem, check.original_steps - 1)
                    .unwrap_err()
                    .to_string()
                    .contains("step limit")
            );
            let mut short = ir::Snapshot::default();
            short.scratch(0x1ff8, 39).unwrap();
            let mut unaligned = args.clone();
            unaligned.insert(Rsp, 0x2008);
            let mut unknown = args.clone();
            unknown.remove(&ImageBase);
            for (state, memory, message) in [
                (&args, &short, "shadow space"),
                (&unaligned, &mem, "unaligned"),
                (&unknown, &mem, "unknown imagebase"),
            ] {
                let err = opt.run_with_memory(state, memory, 200).unwrap_err();
                assert!(format!("{err:#}").contains(message), "{err:#}");
            }
            for (body, message) in [
                (
                    &[0x48, 0x89, 0x0c, 0x24, 0xc3][..],
                    "unexpected return address",
                ),
                (&[0x48, 0x83, 0xc4, 8, 0xc3], "did not restore RSP"),
            ] {
                let image = with_callee(body);
                let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
                for form in [&f, &f.optimize().unwrap().0] {
                    let err = form.run_with_memory(&args, &mem, 200).unwrap_err();
                    assert!(format!("{err:#}").contains(message), "{err:#}");
                }
            }
        }

        #[test]
        fn direct_calls_require_verified_targets_inputs_results_and_continuations() {
            let image = with_callee(&[0xc3]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            for defect in 0..4 {
                let mut invalid = f.clone();
                let Exit::Call { site } = &mut invalid.blocks.get_mut(&0x1000).unwrap().exit else {
                    panic!("expected call");
                };
                match defect {
                    0 => site.continuation.rva += 1,
                    1 => {
                        site.inputs.remove(&Rsp);
                    }
                    2 => {
                        site.outputs.remove(&Rax);
                    }
                    _ => site.target_rva += 1,
                }
                assert!(invalid.verify().is_err());
                assert!(invalid.optimize().is_err());
            }
        }

        #[test]
        fn inferred_and_unrecorded_calls_stop_before_the_transfer() {
            for (image, kind) in [
                (call_gap(&[0xc3]), ir::FrontierKind::InferredEntry),
                (call_gap(&[0xcc]), ir::FrontierKind::Gap),
            ] {
                let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
                let (opt, _) = f.optimize().unwrap();
                let (run, _) = f
                    .run_checked(&opt, &BTreeMap::new(), &ir::Snapshot::default(), 256)
                    .unwrap();
                assert_eq!(run.return_rva, None);
                assert!(run.calls.is_empty());
                let stop = run.frontier.unwrap();
                assert_eq!((stop.kind, stop.transfer), (kind, ir::Transfer::DirectCall));
                assert_eq!(stop.target, ir::TargetExpr::Rva { rva: 0x1020 });
                assert!(!stop.verified);
                assert_eq!(stop.continuation_rva, Some(0x1005));
            }
        }

        #[test]
        fn indirect_exits_keep_target_state_and_validate_ssa() {
            let f = lift(&[0x48, 0x89, 0xd0, 0xff, 0xd0, 0xc3]);
            let input = BTreeMap::from([(Rdx, 0x1005)]);
            let (opt, _) = f.optimize().unwrap();
            let (run, _) = f
                .run_checked(&opt, &input, &ir::Snapshot::default(), 500)
                .unwrap();
            assert_eq!(run.callee_stack, [0x1000]);
            assert_eq!(run.visits.len(), 1);
            assert_eq!(run.outputs[&Rax].value, 0x1005);
            let stop = run.frontier.unwrap();
            assert_eq!(
                (stop.kind, stop.site_rva),
                (ir::FrontierKind::IndirectCall, 0x1003)
            );
            assert_eq!(
                stop.target,
                ir::TargetExpr::Register {
                    value: run.outputs[&Rax]
                }
            );
            for defect in 0..7 {
                let mut invalid = f.clone();
                let Exit::UnknownTarget { site } =
                    &mut invalid.blocks.get_mut(&0x1000).unwrap().exit
                else {
                    panic!()
                };
                match defect {
                    0 => site.frontier.site_rva += 1,
                    1 => site.continuation.as_mut().unwrap().rva += 1,
                    2 => {
                        site.frontier.target = ir::TargetExpr::Register {
                            value: site.inputs[&Zf],
                        }
                    }
                    3 => {
                        site.inputs.insert(Rsp, site.inputs[&Cf]);
                    }
                    4 => site.frontier.verified = true,
                    5 => {
                        site.continuation = None;
                    }
                    _ => {
                        site.inputs.remove(&Rsp);
                    }
                }
                assert!(invalid.verify().is_err());
                assert!(invalid.optimize().is_err());
            }
            for code in [&[0xff, 0x20][..], &[0xff, 0xe0]] {
                let f = lift(code);
                let run = f.run(&BTreeMap::new(), 256).unwrap();
                let stop = run.frontier.unwrap();
                assert_eq!(stop.kind, ir::FrontierKind::IndirectJump);
                assert!(stop.continuation_rva.is_none());
                assert_eq!((run.loads, run.stores), (0, 0));
            }
        }

        #[test]
        fn mov_immediate_requires_an_intact_register_and_the_preferred_layout() {
            let mut image = with_callee(&[0xc3]);
            let base = 0x140000000u64;
            image[OPT + 24..OPT + 32].copy_from_slice(&base.to_le_bytes());
            let mut code = vec![0x48, 0xb8];
            code.extend((base + 0x1020).to_le_bytes());
            code.extend([0x31, 0xd2, 0xff, 0xd0, 0xc3]);
            image[0x200..0x200 + code.len()].copy_from_slice(&code);
            put(&mut image, TABLE + 4, 0x1000 + code.len() as u32);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let Exit::Call { site } = &f.blocks[&0x1000].exit else {
                panic!()
            };
            assert_eq!((site.target_rva, site.preferred_base), (0x1020, Some(base)));
            let args = BTreeMap::from([(Rsp, 0x2000), (ImageBase, base)]);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1ff8, 40).unwrap();
            let (run, _) = f
                .run_checked(&f.optimize().unwrap().0, &args, &mem, 500)
                .unwrap();
            assert_eq!(run.return_rva, Some(0x100e));
            let mut wrong = args.clone();
            wrong.insert(ImageBase, base + 0x10000);
            assert!(f.run_with_memory(&wrong, &mem, 500).is_err());
            for clobber in [[0xb0, 0x30], [0x31, 0xc0], [0x89, 0xc8]] {
                image[0x20a..0x20c].copy_from_slice(&clobber);
                let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
                assert_eq!(f.frontier_counts()[&ir::FrontierKind::IndirectCall], 1);
            }
            let image = program(&[0xb8, 0, 0x10, 0, 0, 0xff, 0xe0]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            assert!(matches!(f.blocks[&0x1000].exit, Exit::DirectJump { .. }));
            assert!(
                f.optimize()
                    .unwrap()
                    .0
                    .run(&BTreeMap::from([(ImageBase, 0)]), 200)
                    .unwrap_err()
                    .to_string()
                    .contains("step limit")
            );
            // Only the static MOV/JMP pair reaches the return. No CFG guess.
            let image = program(&[0xb8, 8, 0x10, 0, 0, 0xff, 0xe0, 0x62, 0xc3]);
            let a = Analyzer::new(&image).unwrap();
            let f = ir::lift_at(&a, 0x1000).unwrap();
            assert_eq!(a.at(0x1000).unwrap().blocks.len(), 1);
            let (run, _) = f
                .run_checked(
                    &f.optimize().unwrap().0,
                    &BTreeMap::from([(ImageBase, 0)]),
                    &mem,
                    200,
                )
                .unwrap();
            assert_eq!(run.return_rva, Some(0x1008));
            assert_eq!(run.outputs[&Rax].value, 0x1008);
            // A second entry at the jump invalidates the same-block proof.
            let image = program(&[0x74, 5, 0xb8, 9, 0x10, 0, 0, 0xff, 0xe0, 0xc3]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            assert_eq!(f.frontier_counts()[&ir::FrontierKind::IndirectJump], 1);
        }

        #[test]
        fn conditional_cross_range_stops_only_on_the_taken_path() {
            let mut image = with_callee(&[0xc3]);
            image[0x200..0x203].copy_from_slice(&[0x74, 0x1e, 0xc3]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let (opt, _) = f.optimize().unwrap();
            for taken in [0, 1] {
                let (run, _) = f
                    .run_checked(
                        &opt,
                        &BTreeMap::from([(Zf, taken)]),
                        &Default::default(),
                        512,
                    )
                    .unwrap();
                if taken == 0 {
                    assert_eq!(run.return_rva, Some(0x1002));
                } else {
                    assert_eq!(run.frontier.unwrap().kind, ir::FrontierKind::CrossRange);
                }
            }
            assert!(opt.run(&Default::default(), 512).is_err());
            // The fallthrough is outside the range too.
            put(&mut image, TABLE + 4, 0x1002);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let opt = f.optimize().unwrap().0;
            for (zf, kind) in [
                (0, ir::FrontierKind::Gap),
                (1, ir::FrontierKind::CrossRange),
            ] {
                let (run, _) = f
                    .run_checked(&opt, &BTreeMap::from([(Zf, zf)]), &Default::default(), 512)
                    .unwrap();
                assert_eq!(run.frontier.unwrap().kind, kind);
            }
            // Local taken edge with range-ending fallthrough.
            let f = lift(&[0x74, 0xfe]);
            let run = f.run(&BTreeMap::from([(Zf, 0)]), 512).unwrap();
            assert_eq!(run.frontier.unwrap().kind, ir::FrontierKind::Gap);
            assert!(f.run(&BTreeMap::from([(Zf, 1)]), 512).is_err());
        }

        #[test]
        fn nested_jump_stop_never_synthesizes_a_return() {
            let image = with_callee(&[0xff, 0x21]); // jmp [rcx]
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1ff8, 40).unwrap();
            let args = BTreeMap::from([(Rsp, 0x2000), (ImageBase, 0)]);
            let (run, _) = f
                .run_checked(&f.optimize().unwrap().0, &args, &mem, 1000)
                .unwrap();
            assert_eq!(run.callee_stack, [0x1000, 0x1020]);
            assert_eq!((run.stores, run.loads, run.return_rva), (1, 0, None));
            assert_eq!(run.outputs[&Rsp].value, 0x1ff8);
            assert_eq!(run.frontier.unwrap().site_rva, 0x1020);

            // The callee's only RET is infeasible: xor eax,eax / jne ret / jmp [rcx].
            let image = with_callee(&[0x31, 0xc0, 0x75, 2, 0xff, 0x21, 0xc3]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let (opt, _) = f.optimize().unwrap();
            let (run, _) = f.run_checked(&opt, &args, &mem, 1000).unwrap();
            assert_eq!(run.frontier.unwrap().site_rva, 0x1024);
            assert_eq!(run.return_rva, None);
            assert_eq!(run.loads, 0);
        }

        #[test]
        fn recursion_can_return_before_the_limit() {
            // test ecx,ecx / je ret / dec ecx / sub rsp,40 / call entry / add rsp,40 / ret
            let image = program(&[
                0x85, 0xc9, 0x74, 15, 0xff, 0xc9, 0x48, 0x83, 0xec, 40, 0xe8, 0xf1, 0xff, 0xff,
                0xff, 0x48, 0x83, 0xc4, 40, 0xc3,
            ]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1e00, 0x240).unwrap();
            let opt = f.optimize().unwrap().0;
            for n in 0..=3 {
                let args = BTreeMap::from([(Rsp, 0x2008), (ImageBase, 0), (Rcx, n)]);
                let (run, _) = f.run_checked(&opt, &args, &mem, 10000).unwrap();
                if n <= 2 {
                    assert_eq!(run.return_rva, Some(0x1013));
                    assert_eq!(run.callee_stack, [0x1000]);
                    assert_eq!((run.stores, run.loads), (n, n));
                } else {
                    assert_eq!(run.frontier.unwrap().kind, ir::FrontierKind::DepthLimit);
                }
            }
        }

        #[test]
        fn bounded_self_and_mutual_calls_keep_the_stack_on_a_nested_stop() {
            // Each block reserves shadow space, aligns RSP and calls its peer.
            let body = |delta: i32| {
                let mut bytes = vec![0x48, 0x83, 0xec, 40, 0xe8];
                bytes.extend(delta.to_le_bytes());
                bytes.extend([0x48, 0x83, 0xc4, 40, 0xc3]);
                bytes
            };
            let mut mutual = with_callee(&body(-0x29));
            mutual[0x200..0x20e].copy_from_slice(&body(0x17));
            put(&mut mutual, TABLE + 4, 0x100e);
            let args = BTreeMap::from([(Rsp, 0x2008), (ImageBase, 0)]);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1c00, 0x440).unwrap();
            for (image, cycle) in [
                (program(&body(-9)), vec![0x1000]),
                (mutual, vec![0x1000, 0x1020]),
            ] {
                let a = Analyzer::new(&image).unwrap();
                for depth in [0, 1, 2, 3] {
                    let opts = ir::LiftOptions {
                        max_recursion_depth: depth,
                    };
                    let f = if depth == 2 {
                        ir::lift_at(&a, 0x1000)
                    } else {
                        ir::lift_at_with_options(&a, 0x1000, opts)
                    }
                    .unwrap();
                    let (opt, _) = f.optimize().unwrap();
                    let (run, _) = f.run_checked(&opt, &args, &mem, 10000).unwrap();
                    let expected: Vec<_> = cycle
                        .iter()
                        .copied()
                        .cycle()
                        .take(cycle.len() + depth)
                        .collect();
                    assert_eq!(run.callee_stack, expected);
                    assert_eq!(run.return_rva, None);
                    assert_eq!((run.loads, run.stores), (0, (expected.len() - 1) as u64));
                    assert_eq!(run.outputs[&Rsp].value, 0x2008 - run.stores * 48 - 40);
                    assert_eq!(run.frontier.unwrap().kind, ir::FrontierKind::DepthLimit);
                    assert_eq!(f.frontier_counts()[&ir::FrontierKind::DepthLimit], 1);
                }
            }
        }

        #[test]
        fn shifts_preserve_known_bits_and_mask_counts_before_setting_flags() {
            // With unknown RAX, shl eax,1 still introduces one low zero
            // and clears the high dword. SAR copies the sign's knownness.
            for (code, value, known) in [
                (&[0xd1, 0xe0, 0xc3][..], 0, 0xffff_ffff_0000_0001),
                (&[0x48, 0xc1, 0xe8, 63, 0xc3], 0, !1),
                (&[0x48, 0xc1, 0xf8, 63, 0xc3], 0, 0),
                (&[0xb4, 0x80, 0x66, 0xc1, 0xf8, 15, 0xc3], 0xffff, 0xffff),
            ] {
                let f = lift(code);
                let (opt, _) = f.optimize().unwrap();
                let (run, _) = f
                    .run_checked(&opt, &BTreeMap::new(), &ir::Snapshot::default(), 200)
                    .unwrap();
                assert_eq!(run.outputs[&Rax], Bits { value, known });
            }
            let f = lift(&[0x48, 0xc1, 0xe0, 64, 0xc3]);
            let args = BTreeMap::from([(Cf, 1), (Of, 0), (Af, 1), (Zf, 1), (Sf, 0), (Pf, 0)]);
            let (opt, _) = f.optimize().unwrap();
            let (run, _) = f
                .run_checked(&opt, &args, &ir::Snapshot::default(), 200)
                .unwrap();
            for (loc, bit) in args {
                assert_eq!(run.outputs[&loc].concrete(Type::I1), Some(bit));
            }
        }

        #[test]
        fn integer_memory_forms_preserve_access_width_and_order() {
            // shl byte [rcx],1 / adc word [rcx],-1 / imul eax,[rcx],-3 / ret
            let f = lift(&[0xd0, 0x21, 0x66, 0x83, 0x11, 0xff, 0x6b, 1, 0xfd, 0xc3]);
            let mut mem = ir::Snapshot::default();
            mem.insert_writable(0x1000, &[0x81, 0, 0, 0]).unwrap();
            let args = BTreeMap::from([(Rcx, 0x1000)]);
            let (opt, _) = f.optimize().unwrap();
            let (run, _) = f.run_checked(&opt, &args, &mem, 200).unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(0xffff_fffa));
            assert_eq!((run.loads, run.stores, run.written.len()), (3, 2, 2));
            assert_eq!(run.outputs[&Cf].concrete(Type::I1), Some(0));
            assert_eq!(run.outputs[&Zf], Bits::default());
        }

        #[test]
        fn optimize_proven_branch_preserves_unknown_bits_and_source_rvas() {
            // xor eax,eax / jne bad / mov ah,42 / ret / bad: mov eax,[rcx] / ret
            let f = lift(&[0x31, 0xc0, 0x75, 3, 0xb4, 42, 0xc3, 0x8b, 1, 0xc3]);
            let original = f.to_string();
            let (optimized, stats) = f.optimize().unwrap();
            assert_eq!(f.to_string(), original);
            assert_eq!(stats.folded_branches, 1);
            assert_eq!(stats.blocks_before, stats.blocks_after + 1);
            assert!(!optimized.blocks.contains_key(&0x1007));
            assert!(stats.values_before > stats.values_after);
            assert_eq!(optimized.blocks[&0x1000].exit_rva, 0x1002);
            let (run, _) = f
                .run_checked(&optimized, &BTreeMap::new(), &ir::Snapshot::default(), 100)
                .unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(42 << 8));
            assert_eq!(run.outputs[&Af].known, 0);
            assert_eq!(run.outputs[&Df].known, 0);
            assert_eq!(run.return_rva, Some(0x1006));
            assert_eq!(run.loads, 0);
        }

        #[test]
        fn optimizing_loops_revisits_facts_and_keeps_the_entry_external() {
            // mov eax,3 / dec eax / jne dec / ret. The first iteration alone
            // would incorrectly suggest that the loop never exits.
            let f = lift(&[0xb8, 3, 0, 0, 0, 0xff, 0xc8, 0x75, 0xfc, 0xc3]);
            let (opt, stats) = f.optimize().unwrap();
            assert_eq!(stats.folded_branches, 0);
            let empty = BTreeMap::new();
            let memory = ir::Snapshot::default();
            let (run, _) = f.run_checked(&opt, &empty, &memory, 300).unwrap();
            assert_eq!(run.visits[&0x1005], 3);
            assert_eq!(run.outputs[&Rax].value, 0);

            // test eax,eax / je ret / xor eax,eax / jmp entry / ret
            let f = lift(&[0x85, 0xc0, 0x74, 4, 0x31, 0xc0, 0xeb, 0xf8, 0xc3]);
            let (opt, stats) = f.optimize().unwrap();
            assert_eq!(stats.folded_branches, 0);
            assert!(
                opt.run(&empty, 300)
                    .unwrap_err()
                    .to_string()
                    .contains("unknown condition")
            );
            for n in [0, 1, u64::MAX] {
                let (run, _) = f
                    .run_checked(&opt, &BTreeMap::from([(Rax, n)]), &memory, 300)
                    .unwrap();
                assert_eq!(run.visits[&0x1000], 1 + u64::from(n != 0));
            }
            let infinite = lift(&[0xeb, 0xfe]).optimize().unwrap().0;
            assert!(
                infinite
                    .run(&empty, 10)
                    .unwrap_err()
                    .to_string()
                    .contains("step limit")
            );
        }

        #[test]
        fn optimizer_retains_unused_loads_and_checks_their_order() {
            // Both results are overwritten. Their addresses and faults are observable.
            let f = lift(&[0x8b, 1, 0x8b, 2, 0x31, 0xc0, 0xc3]);
            let (opt, _) = f.optimize().unwrap();
            let inputs = BTreeMap::from([(Rcx, 0x100), (Rdx, 0x104)]);
            let mut mem = ir::Snapshot::default();
            mem.insert(0x100, &[0; 7]).unwrap();
            for function in [&f, &opt] {
                let err = function.run_with_memory(&inputs, &mem, 100).unwrap_err();
                let message = format!("{err:#}");
                assert!(message.contains("0x1002") && message.contains("0x107"));
            }
            mem.insert(0x107, &[0]).unwrap();
            assert_eq!(f.run_checked(&opt, &inputs, &mem, 100).unwrap().0.loads, 2);
            let swapped = lift(&[0x8b, 2, 0x8b, 1, 0x31, 0xc0, 0xc3]);
            let err = f.run_checked(&swapped, &inputs, &mem, 100).unwrap_err();
            assert!(err.to_string().contains("trace changed"));
        }

        #[test]
        fn forwarding_preserves_partial_inputs_and_detects_changed_masks() {
            let mem = ir::Snapshot::default();
            let inputs = BTreeMap::new();
            // A double complement copies an unknown value. Making the XOR
            // operands the same ID would turn the unknown output into zero.
            let f = lift(&[
                0x48, 0x89, 0xc8, 0x48, 0xf7, 0xd0, 0x48, 0xf7, 0xd0, 0x48, 0x31, 0xc8, 0xc3,
            ]);
            let (optimized, _) = f.optimize().unwrap();
            let (run, _) = f.run_checked(&optimized, &inputs, &mem, 100).unwrap();
            assert_eq!(run.outputs[&Rax].known, 0);
            // mov ah,0 and mov al,0 agree in bits.value, disagree in bits.known.
            let high = lift(&[0xb4, 0, 0xc3]);
            let low = lift(&[0xb0, 0, 0xc3]);
            let err = high.run_checked(&low, &inputs, &mem, 100).unwrap_err();
            assert!(err.to_string().contains("rax changed"));
        }

        #[test]
        fn partial_writes_track_unknown_bits_and_preserve_known_subregisters() {
            let empty = BTreeMap::new();
            let partial = lift(&[0xb4, 0xaa, 0xc3]).run(&empty, 100).unwrap();
            assert_eq!(
                partial.outputs[&Rax],
                Bits {
                    value: 0xaa00,
                    known: 0xff00
                }
            );
            let extracted = lift(&[0xb4, 0xaa, 0x0f, 0xb6, 0xc4, 0xc3])
                .run(&empty, 100)
                .unwrap();
            assert_eq!(extracted.outputs[&Rax].concrete(Type::I64), Some(0xaa));
            let result = lift(&[0x31, 0xc0, 0xc3]).run(&empty, 100).unwrap();
            assert_eq!(result.outputs[&Rax].concrete(Type::I64), Some(0));
            assert_eq!(result.outputs[&Zf].concrete(Type::I1), Some(1));
            assert_eq!(result.outputs[&Af].known, 0);
            let inc = lift(&[0xfe, 0xc0, 0xc3]);
            let result = inc
                .run(&BTreeMap::from([(Cf, 1), (Df, 1), (Rax, 0xff)]), 100)
                .unwrap();
            assert_eq!(result.outputs[&Rax].value, 0);
            for loc in [Cf, Df, Zf, Pf, Af] {
                assert_eq!(result.outputs[&loc].concrete(Type::I1), Some(1), "{loc}");
            }
            assert!(inc.run(&BTreeMap::from([(Cf, 2)]), 100).is_err());
        }

        #[test]
        fn unknown_control_flow_stops_at_the_source_and_concrete_paths_agree() {
            // test ecx,ecx / je / mov eax,edx / ret
            let f = lift(&[0x85, 0xc9, 0x74, 2, 0x89, 0xd0, 0xc3]);
            let err = f.run(&BTreeMap::new(), 100).unwrap_err().to_string();
            assert!(err.contains("unknown condition") && err.contains("0x1002"));
            for (rcx, expected) in [(0, 19), (1, 24)] {
                let run = f
                    .run(&BTreeMap::from([(Rcx, rcx), (Rax, 19), (Rdx, 24)]), 100)
                    .unwrap();
                assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(expected));
            }
            // When an unknown condition selects equal bits, those bits are known.
            let f = lift(&[0x0f, 0x44, 0xc2, 0xc3]);
            let run = f
                .run(&BTreeMap::from([(Rax, u64::MAX), (Rdx, 0xffff_fffe)]), 100)
                .unwrap();
            assert_eq!(
                run.outputs[&Rax],
                Bits {
                    value: 0xffff_fffe,
                    known: !1
                }
            );
        }

        #[test]
        fn simultaneous_entry_loop_arguments_and_fuel_limit() {
            // Swap rcx and rdx via r8, then dec eax and branch back to entry.
            let f = lift(&[
                0x49, 0x89, 0xc8, 0x48, 0x89, 0xd1, 0x4c, 0x89, 0xc2, 0xff, 0xc8, 0x75, 0xf3, 0x48,
                0x89, 0xc8, 0xc3,
            ]);
            for n in 1..6 {
                let inputs = BTreeMap::from([(Rax, n), (Rcx, 10), (Rdx, 22)]);
                let run = f.run(&inputs, 300).unwrap();
                assert_eq!(
                    run.outputs[&Rax].concrete(Type::I64),
                    Some(if n % 2 == 0 { 10 } else { 22 })
                );
                assert_eq!(run.blocks_executed, n + 1);
                assert!(f.run(&inputs, run.steps).is_ok());
                assert!(f.run(&inputs, run.steps - 1).is_err());
            }
            let infinite = lift(&[0xeb, 0xfe]);
            let err = infinite.run(&BTreeMap::new(), 20).unwrap_err();
            assert!(err.to_string().contains("step limit"));
        }

        #[test]
        fn reject_unmodeled_effects_and_unresolved_control_transfers_with_rva() {
            for (code, reason) in [
                (&[0x0f, 0xc1, 0xc1, 0xc3][..], "unsupported instruction"),
                (&[0x89, 0xcc, 0xc3], "partial stack-pointer"),
                (&[0xe9, 0, 0, 0x20, 0], "nonlocal"),
                (&[0x62], "graph issue"),
                (&[0xf0, 0x0f, 0xab, 0x01, 0xc3], "modifier"),
                (&[0xc2, 8, 0], "control flow"),
            ] {
                let err = ir::lift(&walk(code)).unwrap_err();
                let error = format!("{err:#}");
                assert!(
                    error.contains(reason) && error.contains("0x1000"),
                    "{error}"
                );
            }
        }

        #[test]
        fn stores_preserve_overlaps_unknown_bytes_and_run_isolation() {
            // mov [rcx+1],dl / mov eax,[rcx] / ret
            let f = lift(&[0x88, 0x51, 1, 0x8b, 1, 0xc3]);
            let (opt, _) = f.optimize().unwrap();
            let mut mem = ir::Snapshot::default();
            mem.insert(0x1000, &[0x78]).unwrap();
            mem.scratch(0x1001, 2).unwrap();
            mem.insert_writable(0x1003, &[0x12]).unwrap();
            let inputs = BTreeMap::from([(Rcx, 0x1000), (Rdx, 0xab)]);
            let (run, _) = f.run_checked(&opt, &inputs, &mem, 200).unwrap();
            assert_eq!(
                run.outputs[&Rax],
                Bits {
                    value: 0x1200_ab78,
                    known: !0xff0000
                }
            );
            assert_eq!(run.written[&0x1001].concrete(Type::I8), Some(0xab));
            let read = lift(&[0x8b, 1, 0xc3]);
            let clean = read.run_with_memory(&inputs, &mem, 100).unwrap();
            assert_eq!(
                clean.outputs[&Rax],
                Bits {
                    value: 0x1200_0078,
                    known: !0xffff00
                }
            );
            let (unknown, _) = f
                .run_checked(&opt, &BTreeMap::from([(Rcx, 0x1000)]), &mem, 200)
                .unwrap();
            assert_eq!(unknown.written[&0x1001], Bits::default());
            assert_eq!(unknown.outputs, clean.outputs);
        }

        #[test]
        fn exact_store_forwarding_folds_branches_without_erasing_memory_effects() {
            // Store 42, write a disjoint dword, compare the first dword to 42.
            // The unreachable arm dereferences an unknown address.
            let f = lift(&[
                0xc7, 1, 42, 0, 0, 0, 0x89, 0x51, 4, 0x83, 0x39, 42, 0x75, 3, 0x8b, 1, 0xc3, 0x8b,
                2, 0xc3,
            ]);
            let (opt, stats) = f.optimize().unwrap();
            assert!(stats.forwarded_load_uses > 0);
            assert_eq!(stats.folded_branches, 1);
            assert_eq!(opt.optimize().unwrap().1.rounds, 1);
            let args = BTreeMap::from([(Rcx, 0x1000)]);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1000, 8).unwrap();
            let (run, _) = f.run_checked(&opt, &args, &mem, 200).unwrap();
            assert_eq!((run.loads, run.stores), (2, 2));
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(42));
            assert_eq!(run.written[&0x1004], Bits::default());
            assert!(opt.run(&args, 200).is_err());
        }

        #[test]
        fn cross_block_forwarding_proves_dominance_and_checks_stack_offsets() {
            // push rcx / jmp next / sub rsp,16 / test edx,edx / je join
            // mov [rsp],rdx / join: mov rax,[rsp+16] / ret
            let f = lift(&[
                0x51, 0xeb, 0, 0x48, 0x83, 0xec, 16, 0x85, 0xd2, 0x74, 4, 0x48, 0x89, 0x14, 0x24,
                0x48, 0x8b, 0x44, 0x24, 16, 0xc3,
            ]);
            let (mut opt, stats) = f.optimize().unwrap();
            assert_eq!(stats.cross_block_loads, 1);
            assert_eq!(opt.optimize().unwrap().0.to_string(), opt.to_string());
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1000, 24).unwrap();
            for n in [0, 1] {
                let args = BTreeMap::from([(Rsp, 0x1018), (Rcx, 33), (Rdx, n)]);
                let (run, _) = f.run_checked(&opt, &args, &mem, 300).unwrap();
                assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(33));
                assert_eq!((run.loads, run.stores), (1, 1 + n));
            }
            for d in &mut opt.blocks.get_mut(&0x100f).unwrap().definitions {
                if let Op::Load { forwarded_from, .. } = &mut d.op {
                    *forwarded_from = Some(Value(u32::MAX));
                }
            }
            assert!(opt.verify().is_err());
        }

        #[test]
        fn join_kills_possible_aliases_overlaps_and_disagreeing_writers() {
            // mov [rcx],eax / test r8d,r8d / je join / write / join: mov eax,[rcx]
            for write in [
                &[0xc6, 0x41, 1, 1][..], // partial overlap
                &[0xc6, 2, 1],           // possibly aliasing RDX
                &[0x89, 1],              // identical bits, different store ID
            ] {
                let f = lift(
                    &[
                        &[0x89, 1, 0x45, 0x85, 0xc0, 0x74, write.len() as u8][..],
                        write,
                        &[0x8b, 1, 0xc3],
                    ]
                    .concat(),
                );
                let (opt, stats) = f.optimize().unwrap();
                assert_eq!(stats.cross_block_loads, 0);
                let mut mem = ir::Snapshot::default();
                mem.scratch(0x1000, 8).unwrap();
                for n in [0, 1] {
                    let args = BTreeMap::from([(Rcx, 0x1000), (Rdx, 0x1001), (R8, n)]);
                    let (run, _) = f.run_checked(&opt, &args, &mem, 250).unwrap();
                    assert_eq!((run.loads, run.stores), (1, 1 + n));
                }
            }
        }

        #[test]
        fn unknown_calls_and_loops_bar_cross_block_forwarding() {
            let f = lift(&[0x89, 0x11, 0xeb, 0, 0x8b, 1, 0xc3]);
            assert_eq!(f.optimize().unwrap().1.cross_block_loads, 1);
            let f = lift(&[0x89, 0x11, 0xff, 0xd0, 0x8b, 1, 0xc3]);
            let (opt, stats) = f.optimize().unwrap();
            assert_eq!(stats.cross_block_loads, 0);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1000, 4).unwrap();
            let args = BTreeMap::from([(Rcx, 0x1000), (Rdx, 2)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 256).unwrap();
            assert_eq!((run.stores, run.loads, run.written.len()), (1, 0, 4));
            assert_eq!(run.frontier.unwrap().kind, ir::FrontierKind::IndirectCall);
            // mov [rcx],edx / loop: mov eax,[rcx] / inc [rcx] / dec edx / jne loop
            let f = lift(&[0x89, 0x11, 0x8b, 1, 0xff, 1, 0xff, 0xca, 0x75, 0xf8, 0xc3]);
            let (opt, stats) = f.optimize().unwrap();
            assert_eq!(stats.cross_block_loads, 0);
            let (run, _) = f.run_checked(&opt, &args, &mem, 300).unwrap();
            assert_eq!(run.outputs[&Rax].value, 3);
        }

        #[test]
        fn forwarded_facts_revisit_a_reader_when_a_loop_weakens_the_writer() {
            // eax=1 / again: [rcx]=eax / jmp read / read: cmp [rcx],1
            // jne done / xor eax,eax / jmp again / done: ret
            let f = lift(&[
                0xb8, 1, 0, 0, 0, 0x89, 1, 0xeb, 0, 0x83, 0x39, 1, 0x75, 4, 0x31, 0xc0, 0xeb, 0xf3,
                0xc3,
            ]);
            let (opt, stats) = f.optimize().unwrap();
            assert_eq!(stats.cross_block_loads, 1);
            assert_eq!(stats.folded_branches, 0);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1000, 4).unwrap();
            let args = BTreeMap::from([(Rcx, 0x1000)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 400).unwrap();
            assert_eq!((run.loads, run.stores), (2, 2));
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(0));
        }

        #[test]
        fn cross_block_constant_folds_branch_but_preserves_unused_read() {
            // mov [rcx],42 / jmp next / cmp [rcx],42 / jne bad / ret / bad: mov eax,[rdx] / ret
            let f = lift(&[
                0xc7, 1, 42, 0, 0, 0, 0xeb, 0, 0x83, 0x39, 42, 0x75, 1, 0xc3, 0x8b, 2, 0xc3,
            ]);
            let (opt, stats) = f.optimize().unwrap();
            assert_eq!((stats.cross_block_loads, stats.folded_branches), (1, 1));
            let (_, control) = f.optimize_local_memory().unwrap();
            assert_eq!((control.cross_block_loads, control.folded_branches), (0, 0));
            assert!(control.values_after > stats.values_after);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1000, 4).unwrap();
            let args = BTreeMap::from([(Rcx, 0x1000)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 250).unwrap();
            assert_eq!((run.loads, run.stores), (1, 1));
        }

        #[test]
        fn forwarding_normalizes_stack_offsets_and_preserves_partial_information() {
            // push rcx / sub rsp,16 / mov rax,[rsp+16] / ret
            let f = lift(&[0x51, 0x48, 0x83, 0xec, 16, 0x48, 0x8b, 0x44, 0x24, 16, 0xc3]);
            let (opt, stats) = f.optimize().unwrap();
            assert_eq!(stats.forwarded_load_uses, 1);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1000, 8).unwrap();
            for args in [
                BTreeMap::from([(Rsp, 0x1008)]),
                BTreeMap::from([(Rsp, 0x1008), (Rcx, 42)]),
            ] {
                let (run, _) = f.run_checked(&opt, &args, &mem, 200).unwrap();
                assert_eq!(
                    run.outputs[&Rax].concrete(Type::I64),
                    args.get(&Rcx).copied()
                );
                assert_eq!((run.loads, run.stores), (1, 1));
            }
            // mov [rcx],rdx / mov rax,[rcx] / xor rax,rdx / ret
            // Do not let forwarding manufacture an identical-operand XOR
            // and replace the interpreter's unknown bits with known zeros.
            let f = lift(&[0x48, 0x89, 0x11, 0x48, 0x8b, 1, 0x48, 0x31, 0xd0, 0xc3]);
            let (opt, _) = f.optimize().unwrap();
            let (run, _) = f
                .run_checked(&opt, &BTreeMap::from([(Rcx, 0x1000)]), &mem, 200)
                .unwrap();
            assert_eq!(run.outputs[&Rax], Bits::default());
        }

        #[test]
        fn forwarding_invalidates_overlaps_and_possible_aliases() {
            let args = BTreeMap::from([(Rcx, 0x1000), (Rdx, 0x1002)]);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1000, 8).unwrap();
            for write in [
                &[0xc6, 0x41, 2, 1][..], // mov byte [rcx+2],1
                &[0xc6, 2, 1],           // mov byte [rdx],1
            ] {
                let f = lift(&[&[0xc7, 1, 42, 0, 0, 0][..], write, &[0x8b, 1, 0xc3]].concat());
                let (opt, stats) = f.optimize().unwrap();
                assert_eq!(stats.forwarded_load_uses, 0);
                let (run, _) = f.run_checked(&opt, &args, &mem, 200).unwrap();
                assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(0x1002a));
            }
            // Repeating the same value at a shifted address can change
            // a load even when all bytes originate from the same SSA ID.
            let f = lift(&[0x89, 0x11, 0x89, 0x51, 1, 0x8b, 1, 0xc3]);
            let (opt, stats) = f.optimize().unwrap();
            assert_eq!(stats.forwarded_load_uses, 0);
            let (run, _) = f.run_checked(&opt, &args, &mem, 200).unwrap();
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(0x100202));
        }

        #[test]
        fn memory_effects_survive_dce_and_order_changes_are_detected() {
            // The first store is overwritten. Both instructions remain observable.
            let f = lift(&[0xc6, 1, 1, 0xc6, 1, 2, 0xc3]);
            let other = lift(&[0xc6, 1, 3, 0xc6, 1, 2, 0xc3]);
            let (opt, _) = f.optimize().unwrap();
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x100, 1).unwrap();
            let args = BTreeMap::from([(Rcx, 0x100)]);
            let (run, _) = f.run_checked(&opt, &args, &mem, 100).unwrap();
            assert_eq!(run.stores, 2);
            assert_eq!(run.written[&0x100].value, 2);
            assert!(
                f.run_checked(&other, &args, &mem, 100)
                    .unwrap_err()
                    .to_string()
                    .contains("trace changed")
            );
            let changed = lift(&[0xc6, 1, 1, 0xc6, 1, 3, 0xc3]);
            assert!(
                f.run_checked(&changed, &args, &mem, 100)
                    .unwrap_err()
                    .to_string()
                    .contains("written bytes")
            );
        }

        #[test]
        fn memory_writes_are_bounded_and_require_explicit_permission() {
            let f = lift(&[0x89, 0x11, 0xc3]); // mov [rcx],edx
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x10, 3).unwrap();
            mem.insert(0x13, &[0]).unwrap();
            assert!(mem.scratch(0x11, 4).is_err());
            assert!(mem.insert_writable(u64::MAX, &[1, 2]).is_err());
            assert!(mem.scratch(0, 1_048_577).is_err());
            assert!(mem.scratch(0, 0).is_err());
            for (addr, text) in [
                (0x10, "read-only byte 0x13"),
                (0x20, "missing writable byte 0x20"),
                (u64::MAX - 1, "store wraps"),
            ] {
                let err = f
                    .run_with_memory(&BTreeMap::from([(Rcx, addr)]), &mem, 100)
                    .unwrap_err();
                let msg = format!("{err:#}");
                assert!(msg.contains("0x1000") && msg.contains(text), "{msg}");
            }
            let err = f.run_with_memory(&BTreeMap::new(), &mem, 100).unwrap_err();
            assert!(format!("{err:#}").contains("unknown store address"));
        }

        #[test]
        fn implicit_stack_changes_use_old_addresses_and_preserve_flags() {
            let args = BTreeMap::from([(Rsp, 0x2008), (Rbp, 0x9876), (Cf, 1), (Of, 0), (Df, 1)]);
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x2000, 8).unwrap();
            mem.insert(0x2008, &0x1234u64.to_le_bytes()).unwrap();
            for (code, expected) in [
                (&[0x54, 0x58, 0xc3][..], 0x2008),         // push rsp / pop rax
                (&[0xff, 0x34, 0x24, 0x58, 0xc3], 0x1234), // push [rsp] / pop rax
                (&[0x6a, 0xff, 0x58, 0xc3], u64::MAX),     // sign-extended immediate
            ] {
                let f = lift(code);
                let (opt, _) = f.optimize().unwrap();
                let (run, _) = f.run_checked(&opt, &args, &mem, 100).unwrap();
                assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(expected));
                for loc in [Rsp, Cf, Of, Df] {
                    assert_eq!(run.outputs[&loc].concrete(loc.ty()), Some(args[&loc]));
                }
            }
            let pop = lift(&[0x5c, 0xc3])
                .run_with_memory(&args, &mem, 100)
                .unwrap();
            assert_eq!(pop.outputs[&Rsp].concrete(Type::I64), Some(0x1234));
            let frame = lift(&[0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x20, 0xc9, 0xc3]);
            let (opt, _) = frame.optimize().unwrap();
            let (run, _) = frame.run_checked(&opt, &args, &mem, 200).unwrap();
            for loc in [Rsp, Rbp] {
                assert_eq!(run.outputs[&loc].concrete(loc.ty()), Some(args[&loc]));
            }
        }

        #[test]
        fn memory_survives_loop_backedges_and_checks_store_types() {
            // inc byte ptr [rcx] / dec edx / jne loop / movzx eax,byte ptr [rcx] / ret
            let mut f = lift(&[0xfe, 1, 0xff, 0xca, 0x75, 0xfa, 0x0f, 0xb6, 1, 0xc3]);
            let mut mem = ir::Snapshot::default();
            mem.insert_writable(0x1000, &[254]).unwrap();
            let inputs = BTreeMap::from([(Rcx, 0x1000), (Rdx, 3)]);
            let (opt, _) = f.optimize().unwrap();
            let (run, _) = f.run_checked(&opt, &inputs, &mem, 500).unwrap();
            assert_eq!((run.loads, run.stores), (4, 3));
            assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(1));
            let d = f
                .blocks
                .get_mut(&0x1000)
                .unwrap()
                .definitions
                .iter_mut()
                .find(|d| matches!(d.op, Op::Store { .. }))
                .unwrap();
            let Op::Store {
                source, address, ..
            } = &mut d.op
            else {
                unreachable!()
            };
            *source = *address;
            assert!(f.verify().is_err());
            assert!(f.optimize().is_err());
        }

        #[test]
        fn bit_strings_use_signed_offsets_and_mask_immediate_indexes() {
            // The register form can address the preceding dword. The high bits
            // of the encoded immediate do not select another memory operand.
            let mut mem = ir::Snapshot::default();
            mem.insert_writable(0x1000, &[0, 0, 0, 0x80, 0, 0, 0, 0])
                .unwrap();
            let args = BTreeMap::from([(Rcx, 0x1004), (Rdx, 0xffff_ffff), (Zf, 1)]);
            for (code, cf, stores, expected_byte) in [
                (&[0x0f, 0xa3, 0x11, 0xc3][..], 1, 0, None), // bt [rcx],edx
                (&[0x0f, 0xb3, 0x11, 0xc3], 1, 1, Some((0x1003, 0))), // btr [rcx],edx
                (&[0x0f, 0xba, 0x29, 65, 0xc3], 0, 1, Some((0x1004, 2))), // bts [rcx],65
            ] {
                let f = lift(code);
                let (opt, _) = f.optimize().unwrap();
                let (run, _) = f.run_checked(&opt, &args, &mem, 250).unwrap();
                assert_eq!(run.outputs[&Cf].concrete(Type::I1), Some(cf));
                assert_eq!(run.outputs[&Zf].concrete(Type::I1), Some(1));
                assert_eq!((run.loads, run.stores), (1, stores));
                for loc in [Of, Sf, Af, Pf] {
                    assert_eq!(run.outputs[&loc].known, 0);
                }
                if let Some((address, byte)) = expected_byte {
                    assert_eq!(run.written[&address].concrete(Type::I8), Some(byte));
                }
            }
        }

        #[test]
        fn counts_and_scans_distinguish_zero_input_from_zero_result() {
            for (opcode, arg, result, cf, zf) in [
                (0xbc, 0, 32, 1, 0),
                (0xbc, 1, 0, 0, 1),
                (0xbd, 0, 32, 1, 0),
                (0xbd, 0x8000_0000, 0, 0, 1),
                (0xb8, 0, 0, 0, 1),
                (0xb8, 0x2020_0001, 3, 0, 0),
            ] {
                let f = lift(&[0xf3, 0x0f, opcode, 0xc1, 0xc3]);
                let run = f.run(&BTreeMap::from([(Rcx, arg)]), 100).unwrap();
                assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(result));
                assert_eq!(run.outputs[&Cf].concrete(Type::I1), Some(cf));
                assert_eq!(run.outputs[&Zf].concrete(Type::I1), Some(zf));
                for loc in [Of, Sf, Af, Pf] {
                    assert_eq!(
                        run.outputs[&loc].concrete(Type::I1),
                        (opcode == 0xb8).then_some(0)
                    );
                }
            }
            for opcode in [0xbc, 0xbd] {
                let f = lift(&[0x66, 0x0f, opcode, 0xc1, 0xc3]);
                let run = f
                    .run(&BTreeMap::from([(Rcx, 0x10000), (Rax, u64::MAX)]), 100)
                    .unwrap();
                assert_eq!(run.outputs[&Rax].known, !0xffff);
                assert_eq!(run.outputs[&Zf].value, 1);
                assert_eq!(run.outputs[&Cf].known, 0);
            }
        }

        #[test]
        fn atomic_rmw_variants_require_one_paired_read_write() {
            let mut mem = ir::Snapshot::default();
            mem.insert_writable(0x1000, &7u32.to_le_bytes()).unwrap();
            let args = BTreeMap::from([(Rcx, 0x1000), (Rdx, 3), (Rax, 7), (Cf, 1)]);
            for (op, expected) in [
                (&[0x87, 0x11][..], 3),
                (&[0x0f, 0xc1, 0x11], 10),
                (&[0x0f, 0xb1, 0x11], 3),
                (&[0x01, 0x11], 10),
                (&[0x29, 0x11], 4),
                (&[0x21, 0x11], 3),
                (&[0x09, 0x11], 7),
                (&[0x31, 0x11], 4),
                (&[0xff, 0x01], 8),
                (&[0xff, 0x09], 6),
                (&[0x0f, 0xba, 0x29, 3], 15),
                (&[0x0f, 0xba, 0x31, 2], 3),
                (&[0x0f, 0xba, 0x39, 1], 5),
            ] {
                let f = lift(&[&[0xf0][..], op, &[0xc3]].concat());
                let (opt, _) = f.optimize().unwrap();
                let (run, _) = f.run_checked(&opt, &args, &mem, 256).unwrap();
                assert_eq!(
                    (run.loads, run.stores, run.written[&0x1000].value),
                    (1, 1, expected)
                );
                if op[0] == 0xff {
                    assert_eq!(run.outputs[&Cf].value, 1);
                } else if op.starts_with(&[0x0f, 0xba]) {
                    assert_eq!(run.outputs[&Cf].concrete(Type::I1), Some((7 >> op[3]) & 1));
                }
                let mut bad = opt.clone();
                let mut tags = 0;
                for d in &mut bad.blocks.get_mut(&0x1000).unwrap().definitions {
                    if let Op::Load { range, .. } | Op::Store { range, .. } = &mut d.op {
                        assert!(matches!(range, ir::RangeTag::Atomic(_)));
                        tags += 1;
                        if tags == 2 {
                            *range = ir::RangeTag::ProgramVisible;
                        }
                    }
                }
                assert_eq!(tags, 2);
                assert!(bad.verify().is_err());
            }
            let f = lift(&[0xf0, 0x0f, 0xb1, 0x11, 0xc3]);
            let mut args = args;
            args.insert(Rax, 0x100000004);
            let run = f.run_with_memory(&args, &mem, 256).unwrap();
            assert_eq!(
                (
                    run.outputs[&Rax].value,
                    run.outputs[&Zf].value,
                    run.stores,
                    run.written[&0x1000].value
                ),
                (7, 0, 1, 7)
            );
        }

        #[test]
        fn locked_bit_strings_need_a_single_word_footprint() {
            for bytes in [
                &[0xf0, 0x0f, 0xab, 0x11, 0xc3][..],
                &[0xf0, 0x0f, 0xba, 0x31, 32, 0xc3],
                &[0xf0, 0x0f, 0xba, 0x39, 255, 0xc3],
            ] {
                let error = ir::lift(&walk(bytes)).unwrap_err();
                assert!(error.downcast_ref::<ir::LockedOperation>().is_some());
            }
        }

        #[test]
        fn atomic_and_fence_barriers_block_local_and_cross_block_forwarding() {
            for barrier in [
                &[0xf0, 0xff, 0x41, 4][..],
                &[0x87, 0x41, 4],
                &[0x0f, 0xae, 0xe8],
            ] {
                for branch in [&[][..], &[0xeb, 0]] {
                    let f = lift(&[&[0x89, 0x11][..], barrier, branch, &[0x8b, 1, 0xc3]].concat());
                    let (mut opt, stats) = f.optimize().unwrap();
                    assert_eq!((stats.cross_block_loads, stats.forwarded_load_uses), (0, 0));
                    let mut mem = ir::Snapshot::default();
                    mem.insert_writable(0x1000, &[0; 8]).unwrap();
                    let args = BTreeMap::from([(Rcx, 0x1000), (Rdx, 42)]);
                    let (run, _) = f.run_checked(&opt, &args, &mem, 512).unwrap();
                    assert_eq!(run.outputs[&Rax].value, 42);
                    let store = opt.blocks[&0x1000]
                        .definitions
                        .iter()
                        .find(|d| matches!(d.op, Op::Store { .. }))
                        .unwrap()
                        .value;
                    let final_load = opt
                        .blocks
                        .values_mut()
                        .last()
                        .unwrap()
                        .definitions
                        .iter_mut()
                        .rfind(|d| matches!(d.op, Op::Load { .. }))
                        .unwrap();
                    if let Op::Load { forwarded_from, .. } = &mut final_load.op {
                        *forwarded_from = Some(store);
                    }
                    assert!(opt.verify().is_err());
                }
            }
        }

        #[test]
        fn division_handles_wide_dividends_and_undefined_results_without_panics() {
            for (prefix, opcode, width) in [
                (&[][..], 0xf6, 8),
                (&[0x66], 0xf7, 16),
                (&[], 0xf7, 32),
                (&[0x48], 0xf7, 64),
            ] {
                let sign = 1u64 << (width - 1);
                let mask = u64::MAX >> (64 - width);
                let dividend = (1u128 << width) | 2;
                for (modrm, hi, lo, den, q, r) in [
                    (
                        0xf1,
                        1,
                        2,
                        3,
                        Some((dividend / 3) as u64),
                        Some((dividend % 3) as u64),
                    ),
                    (0xf9, mask, mask - 6, 3, Some(mask - 1), Some(mask)),
                    (0xf9, 0, 7, mask - 2, Some(mask - 1), Some(1)),
                    (0xf1, 0, 7, 0, None, None),
                    (0xf9, 0, 7, 0, None, None),
                    (0xf1, 3, 0, 3, None, None),
                    (0xf9, mask, sign, mask, None, None),
                    (0xf9, sign, 0, mask, None, None),
                ] {
                    let f = lift(&[prefix, &[opcode, modrm, 0xc3]].concat());
                    let args = BTreeMap::from([
                        (Rax, if width == 8 { lo | hi << 8 } else { lo }),
                        (Rdx, hi),
                        (Rcx, den),
                        (Df, 1),
                    ]);
                    let run = f
                        .run_checked(&f.optimize().unwrap().0, &args, &Default::default(), 256)
                        .unwrap()
                        .0;
                    let read = |reg, offset: u32| {
                        let b = run.outputs[&reg];
                        let known = (b.known >> offset) & mask;
                        assert!(known == mask || known == 0);
                        (known == mask).then_some((b.value >> offset) & mask)
                    };
                    assert_eq!(read(Rax, 0), q);
                    assert_eq!(
                        if width == 8 {
                            read(Rax, 8)
                        } else {
                            read(Rdx, 0)
                        },
                        r
                    );
                    for flag in [Of, Cf, Sf, Af, Pf, Zf] {
                        assert_eq!(run.outputs[&flag].known, 0);
                    }
                    assert_eq!(run.outputs[&Df].value, 1);
                }
            }
            let f = lift(&[0x48, 0xf7, 0x31, 0xc3]);
            let mut mem = ir::Snapshot::default();
            mem.insert(0x1000, &[0; 8]).unwrap();
            let run = f
                .run_with_memory(
                    &BTreeMap::from([(Rcx, 0x1000), (Rax, 1), (Rdx, 0)]),
                    &mem,
                    128,
                )
                .unwrap();
            assert_eq!(
                (run.loads, run.outputs[&Rax].known, run.outputs[&Rdx].known),
                (1, 0, 0)
            );
        }

        #[test]
        fn alias_classes_follow_entry_rsp_regions_and_symbolic_ranges() {
            use ir::AliasClass::*;
            let f = lift(&[
                0x48, 0x83, 0xec, 0x20, 0x89, 0x44, 0x24, 0x10, 0xeb, 0, 0x48, 0x83, 0xc4, 0x20,
                0x8b, 0x44, 0x24, 0xf0, 0x8b, 0x41, 4, 0x8b, 0x51, 8, 0x8b, 0x43, 2, 0xc3,
            ]);
            let mut mem = ir::Snapshot::default();
            mem.insert(0x1000, &[0; 8]).unwrap();
            mem.scratch(0x1008, 8).unwrap();
            mem.scratch(0x1ff0, 16).unwrap();
            let args = BTreeMap::from([(Rsp, 0x2000), (Rcx, 0x1000)]);
            let report = f.alias_report(&args, &mem).unwrap();
            let a = &report.ranges;
            assert_eq!(a.len(), 5);
            assert_eq!(a[0].location, StackFrame { offset: -16 });
            assert_eq!(a[1].location, a[0].location);
            assert_eq!(a[1].address, Some(0x1ff0));
            assert_eq!(
                a[2].location,
                Snapshot {
                    region_start: 0x1000,
                    offset: 4
                }
            );
            assert!(!a[2].region.as_ref().unwrap().writable);
            assert_eq!(
                a[3].location,
                Snapshot {
                    region_start: 0x1008,
                    offset: 0
                }
            );
            assert!(a[3].region.as_ref().unwrap().writable);
            assert!(matches!(
                a[4].location,
                ProgramVisible {
                    base: Some(_),
                    offset: 2
                }
            ));
            assert_eq!(f.optimize().unwrap().1.cross_block_loads, 1);
        }

        #[test]
        fn standalone_dce_keeps_unused_reads_abi_results_and_fences() {
            let f = lift(&[
                0xb8, 1, 0, 0, 0, 0x8b, 1, 0x0f, 0xae, 0xe8, 0x89, 0x11, 0x48, 0x89, 0xd3, 0x31,
                0xc0, 0xc3,
            ]);
            let (dce, stats) = f.eliminate_dead_code().unwrap();
            assert!(stats.dead_definitions > 0);
            assert_eq!((stats.folded_constants, stats.forwarded_uses), (0, 0));
            let effects = |func: &ir::Function| {
                func.blocks[&0x1000]
                    .definitions
                    .iter()
                    .filter(|d| d.op.is_memory_effect())
                    .map(|d| d.rva)
                    .collect::<Vec<_>>()
            };
            assert_eq!(effects(&dce), effects(&f));
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1000, 4).unwrap();
            let (run, _) = f
                .run_checked(&dce, &BTreeMap::from([(Rcx, 0x1000), (Rdx, 42)]), &mem, 256)
                .unwrap();
            assert_eq!((run.loads, run.stores, run.outputs[&Rbx].value), (1, 1, 42));
        }

        #[test]
        fn packed_lanes_match_vc_rules() {
            let rules = volcanica::lang::compile_formula(include_str!("rules/packed.vc")).unwrap();
            let types = rules.evaluate(&BTreeMap::new()).unwrap().types;
            // Check the production subset using the full language compiler
            // and the independent formulas, including every declared width.
            let binary =
                volcanica::lang::compile_formula(include_str!("../crates/ir/rules/binary.vc"))
                    .unwrap();
            let emitted = binary.evaluate(&BTreeMap::new()).unwrap().types;
            assert_eq!(emitted, types, "production and reference names and widths");
            for (vex, lanes) in [(false, 2), (true, 2), (true, 4)] {
                let (dst, lhs) = if vex { (2, 3) } else { (0, 0) };
                let length = if lanes == 4 { 4 } else { 0 };
                let mut pending = types.clone();
                pending.retain(|name, _| name.starts_with('v') == vex);

                let check = |name: &str, bytes: &[u8], immediate: Option<u8>| {
                    let width = types[name].bits().unwrap();
                    let code = [bytes, &[0xc3]].concat();
                    let graph = walk(&code);
                    let first = &graph.blocks[0].instructions[0].instruction;
                    assert_eq!(first.mnemonic, name);
                    assert_eq!(usize::from(first.len), bytes.len(), "{first}");
                    let f = ir::lift_independent(&graph)
                        .unwrap_or_else(|err| panic!("{name}: {err:#}"));
                    let (opt, _) = f.optimize().unwrap();
                    for (a, b) in [
                        (u64::MAX, 1),
                        (0x8000_8000_8000_8000, 0x8000_8000_8000_8000),
                        (0x7fff_7fff_7fff_7fff, 0x7fff_7fff_7fff_7fff),
                        (0xff00_00ff_ff01_02fe, 0x7f7f_8080_0100_ffff),
                        (u64::MAX, 0x7f7f_8080_0180_ff7f),
                        (0xffff_ffff_8000_7fff, 1 << 32),
                        (0, u64::MAX),
                        (0x80ff_7f01_ffff_0011, 0x7f01_0080_0022_ffee),
                        // PSHUFB selects across qwords, ignores bits 4..6 and
                        // zeros the result for byte indices with bit 7 set.
                        (0x0706_0504_0302_0100, 0x8f7f_000f_0809_0780),
                    ]
                    .into_iter()
                    .chain([0, 15, 16, 31, 32, 63, 64, 256].map(|n| (0x8123_4567_89ab_cdef, n)))
                    {
                        let words = [
                            (a, b),
                            (b, a),
                            (!a, b.rotate_left(7)),
                            (a.rotate_right(17), !b),
                        ];
                        let mut inputs = BTreeMap::new();
                        for (lane, &(x, y)) in (0..lanes).zip(&words) {
                            inputs.insert(Vector { reg: lhs, lane }, x);
                            inputs.insert(Vector { reg: 1, lane }, y);
                        }
                        if vex {
                            for lane in 0..8 {
                                inputs.insert(Vector { reg: dst, lane }, !0);
                            }
                        }
                        let (run, _) = f
                            .run_checked(&opt, &inputs, &ir::Snapshot::default(), 512)
                            .unwrap_or_else(|err| panic!("{name}: {err:#}"));
                        let count = immediate.map_or(b, u64::from);
                        let result =
                            |lane| run.outputs[&Vector { reg: dst, lane }].concrete(Type::I64);
                        for (lane, &(x, y)) in (0..lanes).zip(&words) {
                            let group = usize::from(lane / 2);
                            let (x0, y0) = words[group * 2];
                            let (x1, y1) = words[group * 2 + 1];
                            let mut expected = 0;
                            for shift in (0..64).step_by(usize::from(width)) {
                                let bit = usize::from(lane % 2) * 64 + shift;
                                let args = BTreeMap::from([
                                    ("x".to_owned(), (x >> shift).into()),
                                    ("y".to_owned(), (y >> shift).into()),
                                    ("count".to_owned(), count.into()),
                                    ("bit".to_owned(), bit.into()),
                                    ("x0".to_owned(), x0.into()),
                                    ("x1".to_owned(), x1.into()),
                                    ("y0".to_owned(), y0.into()),
                                    ("y1".to_owned(), y1.into()),
                                    ("narrow".to_owned(), words[group].1.into()),
                                ]);
                                let part = rules.evaluate_output(name, &args).unwrap();
                                assert_eq!(
                                    binary.evaluate_output(name, &args).unwrap(),
                                    part,
                                    "{name} {args:?}"
                                );
                                expected |= part.as_u64().unwrap() << shift;
                            }
                            assert_eq!(
                                result(lane),
                                Some(expected),
                                "{name} lane {lane}, {x:#x} {y:#x} count {count}"
                            );
                        }
                        if vex {
                            for lane in lanes..8 {
                                assert_eq!(result(lane), Some(0), "{name} upper lane {lane}");
                            }
                        }
                    }
                };

                // Legacy xmm0,xmm1 and VEX xmm2,xmm3,xmm1 (or YMM equivalents).
                let prefixes: &[&[u8]] = if vex {
                    &[
                        &[0xc4, 0xe1, 0x60 | length],
                        &[0xc4, 0xe1, 0x61 | length],
                        &[0xc4, 0xe2, 0x61 | length],
                        // Unary shuffles and widening reserve vvvv.
                        &[0xc4, 0xe1, 0x79 | length],
                        &[0xc4, 0xe2, 0x79 | length],
                    ]
                } else {
                    &[
                        &[0x0f],
                        &[0x66, 0x0f],
                        &[0x66, 0x0f, 0x38],
                        &[0x66, 0x0f, 0x3a],
                        &[0xf2, 0x0f],
                        &[0xf3, 0x0f],
                    ]
                };
                for &prefix in prefixes {
                    for opcode in 0..=255 {
                        // The 0F shift groups use ModRM.reg as an opcode
                        // extension. Test those separately below.
                        if vex && prefix[1] == 0xe1 && (0x71..=0x73).contains(&opcode) {
                            continue;
                        }
                        // Decode with a spare byte for immediate shuffle and blend
                        // controls. The decoded length decides whether to keep it.
                        let mut bytes = [prefix, &[opcode, 0xc1 | dst << 3, 0]].concat();
                        let Ok(inst) = volcanica::x64::decode_typed(&bytes, 0x1000) else {
                            continue;
                        };
                        if pending.remove(inst.mnemonic).is_none() {
                            continue;
                        }
                        if usize::from(inst.len) == bytes.len() {
                            // Every selector sees all four indices, plus
                            // lane-local identity and reverse permutations.
                            for control in [0, 0x55, 0xaa, 0xff, 0xe4, 0x1b] {
                                *bytes.last_mut().unwrap() = control;
                                check(inst.mnemonic, &bytes, Some(control));
                            }
                        } else {
                            bytes.pop();
                            check(inst.mnemonic, &bytes, None);
                        }
                    }
                }
                if !vex {
                    assert!(
                        pending.is_empty(),
                        "unmatched legacy register rules {pending:?}"
                    );
                }
                // Group shifts reverse the VEX roles. vvvv selects the destination.
                // Only the count source differs from the register-count VC rules.
                let prefix: &[u8] = if vex {
                    &[0xc4, 0xe1, 0x69 | length]
                } else {
                    &[0x66, 0x0f]
                };
                for (opcode, group, rule) in [
                    (0x71, 2, "psrlw"),
                    (0x71, 4, "psraw"),
                    (0x71, 6, "psllw"),
                    (0x72, 2, "psrld"),
                    (0x72, 4, "psrad"),
                    (0x72, 6, "pslld"),
                    (0x73, 2, "psrlq"),
                    (0x73, 6, "psllq"),
                ] {
                    let name = if vex {
                        format!("v{rule}")
                    } else {
                        rule.to_owned()
                    };
                    // The decoder also recognizes vpsrlw and vpsraw, but the
                    // independent lifter has no lowering for these forms.
                    if vex && matches!(rule, "psrlw" | "psraw") {
                        continue;
                    }
                    pending.remove(&name);
                    for count in [0, 1, 15, 16, 31, 32, 63, 64, 255] {
                        let bytes = [prefix, &[opcode, 0xc0 | group << 3 | lhs, count]].concat();
                        check(&name, &bytes, Some(count));
                    }
                }
                assert!(pending.is_empty(), "unmatched packed rules {pending:?}");
            }
        }

        #[test]
        fn packed_shift_counts_saturate_and_lane_moves_preserve_flags() {
            let a = Vector { reg: 0, lane: 0 };
            let b = Vector { reg: 0, lane: 1 };
            let c = Vector { reg: 1, lane: 0 };
            let d = Vector { reg: 1, lane: 1 };
            let x = 0xffff_ffff_ffff_ffffu64;
            let y = 0xfedc_ba98_7654_3210u64;
            let args = BTreeMap::from([(a, x), (b, y), (c, 2), (d, 4), (Cf, 1), (Rcx, 0x1000)]);
            let mut mem = ir::Snapshot::default();
            mem.insert_writable(0x1000, &9u64.to_le_bytes()).unwrap();
            let check = |code: &[u8]| {
                let f = lift(code);
                let run = f
                    .run_checked(&f.optimize().unwrap().0, &args, &mem, 256)
                    .unwrap()
                    .0;
                assert_eq!(run.outputs[&Cf].value, 1);
                run
            };
            for n in [0u8, 1, 7, 8, 9, 15, 16, 63, 64, 255] {
                let pair = (u128::from(y) << 64) | u128::from(x);
                let shifted = pair.checked_shr(u32::from(n) * 8).unwrap_or(0);
                for (op, lo, hi) in [
                    (0xd8, shifted as u64, (shifted >> 64) as u64),
                    (
                        0xd0,
                        x.checked_shr(n.into()).unwrap_or(0),
                        y.checked_shr(n.into()).unwrap_or(0),
                    ),
                    (
                        0xf0,
                        x.checked_shl(n.into()).unwrap_or(0),
                        y.checked_shl(n.into()).unwrap_or(0),
                    ),
                ] {
                    let r = check(&[0x66, 0x0f, 0x73, op, n, 0xc3]);
                    assert_eq!(r.outputs[&a].concrete(Type::I64), Some(lo));
                    assert_eq!(r.outputs[&b].concrete(Type::I64), Some(hi));
                }
            }
            for (op, lo, hi) in [(0xd4, 1, y + 4), (0x15, y, 4), (0x6c, x, 2)] {
                let run = check(&[0x66, 0x0f, op, 0xc1, 0xc3]);
                assert_eq!((run.outputs[&a].value, run.outputs[&b].value), (lo, hi));
            }
            let moved = check(&[0x0f, 0x16, 1, 0x0f, 0x17, 1, 0xc3]);
            assert_eq!(
                (moved.outputs[&b].value, moved.written[&0x1000].value),
                (9, 9)
            );
            assert_eq!(
                check(&[0x66, 0x0f, 0xc5, 0xc0, 0xff, 0xc3]).outputs[&Rax].value,
                0xfedc
            );
            assert_eq!(check(&[0xc2, 0, 0]).return_rva, Some(0x1000));
        }

        #[test]
        fn findings_stop_before_effects_and_padding_is_unvisited() {
            use ir::FindingKind::*;
            for (code, kind, mnemonic, vector) in [
                (&[0xcd, 0x29][..], Trap, "int", Some(0x29)),
                (&[0xcc], Trap, "int3", Some(3)),
                (&[0x0f, 0x0b], Trap, "ud2", None),
                (
                    &[0x0f, 0x01, 0xd0, 0xc3],
                    UnsupportedProcessorState,
                    "xgetbv",
                    None,
                ),
                (
                    &[0x0f, 0xa2, 0xc3],
                    UnsupportedProcessorState,
                    "cpuid",
                    None,
                ),
                (&[0xdb, 0xe3, 0xc3], UnsupportedFloat, "fninit", None),
                (
                    &[0xf3, 0x48, 0xab, 0xc3],
                    UnsupportedMemoryLoop,
                    "stosq",
                    None,
                ),
                (
                    &[0xf3, 0x66, 0xab, 0xc3],
                    UnsupportedMemoryLoop,
                    "stosw",
                    None,
                ),
                (
                    &[0xf3, 0x48, 0xa5, 0xc3],
                    UnsupportedMemoryLoop,
                    "movsq",
                    None,
                ),
                (&[0xdd, 1, 0xc3], UnsupportedFloat, "fld", None),
                (
                    &[0xf3, 0x0f, 0xe6, 0xc0, 0xc3],
                    UnsupportedFloat,
                    "cvtdq2pd",
                    None,
                ),
                (
                    &[0xf2, 0x0f, 0x58, 0xc0, 0xc3],
                    UnsupportedFloat,
                    "addsd",
                    None,
                ),
            ] {
                let f = lift(code);
                assert_eq!(f.is_partial(), kind != Trap);
                assert_eq!(f.finding_counts()[&kind], 1);
                let (opt, _) = f.optimize().unwrap();
                let inputs = BTreeMap::from([(Rcx, 37), (Df, 1)]);
                let (run, _) = f
                    .run_checked(&opt, &inputs, &Default::default(), 500)
                    .unwrap();
                assert!(run.return_rva.is_none() && run.frontier.is_none());
                assert_eq!((run.loads, run.stores, run.outputs[&Df].value), (0, 0, 1));
                let stop = run.finding.unwrap();
                assert_eq!(
                    (stop.kind, stop.mnemonic, stop.vector, stop.site_rva),
                    (kind, mnemonic, vector, 0x1000)
                );
                assert_eq!(
                    stop.count,
                    (kind == UnsupportedMemoryLoop).then(|| run.outputs[&Rcx])
                );
            }
            let g = walk(&[0xc3, 0xcc, 0xcc]);
            assert_eq!(g.unvisited_bytes(), 2);
            assert!(ir::lift(&g).unwrap().finding_counts().is_empty());
        }

        #[test]
        fn rep_count_survives_rewrite_and_is_verified() {
            let f = lift(&[0xb9, 8, 0, 0, 0, 0xf3, 0xa4, 0x31, 0xc9, 0xc3]);
            let (mut opt, _) = f.optimize().unwrap();
            let (run, _) = f
                .run_checked(&opt, &Default::default(), &Default::default(), 500)
                .unwrap();
            let stop = run.finding.unwrap();
            assert_eq!(stop.site_rva, 0x1005);
            assert_eq!(stop.count.unwrap().concrete(Type::I64), Some(8));
            let Exit::Finding { site } = &mut opt.blocks.get_mut(&0x1000).unwrap().exit else {
                panic!()
            };
            site.finding.count = Some(site.inputs[&Rax]);
            assert!(opt.verify().is_err());
        }

        #[test]
        fn callee_trap_stops_the_whole_path() {
            let image = with_callee(&[0xcc]);
            let f = ir::lift_at(&Analyzer::new(&image).unwrap(), 0x1000).unwrap();
            let mut mem = ir::Snapshot::default();
            mem.scratch(0x1ff8, 40).unwrap();
            let args = BTreeMap::from([(Rsp, 0x2000), (ImageBase, 0x140000000)]);
            let (run, _) = f
                .run_checked(&f.optimize().unwrap().0, &args, &mem, 500)
                .unwrap();
            assert_eq!(run.finding.unwrap().site_rva, 0x1020);
            assert_eq!(run.callee_stack, [0x1000, 0x1020]);
            assert_eq!((run.loads, run.stores, run.return_rva), (0, 1, None));
        }

        #[test]
        fn exchange_captures_the_old_address_and_requires_writable_memory() {
            let f = lift(&[0x48, 0x87, 0x09, 0xc3]); // xchg [rcx],rcx
            let (opt, _) = f.optimize().unwrap();
            assert!(opt.to_string().contains("Atomic(Xchg)"));
            let args = BTreeMap::from([(Rcx, 0x1000), (Cf, 1), (Zf, 0)]);
            let mut read_only = ir::Snapshot::default();
            read_only.insert(0x1000, &42u64.to_le_bytes()).unwrap();
            assert!(opt.run_with_memory(&args, &read_only, 100).is_err());
            let mut mem = ir::Snapshot::default();
            mem.insert_writable(0x1000, &42u64.to_le_bytes()).unwrap();
            let (run, _) = f.run_checked(&opt, &args, &mem, 100).unwrap();
            assert_eq!(run.outputs[&Rcx].concrete(Type::I64), Some(42));
            assert_eq!(run.written[&0x1001].value, 16);
            assert_eq!(run.outputs[&Cf].value, 1);
            assert_eq!(run.outputs[&Zf].concrete(Type::I1), Some(0));
        }

        #[test]
        fn vector_lanes_observe_legacy_merge_zero_and_alignment_rules() {
            let lo = Vector { reg: 0, lane: 0 };
            let hi = Vector { reg: 0, lane: 1 };
            let upper = Vector { reg: 0, lane: 2 };
            let mut mem = ir::Snapshot::default();
            mem.insert(0x1001, &[0x11; 16]).unwrap();
            let args = BTreeMap::from([
                (lo, u64::MAX),
                (hi, 99),
                (upper, 42),
                (Rcx, 0x1001),
                (Vector { reg: 1, lane: 0 }, 0x1122_3344),
            ]);
            let f = lift(&[0xf3, 0x0f, 0x10, 0xc1, 0xc5, 0xf8, 0x77, 0xc3]); // movss xmm0,xmm1 / vzeroupper
            let (opt, _) = f.optimize().unwrap();
            let (run, _) = f.run_checked(&opt, &args, &mem, 200).unwrap();
            assert_eq!(run.outputs[&lo].value, 0xffff_ffff_1122_3344);
            assert!(!run.outputs.contains_key(&hi));
            for reg in 0..16 {
                for lane in 2..4 {
                    let loc = Vector { reg, lane };
                    assert_eq!(run.outputs[&loc].concrete(Type::I64), Some(0));
                    assert_eq!(loc.to_string().parse(), Ok(loc));
                }
            }
            let f = lift(&[0xf3, 0x0f, 0x10, 1, 0xc3]); // movss xmm0,[rcx]
            let run = f.run_with_memory(&args, &mem, 100).unwrap();
            assert_eq!(run.outputs[&lo].concrete(Type::I64), Some(0x11111111));
            assert_eq!(run.outputs[&hi].concrete(Type::I64), Some(0));
            assert!(!run.outputs.contains_key(&upper));
            let f = lift(&[0x0f, 0x28, 1, 0xc3]); // movaps xmm0,[rcx]
            assert!(
                f.run_with_memory(&args, &mem, 100)
                    .unwrap_err()
                    .to_string()
                    .contains("unaligned")
            );
            let f = lift(&[0x0f, 0x10, 1, 0xc3]); // movups xmm0,[rcx]
            assert_eq!(f.run_with_memory(&args, &mem, 100).unwrap().loads, 2);
            let mut near_end = ir::Snapshot::default();
            near_end.insert(u64::MAX - 7, &[0; 8]).unwrap();
            assert!(
                f.run_with_memory(&BTreeMap::from([(Rcx, u64::MAX - 7)]), &near_end, 100)
                    .is_err()
            );
        }

        #[test]
        fn loads_require_a_complete_snapshot_and_fault_even_on_false_cmov() {
            let f = lift(&[0x0f, 0x44, 0x01, 0xc3]); // cmove eax,[rcx]
            let inputs = BTreeMap::from([(Rcx, 0x2000), (Zf, 0), (Rax, u64::MAX)]);
            let mut mem = ir::Snapshot::default();
            mem.insert(0x2000, &[1, 2, 3]).unwrap();
            assert!(mem.insert(0x2002, &[9, 9]).is_err());
            assert!(mem.insert(u64::MAX, &[1, 2]).is_err());
            let err = f.run_with_memory(&inputs, &mem, 100).unwrap_err();
            let text = format!("{err:#}");
            assert!(text.contains("0x1000") && text.contains("0x2003"));
            mem.insert(0x2003, &[4]).unwrap();
            let run = f.run_with_memory(&inputs, &mem, 100).unwrap();
            assert_eq!(run.loads, 1);
            assert_eq!(run.outputs[&Rax].value, 0xffff_ffff);
            let mut yes = inputs;
            yes.insert(Zf, 1);
            assert_eq!(
                f.run_with_memory(&yes, &mem, 100).unwrap().outputs[&Rax].value,
                0x0403_0201
            );
            let err = f.run_with_memory(&BTreeMap::new(), &mem, 100).unwrap_err();
            assert!(format!("{err:#}").contains("unknown load address"));
        }

        #[test]
        fn segment_bases_relative_addresses_and_32_bit_address_wrap() {
            let inputs =
                BTreeMap::from([(GsBase, 0x1000), (ImageBase, 0x4000), (Rcx, 0xffff_ffff)]);
            let mut mem = ir::Snapshot::default();
            mem.insert(0x1068, &[0x34, 0x12, 0, 0]).unwrap();
            mem.insert(0x5002, &[1, 0, 0, 0]).unwrap();
            mem.insert(1, &[42, 0, 0, 0]).unwrap();
            for (code, expected) in [
                (&[0x65, 0x8b, 4, 0x25, 0x68, 0, 0, 0, 0xc3][..], 0x1234), // gs:[68]
                (&[0x8b, 5, 0xfc, 0xff, 0xff, 0xff, 0xc3], 1),             // rip - 4
                (&[0x67, 0x8b, 0x41, 2, 0xc3], 42),                        // ecx + 2 wraps
                (&[0x48, 0x8d, 5, 0, 0, 0, 0, 0xc3], 0x5007),              // lea rax,[rip]
            ] {
                let run = lift(code).run_with_memory(&inputs, &mem, 100).unwrap();
                assert_eq!(run.outputs[&Rax].concrete(Type::I64), Some(expected));
            }
        }

        #[test]
        fn every_condition_code_observes_the_same_explicit_flag_state() {
            for mask in 0..32u64 {
                let [of, cf, zf, sf, pf] = std::array::from_fn(|i| (mask >> i) & 1);
                let inputs =
                    BTreeMap::from([(Of, of), (Cf, cf), (Zf, zf), (Sf, sf), (Pf, pf), (Rax, 0)]);
                let positive = [of, cf, zf, cf | zf, sf, pf, sf ^ of, zf | (sf ^ of)];
                for cc in 0..16u8 {
                    let expected = positive[usize::from(cc / 2)] ^ u64::from(cc & 1);
                    let set = lift(&[0x0f, 0x90 + cc, 0xc0, 0xc3]);
                    let branch = lift(&[0x70 + cc, 1, 0xc3, 0xc3]);
                    let value = set.run(&inputs, 100).unwrap().outputs[&Rax];
                    assert_eq!(value.concrete(Type::I64), Some(expected));
                    let run = branch.run(&inputs, 100).unwrap();
                    assert_eq!(run.return_rva, Some(0x1002 + expected as u32));
                    assert_eq!(run.visits[&run.return_rva.unwrap()], 1);
                }
            }
        }

        #[test]
        fn verifier_rejects_duplicate_forward_nonlocal_and_mistyped_uses() {
            let code = &[0x85, 0xc9, 0x74, 2, 0x89, 0xd0, 0xc3];
            for case in 0..7 {
                let mut f = lift(code);
                let entry = f.blocks.get_mut(&0x1000).unwrap();
                let defs = &mut entry.definitions;
                let Exit::Branch {
                    taken, condition, ..
                } = &mut entry.exit
                else {
                    panic!()
                };
                match case {
                    0 => defs[1].value = defs[0].value,
                    1 => {
                        defs[0].op = Op::Not {
                            source: defs[1].value,
                        }
                    }
                    2 => *condition = defs[0].value,
                    3 => taken.arguments.clear(),
                    4 => taken.rva = 0xffff,
                    5 => defs[0].value = Value(u32::MAX),
                    _ => {
                        let id = *condition;
                        let Exit::Return { outputs } = &mut f.blocks.get_mut(&0x1006).unwrap().exit
                        else {
                            panic!()
                        };
                        outputs.insert(Zf, id);
                    }
                }
                assert!(f.verify().is_err(), "case {case}");
                assert!(f.optimize().is_err());
                assert!(f.run(&BTreeMap::new(), 100).is_err());
            }
        }

        #[test]
        fn coverage_distinguishes_unavailable_bytes_from_unsupported_instructions() {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("coverage.exe");
            let report = |bytes: &[u8]| -> serde_json::Value {
                fs::write(&path, bytes).unwrap();
                let out = Command::new(env!("CARGO_BIN_EXE_volcanica"))
                    .arg("ir")
                    .arg(&path)
                    .args(["--all", "--optimize", "--json"])
                    .output()
                    .unwrap();
                assert!(
                    out.status.success(),
                    "{}",
                    String::from_utf8_lossy(&out.stderr)
                );
                assert_eq!(fs::read(&path).unwrap(), bytes);
                serde_json::from_slice(&out.stdout).unwrap()
            };
            let ok = report(&program(&[0x31, 0xc0, 0xc3]));
            let row = &ok["entries"][0];
            assert!(row["optimization"]["folded_constants"].as_u64().unwrap() > 0);
            assert!(row.get("differential").is_none());
            let locked = report(&program(&[0xf0, 0x87, 0x01, 0xc3]));
            assert!(locked["entries"][0]["rejection"].is_null());
            let other = report(&program(&[0xf0, 0x0f, 0xab, 0x01, 0xc3]));
            assert_eq!(other["entries"][0]["rejection"], "locked");
            let unsupported = report(&program(&[0x0f, 0xc1, 0xc1, 0xc3]));
            assert_eq!(unsupported["missing_code_bytes"], 0);
            assert_eq!(unsupported["entries"][0]["rejection"], "lift");
            let mut b = program(&[0x31, 0xc0, 0xc3]);
            put(&mut b, TABLE + 4, 0x1201);
            let unavailable = report(&b);
            assert_eq!(unavailable["missing_code_bytes"], 1);
            assert_eq!(unavailable["entries"][0]["rejection"], "missing_code_bytes");
            assert!(unavailable["entries"][0].get("optimization").is_none());
            put(&mut b, DIR + 24, 0x2200);
            let err = ImageMap::analyze(&b).unwrap_err();
            assert!(format!("{err:#}").contains("runtime ranges unavailable"));
        }

        #[test]
        fn cli_exposes_only_requested_writes_and_separates_discovery_rejections() {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("effects.exe");
            let run = |args: &[&str]| {
                Command::new(env!("CARGO_BIN_EXE_volcanica"))
                    .arg("ir")
                    .arg(&path)
                    .args(args)
                    .output()
                    .unwrap()
            };
            fs::write(&path, program(&[0x89, 1, 0x8b, 1, 0xc3])).unwrap();
            let common = [
                "1000",
                "--optimize",
                "--run",
                "--set",
                "rcx=1000",
                "--set",
                "rax=42",
                "--json",
            ];
            let mut args = common.to_vec();
            args.extend(["--writable", "1000=00000000"]);
            let out = run(&args);
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(json["execution"]["stores"], 1);
            assert_eq!(json["execution"]["outputs"]["rax"]["value"], 0x42);
            assert!(json.get("written").is_none());
            args.extend(["--scratch", "1001=2"]);
            assert!(!run(&args).status.success());
            let mut args = common.to_vec();
            args.extend(["--scratch", "1000=4", "--show-writes"]);
            let out = run(&args);
            assert!(out.status.success());
            let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(json["written"]["4096"]["value"], 0x42);
            assert_eq!(json["written"]["4099"]["known"], 255);

            // An executable gap with entry evidence but no safe function boundary.
            let mut b = program(&[0xc3]);
            put(&mut b, OPT + 16, 0x1020);
            b[0x220] = 0xcc;
            fs::write(&path, b).unwrap();
            let out = run(&["--all", "--json", "--strict"]);
            assert!(!out.status.success());
            let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(report["lifted_recorded"], 1);
            assert_eq!(report["rejected"], 0);
            assert!(report["discovery_rejections"]["4128"]["reason"].is_string());
        }

        #[test]
        fn cli_reports_per_entry_coverage_and_rejects_ambiguous_inputs() {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("fixture.exe");
            fs::write(&path, call_gap(&[0x89, 0xc8, 0xc3])).unwrap();
            let run = |args: &[&str]| {
                Command::new(env!("CARGO_BIN_EXE_volcanica"))
                    .arg("ir")
                    .arg(&path)
                    .args(args)
                    .output()
                    .unwrap()
            };
            let coverage = run(&["--all", "--strict", "--json"]);
            assert!(!coverage.status.success());
            let data: serde_json::Value = serde_json::from_slice(&coverage.stdout).unwrap();
            assert_eq!(data["schema"], "volcanica.ir.coverage.x64.v2");
            assert_eq!(data["rejected"], 0);
            assert_eq!(data["partial"], 1);
            assert_eq!(data["lifted_inferred"], 1);
            assert_eq!(data["entries"][0]["frontiers"]["inferred_entry"], 1);
            let stopped = run(&["1000", "--run", "--optimize", "--json"]);
            assert!(stopped.status.success());
            let result: serde_json::Value = serde_json::from_slice(&stopped.stdout).unwrap();
            assert_eq!(result["schema"], "volcanica.ir.x64.v2");
            assert_eq!(result["execution"]["frontier"]["kind"], "inferred_entry");
            assert_eq!(result["execution"]["frontier"]["verified"], false);
            assert!(result["execution"]["return_rva"].is_null());
            assert!(!run(&["1000", "--recursion-depth", "9"]).status.success());
            assert!(!run(&["1000", "--strict"]).status.success());
            assert_eq!(data["entries"][1]["origin"], "leaf_candidate");
            assert!(!run(&["1020", "--strict"]).status.success());
            assert!(!run(&["1020", "--run", "--set", "df=2"]).status.success());
            assert!(
                !run(&["1020", "--run", "--set", "rcx=1", "--set", "RCX=2"])
                    .status
                    .success()
            );
            let output = run(&["1020", "--run", "--set", "rcx=2a"]);
            assert!(output.status.success());
            assert!(String::from_utf8_lossy(&output.stdout).contains("rax = 0x2a"));
            fs::write(&path, program(&[0xe8, 0xfb, 0xff, 0xff, 0xff, 0xc3])).unwrap();
            let limited = run(&["1000", "--recursion-depth", "0", "--run", "--json"]);
            assert!(limited.status.success());
            let data: serde_json::Value = serde_json::from_slice(&limited.stdout).unwrap();
            assert_eq!(data["execution"]["frontier"]["kind"], "depth_limit");
            assert_eq!(data["execution"]["callee_stack"][0], 0x1000);
            fs::write(&path, program(&[0x8b, 1, 0xc3])).unwrap();
            let ok = run(&[
                "1000",
                "--run",
                "--set",
                "rcx=10",
                "--bytes",
                "10=2a000000",
                "--json",
            ]);
            assert!(ok.status.success());
            let data: serde_json::Value = serde_json::from_slice(&ok.stdout).unwrap();
            assert_eq!(data["execution"]["loads"], 1);
            assert_eq!(data["execution"]["outputs"]["rax"]["value"], 42);
            assert!(
                !run(&["1000", "--run", "--bytes", "10=fff"])
                    .status
                    .success()
            );
            assert!(
                !run(&["1000", "--run", "--bytes", "10=00", "--bytes", "10=11"])
                    .status
                    .success()
            );
        }
    }
}

#[test]
fn browser_survey_keeps_normal_limits_and_checks_file_backing() {
    use volcanica::cfg::Analyzer;
    let mut b = image();
    put(&mut b, OPT + 56, 0x1000000);
    put(&mut b, DIR + 28, 500_001 * 12);
    let limit = "exception directory exceeds analysis limit";
    assert_eq!(Analyzer::new(&b).err().unwrap().to_string(), limit);
    assert!(
        Analyzer::large_survey(&b)
            .err()
            .unwrap()
            .to_string()
            .contains("reading exception directory")
    );
    put(&mut b, DIR + 28, 1_000_001 * 12);
    assert_eq!(Analyzer::large_survey(&b).err().unwrap().to_string(), limit);
}

#[test]
fn large_survey_records_reversed_rows_without_resetting_overlap_checks() {
    use volcanica::cfg::Analyzer;
    let mut b = image();
    put(&mut b, DIR + 28, 24);
    put(&mut b, TABLE + 12, 0x1008);
    put(&mut b, TABLE + 16, 0x1004);
    assert!(Analyzer::new(&b).is_err());
    let survey = Analyzer::large_survey(&b).unwrap();
    assert_eq!(survey.omitted_runtime_rows().unwrap(), 1);
    assert_eq!(survey.map().functions.len(), 1);
    assert!(survey.map().findings.iter().any(|f| {
        f.at_rva == 0x200c && f.reason == "reversed runtime row excluded from survey"
    }));
    put(&mut b, DIR + 28, 36);
    put(&mut b, TABLE + 24, 0x1009);
    put(&mut b, TABLE + 28, 0x1018);
    assert!(Analyzer::large_survey(&b).is_err());
}

#[test]
fn large_survey_counts_empty_rows_without_hiding_overlaps() {
    use volcanica::cfg::Analyzer;
    let mut b = image();
    let normal = Analyzer::new(&b).unwrap();
    let large = Analyzer::large_survey(&b).unwrap();
    assert_eq!(large.omitted_runtime_rows().unwrap(), 0);
    assert_eq!(
        serde_json::to_value(normal.at(0x1000).unwrap()).unwrap(),
        serde_json::to_value(large.at(0x1000).unwrap()).unwrap()
    );
    put(&mut b, DIR + 28, 24);
    put(&mut b, TABLE + 12, 0x1000);
    put(&mut b, TABLE + 16, 0x1000);
    assert!(Analyzer::new(&b).is_err());
    let survey = Analyzer::large_survey(&b).unwrap();
    assert_eq!(survey.omitted_runtime_rows().unwrap(), 1);
    assert_eq!(survey.map().functions.len(), 1);
    assert!(survey.map().findings.iter().any(|f| f.at_rva == 0x200c));
    put(&mut b, DIR + 28, 36);
    put(&mut b, TABLE + 24, 0x1008);
    put(&mut b, TABLE + 28, 0x1018);
    assert!(Analyzer::large_survey(&b).is_err());
}
