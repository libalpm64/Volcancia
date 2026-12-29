use super::*;
use volcanica_core::cfg::Located;

fn decode_body(mut code: &[u8], mut rva: u32) -> Vec<Located> {
    let mut prior = vec![];
    while !code.is_empty() {
        let instruction = decode_typed(code, rva).unwrap();
        code = &code[usize::from(instruction.len)..];
        let next = rva + u32::from(instruction.len);
        prior.push(Located { rva, instruction });
        rva = next;
    }
    prior
}

fn assignments(code: &[u8]) -> bool {
    noncontinuable(&decode_body(code, 0x1000))
}

#[test]
fn exception_flags_need_a_dominating_definition() {
    let mut code = vec![0xba, 1, 0, 0, 0];
    code.extend([0x48, 0x89, 0x7c, 0x24, 0x28, 0x44, 0x8d, 0x42, 3]);
    assert!(assignments(&code));
    for tail in [
        &[0xb2, 0][..],
        &[0xb6, 0],
        &[0x89, 0xca],
        &[0xe8, 0, 0, 0, 0],
        &[0xf7, 0xe1],
    ] {
        let mut bad = code.clone();
        bad.extend(tail);
        assert!(!assignments(&bad));
    }
    code[1] = 0;
    assert!(!assignments(&code));
    assert!(!assignments(&code[5..]));
}

#[test]
fn import_contract_requires_library_and_exact_name() {
    assert!(crt_exit("api-ms-win-crt-runtime-l1-1-0.dll!_exit"));
    assert!(crt_exit("UCRTBASE.DLL!exit"));
    for name in [
        "other.dll!exit",
        "ucrtbase.dll!_cexit",
        "msvcrt.dll!_c_exit",
        "ucrtbase.dll!EXIT",
    ] {
        assert!(!crt_exit(name));
    }
    assert!(terminal_import(
        "MSVCP140.dll!?_Xlength_error@std@@YAXPEBD@Z"
    ));
    assert!(!terminal_import("other.dll!?_Xlength_error@std@@YAXPEBD@Z"));
    assert!(!terminal_import(
        "MSVCP140.dll!?_Xlength_error@std@@YAXPEBD"
    ));
    assert!(!terminal_import("KERNEL32.dll!RaiseException"));
}

#[test]
fn fast_fail_requires_the_exact_interrupt() {
    assert!(fast_fail(&decode_typed(&[0xcd, 0x29], 0).unwrap()));
    for bytes in [
        &[0xcc][..],
        &[0xcd, 3],
        &[0xcd, 0x2a],
        &[0x0f, 0x0b],
        &[0xc3],
    ] {
        assert!(!fast_fail(&decode_typed(bytes, 0).unwrap()));
    }
}

#[test]
fn nonreturning_runtime_imports_are_exact() {
    for name in [
        "ucrtbase.dll!_invalid_parameter_noinfo_noreturn",
        "api-ms-win-crt-runtime-l1-1-0.dll!_invalid_parameter_noinfo_noreturn",
        "VCRUNTIME140.dll!_CxxThrowException",
        "api-ms-win-crt-private-l1-1-0.dll!_CxxThrowException",
    ] {
        assert!(eh_import(name));
        assert!(!terminal_import(name));
    }
    for name in [
        "other.dll!_CxxThrowException",
        "ucrtbase.dll!_invalid_parameter_noinfo",
        "ucrtbase.dll!_invalid_parameter",
        "kernel32.dll!TerminateProcess",
        "vcruntime140.dll!_cxxthrowexception",
    ] {
        assert!(!eh_import(name));
    }
}

#[test]
fn termination_needs_the_unique_full_width_process_handle() {
    use volcanica_core::cfg::{CodeRange, Edge};
    let transfer = |from_rva, kind, slot_rva| Edge {
        from_rva,
        kind,
        target_rva: None,
        resolution: Resolution::Indirect,
        target_owner_rva: None,
        slot_rva: Some(slot_rva),
    };
    let next = Edge {
        kind: EdgeKind::Continuation,
        target_rva: Some(0x1006),
        resolution: Resolution::Block,
        slot_rva: None,
        ..transfer(0x1000, EdgeKind::Call, 0x2000)
    };
    let mut g = Graph {
        range: CodeRange {
            begin_rva: 0x1000,
            end_rva: 0x1019,
            unwind_rva: None,
        },
        origin: Origin::Runtime,
        exception: None,
        issues: vec![],
        unvisited: vec![],
        blocks: vec![
            Block {
                begin_rva: 0x1000,
                end_rva: 0x1006,
                instructions: decode_body(&[0xff, 0x15, 0xfa, 0x0f, 0, 0], 0x1000),
                edges: vec![transfer(0x1000, EdgeKind::Call, 0x2000), next.clone()],
            },
            Block {
                begin_rva: 0x1006,
                end_rva: 0x1019,
                instructions: decode_body(
                    &[
                        0x48, 0x8b, 0xc8, 0xba, 1, 0, 0, 0, 0x48, 0x83, 0xc4, 0x28, 0x48, 0xff,
                        0x25, 0xef, 0x0f, 0, 0,
                    ],
                    0x1006,
                ),
                edges: vec![transfer(0x1012, EdgeKind::Jump, 0x2008)],
            },
        ],
    };
    let check = |g: &Graph, get: &str, end: &str| {
        let mut p = TerminalPadding {
            site_rva: 0,
            callees: BTreeSet::new(),
            imports: BTreeMap::new(),
        };
        let bindings = BTreeMap::from([(0x2000, get.to_string()), (0x2008, end.to_string())]);
        let ok = p.process_exit(&bindings, g, &g.blocks[1]).is_some();
        if ok {
            assert_eq!(p.imports, bindings);
        } else {
            assert!(p.imports.is_empty());
        }
        ok
    };
    let get = "KERNEL32.dll!GetCurrentProcess";
    let end = "kernel32.dll!TerminateProcess";
    assert!(check(&g, get, end));
    assert!(check(
        &g,
        "api-ms-win-core-processthreads-l1-1-0.dll!GetCurrentProcess",
        end
    ));
    assert!(!check(&g, "kernel32.dll!GetCurrentThread", end));
    assert!(!check(&g, get, "kernel32.dll!terminateprocess"));
    assert!(!check(&g, get, "other.dll!TerminateProcess"));
    g.blocks[0].edges.push(Edge {
        kind: EdgeKind::Jump,
        ..next
    });
    assert!(!check(&g, get, end));
    g.blocks[0].edges.pop();
    for bytes in [&[0x8b, 0xc8][..], &[0x48, 0x8b, 0xca], &[0x48, 0x8b, 0xc1]] {
        g.blocks[1].instructions[0].instruction = decode_typed(bytes, 0x1006).unwrap();
        assert!(!check(&g, get, end));
    }
}

#[test]
fn raise_exception_accepts_only_the_runtime_api_and_exact_export() {
    for name in [
        "kernel32.dll!RaiseException",
        "API-MS-Win-Core-ErrorHandling-L1-1-0.DLL!RaiseException",
    ] {
        assert!(raise_exception(name, ProofUse::Padding));
        assert!(!terminal_import(name));
        assert!(!eh_import(name));
    }
    for name in [
        "api-ms-win-core-errorhandling-l1-1-0.dll!raiseexception",
        "api-ms-win-core-errorhandling-l1-1-0.dll!RaiseFailFastException",
        "api-ms-win-core-processthreads-l1-1-0.dll!RaiseException",
        "other.dll!RaiseException",
    ] {
        assert!(!raise_exception(name, ProofUse::Padding));
    }
}

#[test]
fn api_set_exception_proof_is_local_to_padding() {
    let alias = "api-ms-win-core-errorhandling-l1-1-0.dll!RaiseException";
    assert!(raise_exception(alias, ProofUse::Padding));
    assert!(raise_exception(alias, ProofUse::ExceptionPadding));
    assert!(!raise_exception(alias, ProofUse::Pointer));
    assert!(raise_exception(
        "kernel32.dll!RaiseException",
        ProofUse::Pointer
    ));
}

#[test]
fn static_exit_requires_a_process_exit_slot() {
    for name in [
        "Kernel32.dll!ExitProcess",
        "api-ms-win-core-processthreads-l1-1-0.dll!ExitProcess",
    ] {
        assert!(kernel_import(name, "ExitProcess"));
        assert!(!terminal_import(name));
        assert!(!eh_import(name));
    }
    for name in [
        "kernel32.dll!TerminateProcess",
        "kernel32.dll!ExitThread",
        "kernel32.dll!exitprocess",
        "other.dll!ExitProcess",
        "ExitProcess",
    ] {
        assert!(!kernel_import(name, "ExitProcess"));
    }
}
