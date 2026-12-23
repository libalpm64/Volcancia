use super::*;
use volcanica_core::cfg::Located;

fn assignments(mut code: &[u8]) -> bool {
    let mut prior = vec![];
    let mut rva = 0x1000;
    while !code.is_empty() {
        let instruction = decode_typed(code, rva).unwrap();
        code = &code[usize::from(instruction.len)..];
        let next = rva + u32::from(instruction.len);
        prior.push(Located { rva, instruction });
        rva = next;
    }
    noncontinuable(&prior)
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
