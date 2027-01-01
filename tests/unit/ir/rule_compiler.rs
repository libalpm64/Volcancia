use super::{compile, parse};

fn lower(body: &str) -> Option<String> {
    let source = format!(
        r#"
        fn mix(a: u64, b: u64) {{
            let t = (a + 3) ^ b
            return t * t
        }}
        let x = symbolic<u64>("x")
        let y = symbolic<u64>("y")
        emit {{ example: {body} }}
    "#
    );
    let f = parse::parse_formula(&source, |_, _| {}).unwrap();
    compile(&f, "example", f.columns["example"])
}

#[test]
fn nested_helper_shares_its_intermediate_at_the_output_width() {
    let code = lower("u16(mix(x, y) - y)").unwrap();
    for op in [
        "constant(I16, 3)",
        "Binary::Add",
        "Binary::Xor",
        "Binary::Mul",
        "Binary::Sub",
    ] {
        assert_eq!(code.matches(op).count(), 1, "{code}");
    }
    assert_eq!(code.matches("b.binary(I16,").count(), 4);
}

#[test]
fn low_bits_require_a_width_preserving_expression() {
    for expression in [
        "u16(u8(x) + u8(y))",
        "u8(x >> 1)",
        "u8(x / y)",
        "u8(i64(x) + i64(y))",
    ] {
        assert!(lower(expression).is_none(), "{expression}");
    }
    assert!(lower("u8(u16(x) - u16(y))").is_some());
}
