use super::*;

#[test]
fn compare_all_byte_pairs_at_native_width() {
    for rhs in 0..=255 {
        let test = Test {
            width: 8,
            result: 8,
            rhs,
        };
        for x in 0..=255u64 {
            let (a, b) = (x as i8, rhs as i8);
            for (op, expected) in [
                ("je", x == rhs),
                ("jne", x != rhs),
                ("ja", x > rhs),
                ("jae", x >= rhs),
                ("jb", x < rhs),
                ("jbe", x <= rhs),
                ("jg", a > b),
                ("jge", a >= b),
                ("jl", a < b),
                ("jle", a <= b),
                ("js", a.wrapping_sub(b) < 0),
                ("jns", a.wrapping_sub(b) >= 0),
            ] {
                assert_eq!(test.taken(op, 0xab00 | x), Some(expected), "{x} {op} {rhs}");
            }
        }
    }
}
