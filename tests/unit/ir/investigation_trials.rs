use super::*;
use serde_json::{Value, json};

fn sample() -> Value {
    json!({"schema":"volcanica.lpac.trials.v1","trials":[{
        "name":"a","family":"b","sha256":sha256(b"a"),"id":"one",
        "stdin_sha256":sha256(b"abc"),"exit_code":0,"stdout_bytes":3,
        "stdout_sha256":sha256(b"1\n"),"stderr_empty":true
    }]})
}
fn read(v: &Value) -> Result<Book> {
    Book::read(&serde_json::to_vec(v)?)
}
fn check(book: &mut Book, expected: &str) -> Result<Check> {
    book.check("a", "b", &sha256(b"a"), "one", b"abc", expected)
}

#[test]
fn exact_scope_and_single_use() -> Result<()> {
    let mut b = read(&sample())?;
    assert!(
        b.check("a", "b", &sha256(b"a"), "one", b"wrong", "1\n")
            .is_err()
    );
    assert!(
        b.check("a", "b", &sha256(b"b"), "one", b"abc", "1\n")
            .is_err()
    );
    assert!(check(&mut b, "1\r\n")?.matched);
    assert!(check(&mut b, "1\n").is_err());
    b.finish()
}
#[test]
fn reject_extra_and_duplicate_evidence() {
    let mut v = sample();
    assert!(read(&v).unwrap().finish().is_err());
    let duplicate = v["trials"][0].clone();
    v["trials"].as_array_mut().unwrap().push(duplicate);
    assert!(read(&v).is_err());
}
#[test]
fn disagreement_is_never_a_match() -> Result<()> {
    assert!(!check(&mut read(&sample())?, "2\n")?.matched);
    for (key, val) in [
        ("exit_code", json!(1)),
        ("stderr_empty", json!(false)),
        ("stdout_bytes", json!(4)),
    ] {
        let mut v = sample();
        v["trials"][0][key] = val;
        assert!(!check(&mut read(&v)?, "1\n")?.matched);
    }
    Ok(())
}
