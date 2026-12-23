use std::panic::{catch_unwind, panic_any};
use std::sync::atomic::{AtomicUsize, Ordering};

static CLEANUPS: AtomicUsize = AtomicUsize::new(0);
struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        CLEANUPS.fetch_add(1, Ordering::Relaxed);
    }
}
#[inline(never)]
fn fail(value: i32) -> i32 {
    panic_any(value);
}
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C-unwind" fn protected_frame(mode: i32) -> i32 {
    let _guard = Guard;
    match mode {
        1 => catch_unwind(|| fail(17)).unwrap_or(17),
        2 => fail(23),
        _ => 11,
    }
}
unsafe extern "C-unwind" {
    fn copied_frame(mode: i32) -> i32;
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let copy = std::env::args().len() > 1;
    for mode in 0..3 {
        CLEANUPS.store(0, Ordering::Relaxed);
        let result = catch_unwind(|| {
            if copy {
                // The fixture linker supplies a copy with the same ABI.
                unsafe { copied_frame(mode) }
            } else {
                protected_frame(mode)
            }
        });
        let value = result.unwrap_or_else(|e| *e.downcast::<i32>().unwrap());
        println!("{value} {}", CLEANUPS.load(Ordering::Relaxed));
    }
}
