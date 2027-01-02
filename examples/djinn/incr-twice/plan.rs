// Plan for `incr_twice`: increment the mutable counter twice.
pub fn incr_twice(c: &mut u32) {
    incr(c);
    incr(c);
}
