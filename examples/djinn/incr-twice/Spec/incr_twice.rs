use djinn::djinn;
djinn! {
    #[requires(*c <= u32::MAX - 2)]
    pub fn incr_twice(c: &mut u32) {
        *c == old(*c) + 2;
    }
}
