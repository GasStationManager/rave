use djinn::djinn;
djinn! {
    #[requires(*c < u32::MAX)]
    pub fn incr(c: &mut u32) {
        *c == old(*c) + 1;
    }
}
