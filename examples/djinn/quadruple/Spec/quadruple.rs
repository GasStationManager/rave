use djinn::djinn;

djinn! {
    #[requires(x as u64 * 4 <= u32::MAX as u64)]
    pub fn quadruple(x: u32) -> r: u32 {
        r == x + x + x + x;
    }
}
