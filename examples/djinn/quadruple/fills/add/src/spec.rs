use djinn::djinn;

djinn! {
    #[requires(a as u64 + b as u64 <= u32::MAX as u64)]
    pub fn add(a: u32, b: u32) -> r: u32 {
        r == a + b;
    }
}
