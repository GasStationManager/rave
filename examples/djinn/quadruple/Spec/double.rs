use djinn::djinn;

djinn! {
    #[requires(x as u64 + x as u64 <= u32::MAX as u64)]
    pub fn double(x: u32) -> r: u32 {
        r == x + x;
    }
}
