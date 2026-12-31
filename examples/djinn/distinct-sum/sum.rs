use djinn::djinn;
djinn! {
    #[requires(v.iter().map(|x| *x as u64).sum() <= u64::MAX)]
    pub fn sum(v: &[u32]) -> r: u64 {
        r == v.iter().map(|x| *x as u64).sum();
    }
}
