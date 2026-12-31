use djinn::djinn;
djinn! {
    #[requires(for i in 0..v.len(): v[i] < u32::MAX)]
    pub fn incr_all(v: &mut Vec<u32>) {
        v.len() == old(v).len();
        for i in 0..v.len() {
            v[i] == old(v)[i] + 1;
        }
    }
}
