use djinn::djinn;
djinn! {
    pub rel deduped(list: &[u32]) -> t: Vec<u32> {
        for i in 0..t.len() {
            for j in 0..t.len() {
                i != j => t[i] != t[j];
            }
        }
        for x in list { x in t; }
        for x in t { x in list; }
        for i in 0..t.len() {
            exists j in 0..list.len() {
                list[j] == t[i];
                for k in 0..j { list[k] != t[i]; }
                for p in 0..i {
                    exists q in 0..j { list[q] == t[p]; }
                }
            }
        }
    }

    pub fn dedup(v: &[u32]) -> r: Vec<u32> {
        deduped(v) == r;
    }
}
