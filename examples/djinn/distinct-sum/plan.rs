// Plan for `distinct_sum`: deduplicate, then sum. The children are
// parameters in the Rave sense: this file calls them by the names of
// their interfaces, and the gate supplies stubs with those signatures
// until the children are filled.

pub fn distinct_sum(v: &[u32]) -> u64 {
    let d = dedup(v);
    sum(&d)
}
