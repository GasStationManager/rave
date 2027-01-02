//! Root: the sum of the distinct elements of a `u32` slice, when that sum
//! fits in a `u64`. Djinn requires the result to be unique, so this
//! specification fixes the value, not an algorithm.

use djinn::djinn;

djinn! {
    pub rel nodup(v: &[u32]) {
        for i in 0..v.len() {
            for j in 0..v.len() {
                i != j => v[i] != v[j];
            }
        }
    }

    /// `t` holds exactly the values of `list`, each once, in order of first
    /// appearance.
    pub rel deduped(list: &[u32]) -> t: Vec<u32> {
        nodup(&t);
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

    pub rel summed(v: &[u32]) -> r: u64 {
        r == v.iter().map(|x| *x as u64).sum();
    }

    #[requires(distinct_sum_fits(v))]
    pub fn distinct_sum(v: &[u32]) -> r: u64 {
        exists d: Vec<u32> {
            deduped(v) == d;
            summed(&d) == r;
        }
    }

    pub rel distinct_sum_fits(v: &[u32]) {
        exists d: Vec<u32> {
            deduped(v) == d;
            d.iter().map(|x| *x as u64).sum() <= u64::MAX;
        }
    }
}
