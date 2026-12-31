fn sum_from(v: &[u32], i: usize, acc: u64) -> u64 {
    if i >= v.len() {
        acc
    } else {
        sum_from(v, i + 1, acc + v[i] as u64)
    }
}

pub fn sum(v: &[u32]) -> u64 {
    sum_from(v, 0, 0)
}
