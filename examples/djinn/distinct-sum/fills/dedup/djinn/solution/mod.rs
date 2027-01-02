fn contains_from(v: &[u32], n: usize, x: u32) -> bool {
    if n == 0 {
        false
    } else if v[n - 1] == x {
        true
    } else {
        contains_from(v, n - 1, x)
    }
}

fn dedup_to(v: &[u32], n: usize) -> Vec<u32> {
    if n == 0 {
        Vec::new()
    } else {
        let mut prev = dedup_to(v, n - 1);
        let x = v[n - 1];
        if contains_from(&prev, prev.len(), x) {
            prev
        } else {
            prev.push(x);
            prev
        }
    }
}

pub fn dedup(v: &[u32]) -> Vec<u32> {
    dedup_to(v, v.len())
}
