pub fn swap_pair(p: &mut crate::spec::Pair) {
    let a = p.a;
    p.a = p.b;
    p.b = a;
}
