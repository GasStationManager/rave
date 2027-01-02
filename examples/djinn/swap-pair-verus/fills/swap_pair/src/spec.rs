use djinn::djinn;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

djinn! {
    pub fn swap_pair(p: &mut Pair) {
        p.a == old(p).b;
        p.b == old(p).a;
    }
}
