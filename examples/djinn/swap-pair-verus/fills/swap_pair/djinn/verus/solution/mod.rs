use vstd::prelude::*;
verus! {
pub fn swap_pair(p: &mut crate::spec::Pair)
    ensures
        final(p).a == old(p).b,
        final(p).b == old(p).a,
{
    let a = p.a;
    p.a = p.b;
    p.b = a;
}
} // verus!
