use vstd::prelude::*;
verus! {
pub fn incr(c: &mut u32)
    requires
        *old(c) < u32::MAX,
    ensures
        *final(c) == *old(c) + 1,
{
    *c = *c + 1;
}
} // verus!
