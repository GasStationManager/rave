use vstd::prelude::*;

verus! {

pub fn add(a: u32, b: u32) -> (r: u32)
    requires
        (a as int) + (b as int) <= 4294967295,
    ensures
        r == a + b,
{
    a + b
}

} // verus!
