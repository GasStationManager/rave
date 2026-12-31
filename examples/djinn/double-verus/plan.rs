// Plan for `double`: call the child `add` on the argument and itself.
// The gate checks this against `add`'s contract before any fill exists.
use vstd::prelude::*;

verus! {

pub fn double(x: u32) -> (r: u32)
    requires
        (x as int) + (x as int) <= 4294967295,
    ensures
        r as int == (x as int) + (x as int),
{
    crate::spec::add(x, x)
}

} // verus!
