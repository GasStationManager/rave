use vstd::prelude::*;
verus! {
pub fn flip(f: &mut crate::spec::Flag)
    ensures
        match old(f) {
            crate::spec::Flag::Off => *final(f) == crate::spec::Flag::On,
            crate::spec::Flag::On => *final(f) == crate::spec::Flag::Off,
        },
{
    match *f {
        crate::spec::Flag::Off => { *f = crate::spec::Flag::On; }
        crate::spec::Flag::On => { *f = crate::spec::Flag::Off; }
    }
}
} // verus!
