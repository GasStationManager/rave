use vstd::prelude::*;

verus! {

pub fn incr_all(v: &mut Vec<u32>)
    requires
        forall|i: int| 0 <= i < old(v)@.len() ==> old(v)@[i] < u32::MAX,
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|i: int| 0 <= i < final(v)@.len() ==> final(v)@[i] == old(v)@[i] + 1,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            v@.len() == old(v)@.len(),
            forall|j: int| 0 <= j < i ==> v@[j] == old(v)@[j] + 1,
            forall|j: int| i <= j < v@.len() ==> v@[j] == old(v)@[j],
            forall|j: int| 0 <= j < old(v)@.len() ==> old(v)@[j] < u32::MAX,
        decreases v.len() - i,
    {
        let ghost before = v@;
        let elem = &mut v[i];
        crate::spec::incr(elem);
        assert(v@ =~= before.update(i as int, (before[i as int] + 1) as u32));
        i = i + 1;
    }
}

} // verus!
