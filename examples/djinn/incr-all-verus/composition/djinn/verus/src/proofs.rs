//! The implementer's file. Written once by `cargo djinn translate`, never
//! overwritten. Fill in every `proof fn` (replace the TODO marker with a proof);
//! add any helper lemmas you need in this file, or in modules under `proofs/`
//! (`mod helper;` here loads `proofs/helper.rs`).
#![allow(unused_imports, unused_variables, unused_parens, non_snake_case, dead_code)]
use vstd::prelude::*;
use crate::relations::*;
use crate::vocab::*;

verus! {

// ---- incr

pub proof fn incr_unambiguous(c_old: u32, o1: u32, o2: u32)
    requires
        incr_spec(c_old, o1),
        incr_spec(c_old, o2),
    ensures
        incr_unambiguous_post(c_old, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- incr_all

pub proof fn incr_all_unambiguous(v_old: Seq<u32>, o1: Seq<u32>, o2: Seq<u32>)
    requires
        incr_all_spec(v_old, o1),
        incr_all_spec(v_old, o2),
    ensures
        incr_all_unambiguous_post(v_old, o1, o2),
{
    assert(o1 =~= o2);
}

pub proof fn incr_all_wf(v_old: Seq<u32>, v: Seq<u32>)
    requires
        incr_all_spec(v_old, v),
    ensures
        incr_all_wf_post(v_old, v),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

} // verus!
