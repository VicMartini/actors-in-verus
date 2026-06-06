use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::spec::*;
#[allow(unused_imports)]
use crate::{Ballot, Value};

pub open spec fn wf_inv(s: ClusterState, topology: Topology) -> bool {
    topology_wf(s, topology)
}

pub open spec fn ballot_valid(s: ClusterState, b: Ballot) -> bool {
    s.proposers.contains_key(b.proposer)
}

pub open spec fn proposal_value(s: ClusterState, b: Ballot, v: Value) -> bool {
    s.proposals.contains_key(b) && s.proposals[b] == v
}

}
