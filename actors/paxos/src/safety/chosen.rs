use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::spec::*;
#[allow(unused_imports)]
use crate::{AcceptorId, Ballot, ProposerId};

use super::ballots::*;
use super::invariants::*;
use super::model::*;

pub open spec fn acceptors_accepting(s: ClusterState, vb: ValBal) -> Set<AcceptorId> {
    Set::new(|a: AcceptorId| s.acceptors.contains_key(a) && s.acceptors[a].accepted == Some(vb))
}

pub open spec fn chosen(s: ClusterState, vb: ValBal) -> bool {
    &&& proposal_value(s, vb.b, vb.v)
    &&& s.proposers.contains_key(vb.b.proposer)
    &&& acceptors_accepting(s, vb).finite()
    &&& has_quorum(s.proposers[vb.b.proposer].f, acceptors_accepting(s, vb))
}

pub open spec fn at_most_one_chosen_val(s: ClusterState) -> bool {
    forall|vb1: ValBal, vb2: ValBal|
        #![auto]
        chosen(s, vb1) && chosen(s, vb2) ==> vb1.v == vb2.v
}

pub open spec fn safety(s: ClusterState) -> bool {
    at_most_one_chosen_val(s)
}

pub open spec fn inv(s: ClusterState, topology: Topology) -> bool {
    &&& wf_inv(s, topology)
    &&& message_inv(s)
    &&& protocol_inv(s, topology)
}

pub proof fn acceptors_accepting_finite(s: ClusterState, topology: Topology, vb: ValBal)
    requires
        topology_wf(s, topology),
    ensures
        acceptors_accepting(s, vb).finite(),
        acceptors_accepting(s, vb).subset_of(topology.acceptors.to_set()),
{
    topology.acceptors.unique_seq_to_set();
    vstd::seq_lib::seq_to_set_is_finite(topology.acceptors);
    assert forall|a: AcceptorId| acceptors_accepting(s, vb).contains(a) implies topology.acceptors.to_set().contains(a) by {
        assert(s.acceptors.contains_key(a));
        assert(topology_wf(s, topology));
    };
    vstd::set_lib::lemma_set_subset_finite(topology.acceptors.to_set(), acceptors_accepting(s, vb));
}

pub proof fn received_promises_finite(s: ClusterState, topology: Topology, p: ProposerId)
    requires
        inv(s, topology),
        s.proposers.contains_key(p),
    ensures
        s.proposers[p].received_promises.finite(),
        s.proposers[p].received_promises.subset_of(topology.acceptors.to_set()),
{
    topology.acceptors.unique_seq_to_set();
    vstd::seq_lib::seq_to_set_is_finite(topology.acceptors);
    assert forall|a: AcceptorId| #![auto] s.proposers[p].received_promises.contains(a) implies topology.acceptors.to_set().contains(a) by {
        lemma_promise_state_received_promise(s.proposers[p], a);
        assert(s.proposers[p].promise_state().received_promises.contains(a));
        assert(proposer_promises_valid(s));
        assert(s.acceptors.contains_key(a));
        assert(topology_wf(s, topology));
    };
    vstd::set_lib::lemma_set_subset_finite(topology.acceptors.to_set(), s.proposers[p].received_promises);
}

pub proof fn chosen_nonempty(s: ClusterState, topology: Topology, vb: ValBal) -> (a: AcceptorId)
    requires
        inv(s, topology),
        chosen(s, vb),
    ensures
        acceptors_accepting(s, vb).contains(a),
        s.acceptors.contains_key(a),
        s.acceptors[a].accepted == Some(vb),
{
    let support = acceptors_accepting(s, vb);
    acceptors_accepting_finite(s, topology, vb);
    assert(s.proposers[vb.b.proposer].f == topology.f);
    assert(has_quorum(topology.f, support));
    assert(support.len() >= topology.f + 1);
    assert(support.len() >= 1);
    vstd::set_lib::lemma_set_empty_equivalency_len(support);
    let a = support.choose();
    assert(support.contains(a));
    a
}

pub proof fn quorum_intersection(
    topology: Topology,
    q1: Set<AcceptorId>,
    q2: Set<AcceptorId>,
) -> (a: AcceptorId)
    requires
        topology.acceptors.no_duplicates(),
        topology.acceptors.len() == 2 * topology.f + 1,
        q1.finite(),
        q2.finite(),
        q1.subset_of(topology.acceptors.to_set()),
        q2.subset_of(topology.acceptors.to_set()),
        has_quorum(topology.f, q1),
        has_quorum(topology.f, q2),
    ensures
        q1.contains(a),
        q2.contains(a),
{
    topology.acceptors.unique_seq_to_set();
    vstd::seq_lib::seq_to_set_is_finite(topology.acceptors);
    vstd::set_lib::lemma_len_subset(q1 + q2, topology.acceptors.to_set());
    vstd::set_lib::lemma_set_intersect_union_lens(q1, q2);
    assert((q1 + q2).len() <= topology.acceptors.to_set().len());
    assert((q1 + q2).len() + q1.intersect(q2).len() == q1.len() + q2.len());
    assert(q1.len() >= topology.f + 1);
    assert(q2.len() >= topology.f + 1);
    assert(topology.acceptors.to_set().len() == 2 * topology.f + 1);
    assert(q1.intersect(q2).len() >= 1);
    vstd::set_lib::lemma_set_empty_equivalency_len(q1.intersect(q2));
    let a = q1.intersect(q2).choose();
    assert(q1.intersect(q2).contains(a));
    a
}

pub proof fn ballot_total(a: Ballot, b: Ballot)
    ensures
        ballot_le(a, b) || ballot_le(b, a),
{
    if a.round < b.round {
        assert(ballot_lt(a, b));
    } else if b.round < a.round {
        assert(ballot_lt(b, a));
    } else {
        assert(a.round == b.round);
        if a.proposer < b.proposer {
            assert(ballot_lt(a, b));
        } else if b.proposer < a.proposer {
            assert(ballot_lt(b, a));
        } else {
            assert(a.proposer == b.proposer);
            assert(a == b);
        }
    }
}

pub proof fn proposal_hears_chosen(
    s: ClusterState,
    topology: Topology,
    chosen_vb: ValBal,
    b: Ballot,
)
    requires
        wf_inv(s, topology),
        proposals_valid(s, topology),
        proposal_quorum_promises_backed(s),
        proposal_heard_covers_promises(s),
        promise_covers_lower_accepted_ballots(s),
        chosen(s, chosen_vb),
        s.proposals.contains_key(b),
        ballot_lt(chosen_vb.b, b),
    ensures
        match s.proposal_heard[b] {
            Some(heard) => ballot_le(chosen_vb.b, heard),
            None => false,
        },
{
    let accept_quorum = acceptors_accepting(s, chosen_vb);
    let promise_quorum = s.proposal_quorums[b];
    acceptors_accepting_finite(s, topology, chosen_vb);
    assert(proposals_valid(s, topology));
    assert(s.proposal_quorums.contains_key(b));
    assert(s.proposers[chosen_vb.b.proposer].f == topology.f);
    let a = quorum_intersection(topology, accept_quorum, promise_quorum);
    assert(acceptor_accepted_ballot(s, a, chosen_vb));
    assert(proposal_quorum_promises_backed(s));
    let vb_opt = choose|vb_opt: Option<ValBal>| #![auto]
        s.proposer_messages.contains((b.proposer, ProposerMsg::Promise(b, a, vb_opt)));
    assert(promise_covers_lower_accepted_ballots(s));
    assert(match vb_opt {
        Some(vb2) => ballot_le(chosen_vb.b, vb2.b),
        None => false,
    });
    match vb_opt {
        Some(vb2) => {
            assert(proposal_heard_covers_promises(s));
            assert(match s.proposal_heard[b] {
                Some(heard) => ballot_le(vb2.b, heard),
                None => false,
            });
            match s.proposal_heard[b] {
                Some(heard) => {
                    ballot_le_trans(chosen_vb.b, vb2.b, heard);
                }
                None => {
                    assert(false);
                }
            }
        }
        None => {
            assert(false);
        }
    }
}

pub proof fn proposal_value_matches_chosen(
    s: ClusterState,
    topology: Topology,
    chosen_vb: ValBal,
    b: Ballot,
)
    requires
        wf_inv(s, topology),
        proposals_valid(s, topology),
        proposal_quorum_promises_backed(s),
        proposal_heard_covers_promises(s),
        promise_covers_lower_accepted_ballots(s),
        chosen(s, chosen_vb),
        s.proposals.contains_key(b),
        ballot_le(chosen_vb.b, b),
    ensures
        s.proposals[b] == chosen_vb.v,
    decreases b.round, b.proposer,
{
    if chosen_vb.b == b {
        assert(proposal_value(s, chosen_vb.b, chosen_vb.v));
    } else {
        assert(ballot_lt(chosen_vb.b, b));
        proposal_hears_chosen(s, topology, chosen_vb, b);
        match s.proposal_heard[b] {
            Some(heard) => {
                assert(proposals_valid(s, topology));
                assert(ballot_lt(heard, b));
                assert(s.proposals.contains_key(heard));
                assert(s.proposals[heard] == s.proposals[b]);
                assert(ballot_le(chosen_vb.b, heard));
                proposal_value_matches_chosen(s, topology, chosen_vb, heard);
            }
            None => {
                assert(false);
            }
        }
    }
}

pub proof fn chosen_values_unique(s: ClusterState, topology: Topology, vb1: ValBal, vb2: ValBal)
    requires
        inv(s, topology),
        chosen(s, vb1),
        chosen(s, vb2),
    ensures
        vb1.v == vb2.v,
{
    ballot_total(vb1.b, vb2.b);
    if ballot_le(vb1.b, vb2.b) {
        let a = chosen_nonempty(s, topology, vb2);
        assert(chosen_value_stable(s));
        assert(s.acceptors[a].accepted == Some(vb2));
        assert(acceptor_accepted_ballot(s, a, vb2));
        assert(chosen(s, vb1));
        assert(vb2.v == vb1.v);
    } else {
        assert(ballot_le(vb2.b, vb1.b));
        let a = chosen_nonempty(s, topology, vb1);
        assert(chosen_value_stable(s));
        assert(s.acceptors[a].accepted == Some(vb1));
        assert(acceptor_accepted_ballot(s, a, vb1));
        assert(chosen(s, vb2));
        assert(vb1.v == vb2.v);
    }
}

}
