use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::spec::*;
#[allow(unused_imports)]
use crate::{AcceptorId, Ballot, ProposerId, Value};

use super::chosen::*;
use super::model::*;

pub open spec fn prepare_msgs_valid(s: ClusterState) -> bool {
    forall|a: AcceptorId, from: ProposerId, b: Ballot|
        #![trigger s.acceptor_messages.contains((a, AcceptorMsg::Prepare(from, b)))]
        s.acceptor_messages.contains((a, AcceptorMsg::Prepare(from, b))) ==> {
            &&& s.acceptors.contains_key(a)
            &&& s.proposers.contains_key(from)
            &&& b.proposer == from
        }
}

pub open spec fn promise_msgs_valid(s: ClusterState) -> bool {
    forall|p: ProposerId, b: Ballot, a: AcceptorId, vb_opt: Option<ValBal>|
        #![trigger s.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt)))]
        s.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))) ==> {
            &&& p == b.proposer
            &&& s.proposers.contains_key(p)
            &&& s.acceptors.contains_key(a)
            &&& match s.acceptors[a].promised {
                Some(promised) => ballot_le(b, promised),
                None => false,
            }
            &&& match vb_opt {
                Some(vb) => {
                    &&& ballot_valid(s, vb.b)
                    &&& ballot_lt(vb.b, b)
                    &&& proposal_value(s, vb.b, vb.v)
                    &&& match s.acceptors[a].accepted {
                        Some(current) => ballot_le(vb.b, current.b),
                        None => false,
                    }
                }
                None => true,
            }
        }
}

pub open spec fn promise_messages_unique(s: ClusterState) -> bool {
    forall|p: ProposerId, b: Ballot, a: AcceptorId, vb_opt1: Option<ValBal>, vb_opt2: Option<ValBal>|
        #![trigger s.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt1))), s.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt2)))]
        s.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt1)))
            && s.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt2)))
        ==> vb_opt1 == vb_opt2
}

pub open spec fn propose_msgs_valid(s: ClusterState) -> bool {
    forall|a: AcceptorId, b: Ballot, v: Value|
        #![trigger s.acceptor_messages.contains((a, AcceptorMsg::Propose(b, v)))]
        s.acceptor_messages.contains((a, AcceptorMsg::Propose(b, v))) ==> {
            &&& s.acceptors.contains_key(a)
            &&& proposal_value(s, b, v)
        }
}

pub open spec fn message_inv(s: ClusterState) -> bool {
    &&& prepare_msgs_valid(s)
    &&& promise_msgs_valid(s)
    &&& promise_messages_unique(s)
    &&& propose_msgs_valid(s)
}

pub open spec fn proposals_valid(s: ClusterState, topology: Topology) -> bool {
    forall|b: Ballot|
        #![trigger s.proposals.contains_key(b)]
        s.proposals.contains_key(b) ==> {
            &&& ballot_valid(s, b)
            &&& s.proposal_quorums.contains_key(b)
            &&& s.proposal_heard.contains_key(b)
            &&& s.proposal_quorums[b].finite()
            &&& s.proposal_quorums[b].subset_of(topology.acceptors.to_set())
            &&& has_quorum(topology.f, s.proposal_quorums[b])
            &&& match s.proposal_heard[b] {
                Some(heard) => {
                    &&& ballot_lt(heard, b)
                    &&& s.proposals.contains_key(heard)
                    &&& s.proposals[heard] == s.proposals[b]
                }
                None => true,
            }
        }
}

pub open spec fn acceptor_valid_promised_and_accepted(s: ClusterState) -> bool {
    forall|a: AcceptorId|
        #![trigger s.acceptors[a]]
        s.acceptors.contains_key(a) ==> {
            &&& match s.acceptors[a].promised {
                Some(b) => ballot_valid(s, b),
                None => true,
            }
            &&& match s.acceptors[a].accepted {
                Some(vb) => {
                    &&& proposal_value(s, vb.b, vb.v)
                    &&& match s.acceptors[a].promised {
                        Some(promised) => ballot_le(vb.b, promised),
                        None => false,
                    }
                }
                None => true,
            }
        }
}

pub open spec fn proposer_valid(s: ClusterState) -> bool {
    forall|p: ProposerId|
        #![trigger s.proposers[p]]
        s.proposers.contains_key(p) ==> {
            &&& s.proposers[p].current_ballot.proposer == p
            &&& s.proposers[p].next_ballot.proposer == p
            &&& s.proposers[p].started ==> ballot_lt(s.proposers[p].current_ballot, s.proposers[p].next_ballot)
            &&& match s.proposers[p].highest_heard_ballot {
                Some(heard) => {
                    &&& ballot_lt(heard, s.proposers[p].current_ballot)
                    &&& proposal_value(s, heard, s.proposers[p].current_value)
                }
                None => true,
            }
            &&& !s.proposers[p].sent_proposal ==> !s.proposals.contains_key(s.proposers[p].current_ballot)
            &&& forall|b: Ballot|
                #![trigger s.proposals.contains_key(b)]
                s.proposals.contains_key(b) && b.proposer == p ==> ballot_lt(b, s.proposers[p].next_ballot)
            &&& s.proposers[p].sent_proposal ==> proposal_value(
                s,
                s.proposers[p].current_ballot,
                s.proposers[p].current_value,
            )
        }
}

pub open spec fn proposer_promises_valid(s: ClusterState) -> bool {
    forall|p: ProposerId, a: AcceptorId|
        #![trigger s.proposers[p].promise_state().received_promises.contains(a)]
        s.proposers.contains_key(p) && s.proposers[p].promise_state().received_promises.contains(a)
        ==> {
            &&& s.acceptors.contains_key(a)
            &&& exists|vb_opt: Option<ValBal>| #![auto]
                s.proposer_messages.contains((
                    p,
                    ProposerMsg::Promise(s.proposers[p].current_ballot, a, vb_opt),
                ))
            &&& match s.acceptors[a].promised {
                Some(promised) => ballot_le(s.proposers[p].current_ballot, promised),
                None => false,
            }
        }
}

pub open spec fn proposer_highest_heard_covers_received_promises(s: ClusterState) -> bool {
    forall|p: ProposerId, a: AcceptorId, vb: ValBal|
        #![trigger s.proposer_messages.contains((p, ProposerMsg::Promise(s.proposers[p].current_ballot, a, Some(vb))))]
        s.proposers.contains_key(p)
            && s.proposers[p].promise_state().received_promises.contains(a)
            && s.proposer_messages.contains((p, ProposerMsg::Promise(s.proposers[p].current_ballot, a, Some(vb))))
        ==> match s.proposers[p].promise_state().highest_heard_ballot {
            Some(heard) => ballot_le(vb.b, heard),
            None => false,
        }
}

pub open spec fn acceptor_accepted_ballot(s: ClusterState, a: AcceptorId, vb: ValBal) -> bool {
    s.acceptors.contains_key(a) && s.acceptors[a].accepted == Some(vb)
}

pub open spec fn proposal_quorum_promises_backed(s: ClusterState) -> bool {
    forall|b: Ballot, a: AcceptorId|
        #![trigger s.proposal_quorums[b].contains(a)]
        s.proposals.contains_key(b) && s.proposal_quorums.contains_key(b) && s.proposal_quorums[b].contains(a)
        ==> exists|vb_opt: Option<ValBal>| #![auto]
            s.proposer_messages.contains((b.proposer, ProposerMsg::Promise(b, a, vb_opt)))
}

pub open spec fn proposal_heard_covers_promises(s: ClusterState) -> bool {
    forall|b: Ballot, a: AcceptorId, vb: ValBal|
        #![trigger s.proposer_messages.contains((b.proposer, ProposerMsg::Promise(b, a, Some(vb))))]
        s.proposals.contains_key(b)
            && s.proposal_quorums.contains_key(b)
            && s.proposal_quorums[b].contains(a)
            && s.proposer_messages.contains((b.proposer, ProposerMsg::Promise(b, a, Some(vb))))
        ==> match s.proposal_heard[b] {
            Some(heard) => ballot_le(vb.b, heard),
            None => false,
        }
}

pub open spec fn promise_covers_lower_accepted_ballots(s: ClusterState) -> bool {
    forall|p: ProposerId, b: Ballot, a: AcceptorId, vb: ValBal, vb_opt: Option<ValBal>|
        #![trigger s.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))), acceptor_accepted_ballot(s, a, vb)]
        s.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt)))
            && acceptor_accepted_ballot(s, a, vb)
            && ballot_lt(vb.b, b)
        ==> match vb_opt {
            Some(vb2) => ballot_le(vb.b, vb2.b),
            None => false,
        }
}

pub open spec fn chosen_value_stable(s: ClusterState) -> bool {
    forall|chosen_vb: ValBal, a: AcceptorId, later_vb: ValBal|
        #![trigger chosen(s, chosen_vb), acceptor_accepted_ballot(s, a, later_vb)]
        chosen(s, chosen_vb)
            && acceptor_accepted_ballot(s, a, later_vb)
            && ballot_le(chosen_vb.b, later_vb.b)
        ==> later_vb.v == chosen_vb.v
}

pub open spec fn protocol_inv(s: ClusterState, topology: Topology) -> bool {
    &&& proposals_valid(s, topology)
    &&& acceptor_valid_promised_and_accepted(s)
    &&& proposer_valid(s)
    &&& proposer_promises_valid(s)
    &&& proposer_highest_heard_covers_received_promises(s)
    &&& proposal_quorum_promises_backed(s)
    &&& proposal_heard_covers_promises(s)
    &&& promise_covers_lower_accepted_ballots(s)
    &&& chosen_value_stable(s)
}

}
