use vstd::prelude::*;

verus! {

use crate::{AcceptorId, Ballot, ProposerId, Value};

#[allow(unused_imports)]
use super::{Acceptor, AcceptorMsg, ActorSpec, ClusterSpec, Effect, Message, Proposer, ProposerMsg};

pub ghost struct ClusterState {
    pub proposers: Map<ProposerId, Proposer>,
    pub acceptors: Map<AcceptorId, Acceptor>,
    pub proposals: Map<Ballot, Value>,
    pub proposal_quorums: Map<Ballot, Set<AcceptorId>>,
    pub proposal_heard: Map<Ballot, Option<Ballot>>,
    pub proposer_messages: Set<(ProposerId, ProposerMsg)>,
    pub acceptor_messages: Set<(AcceptorId, AcceptorMsg)>,
}

pub ghost struct Topology {
    pub f: nat,
    pub proposers: Seq<ProposerId>,
    pub acceptors: Seq<AcceptorId>,
}

pub ghost enum EnvironmentEvent {
    ClientRequest(ProposerId, Value),
    DeliverToProposer(ProposerId, ProposerMsg),
    DeliverToAcceptor(AcceptorId, AcceptorMsg),
}

pub struct PaxosCluster;

pub open spec fn proposer_effect_messages(effs: Seq<Effect>) -> Set<(AcceptorId, AcceptorMsg)> {
    Set::new(|pair: (AcceptorId, AcceptorMsg)|
        exists|i: int| 0 <= i < effs.len() && effs[i] == (pair.0, Message::Acceptor(pair.1)))
}

pub open spec fn acceptor_effect_messages_to_proposer(effs: Seq<Effect>) -> Set<(ProposerId, ProposerMsg)> {
    Set::new(|pair: (ProposerId, ProposerMsg)| exists|i: int|
        0 <= i < effs.len() && effs[i] == (pair.0, Message::Proposer(pair.1)))
}

pub open spec fn apply_proposer_effects(messages: Set<(AcceptorId, AcceptorMsg)>, effs: Seq<Effect>) -> Set<(AcceptorId, AcceptorMsg)> {
    messages.union(proposer_effect_messages(effs))
}

pub open spec fn apply_acceptor_effects_to_proposer(messages: Set<(ProposerId, ProposerMsg)>, effs: Seq<Effect>) -> Set<(ProposerId, ProposerMsg)> {
    messages.union(acceptor_effect_messages_to_proposer(effs))
}

pub open spec fn topology_wf(s: ClusterState, topology: Topology) -> bool {
    &&& 0 < topology.f
    &&& topology.proposers.no_duplicates()
    &&& topology.acceptors.no_duplicates()
    &&& topology.acceptors.len() == 2 * topology.f + 1
    &&& forall|i: int|
        #![auto]
        0 <= i < topology.proposers.len() ==> s.proposers.contains_key(topology.proposers[i])
    &&& forall|i: int|
        #![auto]
        0 <= i < topology.acceptors.len() ==> s.acceptors.contains_key(topology.acceptors[i])
    &&& forall|h: ProposerId|
        #![trigger s.proposers[h]]
        s.proposers.contains_key(h) ==> {
            &&& topology.proposers.contains(h)
            &&& s.proposers[h].id == h
            &&& s.proposers[h].f == topology.f
            &&& s.proposers[h].acceptors == topology.acceptors
            &&& s.proposers[h].current_ballot.proposer == h
            &&& s.proposers[h].next_ballot.proposer == h
        }
    &&& forall|h: AcceptorId|
        #![trigger s.acceptors[h]]
        s.acceptors.contains_key(h) ==> {
            &&& topology.acceptors.contains(h)
            &&& s.acceptors[h].id == h
        }
}

pub open spec fn init(s: ClusterState) -> bool {
    &&& s.proposer_messages == Set::<(ProposerId, ProposerMsg)>::empty()
    &&& s.acceptor_messages == Set::<(AcceptorId, AcceptorMsg)>::empty()
    &&& s.proposals == Map::<Ballot, Value>::empty()
    &&& s.proposal_quorums == Map::<Ballot, Set<AcceptorId>>::empty()
    &&& s.proposal_heard == Map::<Ballot, Option<Ballot>>::empty()
    &&& forall|h: ProposerId|
        #![trigger s.proposers[h]]
        s.proposers.contains_key(h) ==> {
            &&& !s.proposers[h].started
            &&& !s.proposers[h].sent_proposal
            &&& s.proposers[h].current_ballot == super::proposer::ballot_first(h)
            &&& s.proposers[h].next_ballot == super::proposer::ballot_first(h)
            &&& s.proposers[h].received_promises == Set::<AcceptorId>::empty()
            &&& s.proposers[h].highest_heard_ballot.is_none()
            &&& s.proposers[h].current_value == s.proposers[h].preferred_value
        }
    &&& forall|h: AcceptorId|
        #![trigger s.acceptors[h]]
        s.acceptors.contains_key(h) ==> {
            &&& s.acceptors[h].promised.is_none()
            &&& s.acceptors[h].accepted.is_none()
        }
}

pub open spec fn next_by(pre: ClusterState, post: ClusterState, e: EnvironmentEvent) -> bool {
    match e {
        EnvironmentEvent::ClientRequest(pid, v) => {
            &&& pre.proposers.contains_key(pid)
            &&& post.proposers == pre.proposers
            &&& post.acceptors == pre.acceptors
            &&& post.proposals == pre.proposals
            &&& post.proposal_quorums == pre.proposal_quorums
            &&& post.proposal_heard == pre.proposal_heard
            &&& post.proposer_messages == pre.proposer_messages.insert((pid, ProposerMsg::ClientRequest(v)))
            &&& post.acceptor_messages == pre.acceptor_messages
        }
        EnvironmentEvent::DeliverToProposer(pid, msg) => {
            &&& pre.proposers.contains_key(pid)
            &&& pre.proposer_messages.contains((pid, msg))
            &&& post.proposers.dom() == pre.proposers.dom()
            &&& {
                let o = Proposer::receive(pre.proposers[pid], msg);
                let p = o.0;
                &&& post.proposers[pid] == p
                &&& post.proposers[pid].id == pre.proposers[pid].id
                &&& post.proposers[pid].f == pre.proposers[pid].f
                &&& post.proposers[pid].acceptors == pre.proposers[pid].acceptors
                &&& post.proposers[pid].preferred_value == pre.proposers[pid].preferred_value
                &&& forall|g: ProposerId|
                    #![trigger post.proposers[g]]
                    pre.proposers.contains_key(g) && g != pid ==> post.proposers[g] == pre.proposers[g]
                &&& post.acceptor_messages == apply_proposer_effects(pre.acceptor_messages, o.1)
                &&& post.proposals == if !pre.proposers[pid].sent_proposal && p.sent_proposal {
                    pre.proposals.insert(p.current_ballot, p.current_value)
                } else {
                    pre.proposals
                }
                &&& post.proposal_quorums == if !pre.proposers[pid].sent_proposal && p.sent_proposal {
                    pre.proposal_quorums.insert(p.current_ballot, p.received_promises)
                } else {
                    pre.proposal_quorums
                }
                &&& post.proposal_heard == if !pre.proposers[pid].sent_proposal && p.sent_proposal {
                    pre.proposal_heard.insert(p.current_ballot, p.highest_heard_ballot)
                } else {
                    pre.proposal_heard
                }
            }
            &&& post.acceptors == pre.acceptors
            &&& post.proposer_messages == pre.proposer_messages
        }
        EnvironmentEvent::DeliverToAcceptor(aid, msg) => {
            &&& pre.acceptors.contains_key(aid)
            &&& pre.acceptor_messages.contains((aid, msg))
            &&& post.acceptors.dom() == pre.acceptors.dom()
            &&& {
                let o = Acceptor::receive(pre.acceptors[aid], msg);
                let a = o.0;
                &&& post.acceptors[aid] == a
                &&& post.acceptors[aid].id == pre.acceptors[aid].id
                &&& forall|g: AcceptorId|
                    #![trigger post.acceptors[g]]
                    pre.acceptors.contains_key(g) && g != aid ==> post.acceptors[g] == pre.acceptors[g]
                &&& post.proposer_messages == apply_acceptor_effects_to_proposer(pre.proposer_messages, o.1)
            }
            &&& post.proposers == pre.proposers
            &&& post.proposals == pre.proposals
            &&& post.proposal_quorums == pre.proposal_quorums
            &&& post.proposal_heard == pre.proposal_heard
            &&& post.acceptor_messages == pre.acceptor_messages
        }
    }
}

impl ClusterSpec for PaxosCluster {
    type Id = u32;
    type Message = Message;
    type Effect = Effect;
    type State = ClusterState;
    type Topology = Topology;
    type Action = EnvironmentEvent;

    open spec fn init(s: Self::State) -> bool {
        init(s)
    }

    open spec fn topology_wf(s: Self::State, topology: Self::Topology) -> bool {
        topology_wf(s, topology)
    }

    open spec fn next_by(pre: Self::State, post: Self::State, action: Self::Action) -> bool {
        next_by(pre, post, action)
    }
}

}
