use vstd::prelude::*;

verus! {

use crate::{AcceptorId, Ballot, ProposerId, Value};

#[allow(unused_imports)]
use super::{AcceptorMsg, ActorSpec, Effect, Message, Promises, ProposerMsg, ValBal};

pub struct ProposerConfig {
    pub id: ProposerId,
    pub f: nat,
    pub acceptors: Seq<AcceptorId>,
    pub preferred_value: Value,
}

pub struct Proposer {
    pub id: ProposerId,
    pub f: nat,
    pub acceptors: Seq<AcceptorId>,
    pub preferred_value: Value,
    pub started: bool,
    pub sent_proposal: bool,
    pub current_ballot: Ballot,
    pub next_ballot: Ballot,
    pub received_promises: Set<AcceptorId>,
    pub current_value: Value,
    pub highest_heard_ballot: Option<Ballot>,
}

impl Proposer {
    pub open spec fn promise_state(self) -> Promises {
        Promises {
            received_promises: self.received_promises,
            current_value: self.current_value,
            highest_heard_ballot: self.highest_heard_ballot,
        }
    }
}

pub proof fn lemma_promise_state_has_quorum(p: Proposer)
    ensures
        p.promise_state().has_quorum(p.f) == has_quorum(p.f, p.received_promises),
{
}

pub proof fn lemma_promise_state_received_promise(p: Proposer, a: AcceptorId)
    ensures
        p.promise_state().received_promises.contains(a) == p.received_promises.contains(a),
{
}

pub proof fn lemma_promise_state_current_value(p: Proposer)
    ensures
        p.promise_state().current_value == p.current_value,
{
}

pub proof fn lemma_promise_state_heard_ballot(p: Proposer, b: Ballot)
    ensures
        (p.promise_state().highest_heard_ballot == Some(b)) == (p.highest_heard_ballot == Some(b)),
{
}

pub open spec fn has_quorum(f: nat, s: Set<AcceptorId>) -> bool {
    f + 1 <= s.len()
}

pub open spec fn proposer_state(o: (Proposer, Seq<Effect>)) -> Proposer {
    o.0
}

pub open spec fn proposer_effects(o: (Proposer, Seq<Effect>)) -> Seq<Effect> {
    o.1
}

pub open spec fn ballot_first(proposer: ProposerId) -> Ballot {
    Ballot { proposer, round: 0 }
}

pub open spec fn ballot_next(ballot: Ballot) -> Ballot {
    Ballot { proposer: ballot.proposer, round: (ballot.round + 1) as u32 }
}

pub open spec fn broadcast_prepare(ids: Seq<AcceptorId>, from: ProposerId, bal: Ballot) -> Seq<Effect> {
    ids.map_values(|a: AcceptorId| (a, Message::Acceptor(AcceptorMsg::Prepare(from, bal))))
}

pub open spec fn broadcast_propose(ids: Seq<AcceptorId>, bal: Ballot, v: Value) -> Seq<Effect> {
    ids.map_values(|a: AcceptorId| (a, Message::Acceptor(AcceptorMsg::Propose(bal, v))))
}

impl ActorSpec for Proposer {
    type Config = ProposerConfig;
    type Message = ProposerMsg;
    type Effect = Effect;

    open spec fn init(config: Self::Config) -> Self {
        Self {
            id: config.id,
            f: config.f,
            acceptors: config.acceptors,
            preferred_value: config.preferred_value,
            started: false,
            sent_proposal: false,
            current_ballot: ballot_first(config.id),
            next_ballot: ballot_first(config.id),
            received_promises: Set::<AcceptorId>::empty(),
            current_value: config.preferred_value,
            highest_heard_ballot: None,
        }
    }

    open spec fn receive(pre: Self, message: Self::Message) -> (Self, Seq<Effect>) {
        match message {
            ProposerMsg::ClientRequest(v) => {
                if (pre.started && !pre.sent_proposal) || pre.next_ballot.round >= u32::MAX {
                    (pre, Seq::<Effect>::empty())
                } else {
                    let bal = pre.next_ballot;
                    let promises = Promises {
                        received_promises: Set::<AcceptorId>::empty(),
                        current_value: v,
                        highest_heard_ballot: None,
                    };
                    (
                        Proposer {
                            started: true,
                            sent_proposal: false,
                            current_ballot: bal,
                            next_ballot: ballot_next(bal),
                            received_promises: promises.received_promises,
                            current_value: promises.current_value,
                            highest_heard_ballot: promises.highest_heard_ballot,
                            ..pre
                        },
                        broadcast_prepare(pre.acceptors, pre.id, bal),
                    )
                }
            }
            ProposerMsg::Promise(bal, acc, vb_opt) => {
                if pre.started && !pre.sent_proposal && bal == pre.current_ballot && !pre.received_promises.contains(acc) {
                    let received_promises = pre.received_promises.insert(acc);
                    let heard_newer = match (pre.highest_heard_ballot, vb_opt) {
                        (Some(old), Some(vb)) => super::ballot_le(old, vb.b),
                        (None, Some(vb)) => true,
                        (_, None) => false,
                    };
                    let current_value = match vb_opt {
                        Some(vb) => if heard_newer { vb.v } else { pre.current_value },
                        None => pre.current_value,
                    };
                    let highest_heard_ballot = match vb_opt {
                        Some(vb) => if heard_newer { Some(vb.b) } else { pre.highest_heard_ballot },
                        None => pre.highest_heard_ballot,
                    };
                    let post = Proposer {
                        received_promises,
                        current_value,
                        highest_heard_ballot,
                        sent_proposal: has_quorum(pre.f, received_promises),
                        ..pre
                    };
                    if has_quorum(pre.f, received_promises) {
                        (post, broadcast_propose(pre.acceptors, pre.current_ballot, current_value))
                    } else {
                        (post, Seq::<Effect>::empty())
                    }
                } else {
                    (pre, Seq::<Effect>::empty())
                }
            }
        }
    }
}

}
