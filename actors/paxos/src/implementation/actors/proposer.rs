use crate::spec;
use vstd::prelude::*;

verus! {

use crate::implementation::{
    AcceptorId, AcceptorMsg, Actor, ActorRefs, Ballot, Context, Promises, ProposerId, ProposerMsg,
    Value,
};

pub struct ProposerConfig {
    pub id: ProposerId,
    pub f: usize,
    pub acceptors: Vec<AcceptorId>,
    pub preferred_value: Value,
}

pub struct Proposer {
    pub id: ProposerId,
    pub f: usize,
    pub acceptors: ActorRefs<AcceptorMsg>,
    pub preferred_value: Value,
    pub started: bool,
    pub sent_proposal: bool,
    pub current_ballot: Ballot,
    pub next_ballot: Ballot,
    pub promises: Promises,
}

impl View for ProposerConfig {
    type V = spec::ProposerConfig;

    open spec fn view(&self) -> Self::V {
        spec::ProposerConfig {
            id: self.id,
            f: self.f as nat,
            acceptors: self.acceptors@,
            preferred_value: self.preferred_value,
        }
    }
}

impl View for Proposer {
    type V = spec::Proposer;

    open spec fn view(&self) -> Self::V {
        spec::Proposer {
            id: self.id,
            f: self.f as nat,
            acceptors: self.acceptors@,
            preferred_value: self.preferred_value,
            started: self.started,
            sent_proposal: self.sent_proposal,
            current_ballot: self.current_ballot,
            next_ballot: self.next_ballot,
            received_promises: self.promises@.received_promises,
            current_value: self.promises@.current_value,
            highest_heard_ballot: self.promises@.highest_heard_ballot,
        }
    }
}

impl Proposer {
    pub fn id(&self) -> ProposerId {
        self.id
    }

    pub fn started(&self) -> bool {
        self.started
    }

    pub fn sent_proposal(&self) -> bool {
        self.sent_proposal
    }

    pub fn preferred_value(&self) -> Value {
        self.preferred_value
    }

    pub fn current_value(&self) -> (value: Value)
        ensures
            value == self@.current_value,
    {
        self.promises.proposal_value()
    }

    pub fn promise_count(&self) -> (len: usize)
        ensures
            len == self@.received_promises.len(),
    {
        self.promises.len()
    }

    pub fn highest_heard_ballot(&self) -> (ballot: Option<Ballot>)
        ensures
            ballot == self@.highest_heard_ballot,
    {
        self.promises.highest_heard_ballot()
    }

    fn has_quorum(&self) -> (result: bool)
        ensures
            result == self.promises@.has_quorum(self.f as nat),
    {
        self.promises.has_quorum(self.f)
    }
}

impl Actor for Proposer {
    type Config = ProposerConfig;
    type Message = ProposerMsg;

    fn new(config: Self::Config) -> Self {
        Self {
            id: config.id,
            f: config.f,
            acceptors: ActorRefs::new(config.acceptors),
            preferred_value: config.preferred_value,
            started: false,
            sent_proposal: false,
            current_ballot: Ballot::first(config.id),
            next_ballot: Ballot::first(config.id),
            promises: Promises::new(config.preferred_value),
        }
    }

    fn receive(&mut self, message: Self::Message, ctx: &mut Context) {
        match message {
            ProposerMsg::ClientRequest(v) => {
                if (!self.started || self.sent_proposal) && self.next_ballot.round < u32::MAX {
                    let bal = self.next_ballot;
                    self.started = true;
                    self.sent_proposal = false;
                    self.current_ballot = bal;
                    self.next_ballot = bal.next();
                    self.promises = Promises::new(v);
                    self.promises.set_current_value(v);
                    ctx.broadcast(&self.acceptors, AcceptorMsg::Prepare(self.id, bal));
                }
            }
            ProposerMsg::Promise(bal, acc, vb_opt) => {
                if self.started && !self.sent_proposal && bal.eq(self.current_ballot) && self.promises.can_record(acc) {
                    self.promises.record(acc, vb_opt);
                    let reached_quorum = self.has_quorum();
                    self.sent_proposal = reached_quorum;
                    if reached_quorum {
                        ctx.broadcast(
                            &self.acceptors,
                            AcceptorMsg::Propose(self.current_ballot, self.promises.proposal_value()),
                        );
                    }
                }
            }
        }
    }
}

}
