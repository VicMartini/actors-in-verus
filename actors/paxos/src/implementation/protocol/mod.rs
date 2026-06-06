use crate::spec;
use vstd::prelude::*;

verus! {

use crate::implementation::WireMessage;

pub type ProposerId = u32;
pub type AcceptorId = u32;
pub type Value = u32;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Ballot {
    pub proposer: ProposerId,
    pub round: u32,
}

impl Ballot {
    pub fn first(proposer: ProposerId) -> (ballot: Self)
        ensures
            ballot == spec::ballot_first(proposer),
    {
        Self { proposer, round: 0 }
    }

    pub fn next(self) -> (ballot: Self)
        requires
            self.round < u32::MAX,
        ensures
            ballot == spec::ballot_next(self),
    {
        Self { proposer: self.proposer, round: self.round + 1 }
    }

    pub fn eq(self, other: Self) -> (result: bool)
        ensures
            result == (self == other),
    {
        self.proposer == other.proposer && self.round == other.round
    }

    pub fn lt(self, other: Self) -> (result: bool)
        ensures
            result == spec::ballot_lt(self, other),
    {
        self.round < other.round || self.round == other.round && self.proposer < other.proposer
    }

    pub fn le(self, other: Self) -> (result: bool)
        ensures
            result == spec::ballot_le(self, other),
    {
        self.eq(other) || self.lt(other)
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ValBal {
    pub v: Value,
    pub b: Ballot,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ProposerMsg {
    ClientRequest(Value),
    Promise(Ballot, AcceptorId, Option<ValBal>),
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum AcceptorMsg {
    Prepare(ProposerId, Ballot),
    Propose(Ballot, Value),
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum NetworkMessage {
    Proposer(ProposerMsg),
    Acceptor(AcceptorMsg),
}

impl View for ValBal {
    type V = spec::ValBal;

    open spec fn view(&self) -> Self::V {
        spec::ValBal { v: self.v, b: self.b }
    }
}

impl View for ProposerMsg {
    type V = spec::ProposerMsg;

    open spec fn view(&self) -> Self::V {
        match self {
            ProposerMsg::ClientRequest(v) => spec::ProposerMsg::ClientRequest(*v),
            ProposerMsg::Promise(bal, acc, vb_opt) => {
                spec::ProposerMsg::Promise(
                    *bal,
                    *acc,
                    match vb_opt {
                        Some(vb) => Some(vb@),
                        None => None,
                    },
                )
            }
        }
    }
}

impl View for AcceptorMsg {
    type V = spec::AcceptorMsg;

    open spec fn view(&self) -> Self::V {
        match self {
            AcceptorMsg::Prepare(from, bal) => spec::AcceptorMsg::Prepare(*from, *bal),
            AcceptorMsg::Propose(bal, val) => spec::AcceptorMsg::Propose(*bal, *val),
        }
    }
}

impl View for NetworkMessage {
    type V = spec::Message;

    open spec fn view(&self) -> Self::V {
        match self {
            NetworkMessage::Proposer(msg) => spec::Message::Proposer(msg@),
            NetworkMessage::Acceptor(msg) => spec::Message::Acceptor(msg@),
        }
    }
}

impl WireMessage for ProposerMsg {
    open spec fn to_spec_message(msg: Self::V) -> spec::Message {
        spec::Message::Proposer(msg)
    }

    fn into_network(self) -> (msg: NetworkMessage)
        ensures
            msg@ == Self::to_spec_message(self@),
    {
        NetworkMessage::Proposer(self)
    }
}

impl WireMessage for AcceptorMsg {
    open spec fn to_spec_message(msg: Self::V) -> spec::Message {
        spec::Message::Acceptor(msg)
    }

    fn into_network(self) -> (msg: NetworkMessage)
        ensures
            msg@ == Self::to_spec_message(self@),
    {
        NetworkMessage::Acceptor(self)
    }
}

}
