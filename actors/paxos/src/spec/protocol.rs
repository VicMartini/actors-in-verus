use vstd::prelude::*;

verus! {

use crate::{AcceptorId, Ballot, ProposerId, Value};

pub open spec fn ballot_lt(a: Ballot, b: Ballot) -> bool {
    a.round < b.round || a.round == b.round && a.proposer < b.proposer
}

pub open spec fn ballot_le(a: Ballot, b: Ballot) -> bool {
    a == b || ballot_lt(a, b)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ValBal {
    pub v: Value,
    pub b: Ballot,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProposerMsg {
    ClientRequest(Value),
    Promise(Ballot, AcceptorId, Option<ValBal>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AcceptorMsg {
    Prepare(ProposerId, Ballot),
    Propose(Ballot, Value),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Message {
    Proposer(ProposerMsg),
    Acceptor(AcceptorMsg),
}

pub type Effect = (u32, Message);

}
