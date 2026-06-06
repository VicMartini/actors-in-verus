use vstd::prelude::*;

verus! {

use crate::{HostId, VotePreference};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoordinatorMessage {
    Start,
    VoteYes(HostId),
    VoteNo(HostId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ParticipantMessage {
    Prepare,
    Commit,
    Abort,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Message {
    Coordinator(CoordinatorMessage),
    Participant(ParticipantMessage),
}

pub type Effect = (HostId, Message);

pub struct Effects;

impl Effects {
    pub open spec fn none() -> Seq<Effect> {
        Seq::<Effect>::empty()
    }

    pub open spec fn send_to_coordinator(dst: HostId, msg: CoordinatorMessage) -> Seq<Effect> {
        seq![(dst, Message::Coordinator(msg))]
    }

    pub open spec fn send_to_participant(dst: HostId, msg: ParticipantMessage) -> Seq<Effect> {
        seq![(dst, Message::Participant(msg))]
    }

    pub open spec fn broadcast(participants: Seq<HostId>, msg: ParticipantMessage) -> Seq<Effect> {
        participants.map_values(|h: HostId| (h, Message::Participant(msg)))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CoordinatorPhase {
    Init,
    Waiting,
    Commit,
    Abort,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ParticipantPhase {
    Init,
    Prepared,
    VotedNo,
    Committed,
    Aborted,
}

pub open spec fn all_votes_yes(votes: Map<HostId, Option<VotePreference>>) -> bool {
    forall|h: HostId| #![auto] votes.dom().contains(h) ==> votes[h] == Some(VotePreference::Yes)
}

pub open spec fn some_vote_no(votes: Map<HostId, Option<VotePreference>>) -> bool {
    exists|h: HostId| #![auto] votes.dom().contains(h) && votes[h] == Some(VotePreference::No)
}

pub open spec fn vote_yes_msg(id: HostId) -> CoordinatorMessage {
    CoordinatorMessage::VoteYes(id)
}

pub open spec fn vote_no_msg(id: HostId) -> CoordinatorMessage {
    CoordinatorMessage::VoteNo(id)
}

}
