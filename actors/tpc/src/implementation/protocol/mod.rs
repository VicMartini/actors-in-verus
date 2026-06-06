use crate::spec;
use vstd::prelude::*;

verus! {

use crate::implementation::WireMessage;

pub type HostId = u32;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum VotePreference {
    Yes,
    No,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CoordinatorPhase {
    Init,
    Waiting,
    Commit,
    Abort,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ParticipantPhase {
    Init,
    Prepared,
    VotedNo,
    Committed,
    Aborted,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CoordinatorMessage {
    Start,
    VoteYes(HostId),
    VoteNo(HostId),
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ParticipantMessage {
    Prepare,
    Commit,
    Abort,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum NetworkMessage {
    Coordinator(CoordinatorMessage),
    Participant(ParticipantMessage),
}

impl View for CoordinatorMessage {
    type V = spec::CoordinatorMessage;

    open spec fn view(&self) -> Self::V {
        match self {
            CoordinatorMessage::Start => spec::CoordinatorMessage::Start,
            CoordinatorMessage::VoteYes(h) => spec::CoordinatorMessage::VoteYes(*h),
            CoordinatorMessage::VoteNo(h) => spec::CoordinatorMessage::VoteNo(*h),
        }
    }
}

impl View for ParticipantMessage {
    type V = spec::ParticipantMessage;

    open spec fn view(&self) -> Self::V {
        match self {
            ParticipantMessage::Prepare => spec::ParticipantMessage::Prepare,
            ParticipantMessage::Commit => spec::ParticipantMessage::Commit,
            ParticipantMessage::Abort => spec::ParticipantMessage::Abort,
        }
    }
}

impl View for NetworkMessage {
    type V = spec::Message;

    open spec fn view(&self) -> Self::V {
        match self {
            NetworkMessage::Coordinator(msg) => spec::Message::Coordinator(msg@),
            NetworkMessage::Participant(msg) => spec::Message::Participant(msg@),
        }
    }
}

impl WireMessage for CoordinatorMessage {
    open spec fn to_spec_message(msg: Self::V) -> spec::Message {
        spec::Message::Coordinator(msg)
    }

    fn into_network(self) -> (msg: NetworkMessage)
        ensures
            msg@ == Self::to_spec_message(self@),
    {
        NetworkMessage::Coordinator(self)
    }
}

impl WireMessage for ParticipantMessage {
    open spec fn to_spec_message(msg: Self::V) -> spec::Message {
        spec::Message::Participant(msg)
    }

    fn into_network(self) -> (msg: NetworkMessage)
        ensures
            msg@ == Self::to_spec_message(self@),
    {
        NetworkMessage::Participant(self)
    }
}

}
