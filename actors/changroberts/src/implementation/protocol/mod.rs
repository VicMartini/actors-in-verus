use vstd::prelude::*;

verus! {

use crate::implementation::{ActorID, WireMessage};
use crate::spec;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum NodePhase {
    Follower,
    Leader,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Message {
    StartElection,
    Candidate(ActorID),
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum NetworkMessage {
    Node(Message),
}

impl View for Message {
    type V = spec::Message;

    open spec fn view(&self) -> spec::Message {
        match self {
            Message::StartElection => spec::Message::StartElection,
            Message::Candidate(id) => spec::Message::Candidate(*id as int),
        }
    }
}

impl View for NetworkMessage {
    type V = spec::Message;

    open spec fn view(&self) -> Self::V {
        match self {
            NetworkMessage::Node(msg) => msg@,
        }
    }
}

impl WireMessage for Message {
    open spec fn to_spec_message(msg: Self::V) -> spec::Message {
        msg
    }

    fn into_network(self) -> (msg: NetworkMessage)
        ensures
            msg@ == Self::to_spec_message(self@),
    {
        NetworkMessage::Node(self)
    }
}

impl View for NodePhase {
    type V = spec::NodePhase;

    closed spec fn view(&self) -> spec::NodePhase {
        match self {
            NodePhase::Follower => spec::NodePhase::Follower,
            NodePhase::Leader => spec::NodePhase::Leader,
        }
    }
}

}
