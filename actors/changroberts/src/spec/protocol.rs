use vstd::prelude::*;

verus! {

pub type ActorID = int;
pub type Packet<Id, Msg> = (Id, Msg);

pub ghost enum Message {
    Candidate(ActorID),
    StartElection,
}

pub type Effect = Packet<ActorID, Message>;

pub struct Effects;

impl Effects {
    pub open spec fn none() -> Seq<Effect> {
        Seq::<Effect>::empty()
    }

    pub open spec fn send(dst: ActorID, msg: Message) -> Seq<Effect> {
        seq![(dst, msg)]
    }

    pub open spec fn messages(effs: Seq<Effect>) -> Seq<(ActorID, Message)> {
        effs
    }
}

pub open spec fn effect_messages<Id, Msg>(effs: Seq<Packet<Id, Msg>>) -> Set<Packet<Id, Msg>> {
    effs.to_set()
}

pub open spec fn apply_packet_effects<Id, Msg>(
    network: Set<Packet<Id, Msg>>,
    effs: Seq<Packet<Id, Msg>>,
) -> Set<Packet<Id, Msg>> {
    network.union(effect_messages(effs))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NodePhase {
    Follower,
    Leader,
}

pub struct SpecConfig {
    pub id: ActorID,
    pub successor: ActorID,
}

pub struct Node {
    pub id: ActorID,
    pub phase: NodePhase,
    pub successor: ActorID,
}

}
