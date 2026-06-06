use vstd::prelude::*;

verus! {

use crate::{HostId, VotePreference};

use super::{
    ActorSpec, ClusterSpec, Coordinator, CoordinatorMessage, CoordinatorPhase, Effect, Message,
    Participant, ParticipantMessage, ParticipantPhase,
};

pub ghost struct ClusterState {
    pub coordinator: Coordinator,
    pub participants: Map<HostId, Participant>,
    pub network: Set<(HostId, Message)>,
}

pub ghost struct Topology {
    pub coordinator: HostId,
    pub participants: Seq<HostId>,
}

pub ghost enum EnvironmentEvent {
    Start,
    InvokeCoordinator(CoordinatorMessage),
    InvokeParticipant(HostId, ParticipantMessage),
}

pub struct TpcCluster;

pub open spec fn effect_messages(effs: Seq<Effect>) -> Set<(HostId, Message)> {
    Set::new(|pair: (HostId, Message)| exists|i: int|
        0 <= i < effs.len() && effs[i] == pair)
}

pub open spec fn apply_effects(network: Set<(HostId, Message)>, effs: Seq<Effect>) -> Set<(HostId, Message)> {
    network.union(effect_messages(effs))
}

pub open spec fn topology_wf(s: ClusterState, topo: Topology) -> bool {
    &&& topo.coordinator == s.coordinator.id
    &&& topo.participants.no_duplicates()
    &&& s.coordinator.participants == topo.participants
    &&& s.coordinator.wf()
    &&& forall|h: HostId|
        #![auto]
        s.participants.contains_key(h) ==> topo.participants.contains(h)
    &&& forall|i: int|
        #![auto]
        0 <= i < topo.participants.len() ==> s.participants.contains_key(topo.participants[i])
    &&& forall|h: HostId|
        #![trigger s.participants[h]]
        s.participants.contains_key(h) ==> {
            &&& s.participants[h].id == h
            &&& s.participants[h].coordinator == topo.coordinator
        }
}

pub open spec fn system_init(s: ClusterState) -> bool {
    &&& s.network == Set::<(HostId, Message)>::empty()
    &&& s.coordinator.phase == CoordinatorPhase::Init
    &&& s.coordinator.vote_state().all_pending()
    &&& forall|h: HostId|
        #![trigger s.participants[h]]
        s.participants.contains_key(h) ==> {
            &&& s.participants[h].id == h
            &&& s.participants[h].phase == ParticipantPhase::Init
        }
}

pub open spec fn next_by(pre: ClusterState, post: ClusterState, e: EnvironmentEvent) -> bool {
    match e {
        EnvironmentEvent::Start => {
            &&& post.coordinator == pre.coordinator
            &&& post.participants == pre.participants
            &&& post.network == pre.network.insert((pre.coordinator.id, Message::Coordinator(CoordinatorMessage::Start)))
        }
        EnvironmentEvent::InvokeCoordinator(msg) => {
            &&& pre.network.contains((pre.coordinator.id, Message::Coordinator(msg)))
            &&& {
                let o = Coordinator::receive(pre.coordinator, msg);
                &&& post.coordinator == o.0
                &&& post.coordinator.id == pre.coordinator.id
                &&& post.coordinator.participants == pre.coordinator.participants
                &&& post.coordinator.votes.dom() == pre.coordinator.votes.dom()
                &&& (pre.coordinator.phase == CoordinatorPhase::Commit ==> post.coordinator == pre.coordinator)
                &&& (pre.coordinator.phase == CoordinatorPhase::Abort ==> post.coordinator == pre.coordinator)
                &&& post.network == apply_effects(pre.network, o.1)
            }
            &&& post.participants == pre.participants
        }
        EnvironmentEvent::InvokeParticipant(h, msg) => {
            &&& pre.participants.contains_key(h)
            &&& pre.network.contains((h, Message::Participant(msg)))
            &&& post.participants.dom() == pre.participants.dom()
            &&& {
                let o = Participant::receive(pre.participants[h], msg);
                &&& post.participants[h] == o.0
                &&& forall|g: HostId|
                    #![trigger post.participants[g]]
                    pre.participants.contains_key(g) && g != h ==> post.participants[g] == pre.participants[g]
                &&& forall|g: HostId|
                    #![trigger post.participants[g]]
                    pre.participants.contains_key(g) ==> {
                        &&& post.participants[g].id == pre.participants[g].id
                        &&& post.participants[g].coordinator == pre.participants[g].coordinator
                        &&& post.participants[g].preference == pre.participants[g].preference
                    }
                &&& post.network == apply_effects(pre.network, o.1)
            }
            &&& post.coordinator == pre.coordinator
        }
    }
}

impl ClusterSpec for TpcCluster {
    type Id = HostId;
    type Message = Message;
    type Effect = Effect;
    type State = ClusterState;
    type Topology = Topology;
    type Action = EnvironmentEvent;

    open spec fn init(s: Self::State) -> bool {
        system_init(s)
    }

    open spec fn topology_wf(s: Self::State, topology: Self::Topology) -> bool {
        topology_wf(s, topology)
    }

    open spec fn next_by(pre: Self::State, post: Self::State, action: Self::Action) -> bool {
        next_by(pre, post, action)
    }
}

}
