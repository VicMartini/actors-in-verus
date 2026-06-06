use vstd::prelude::*;

verus! {

use crate::spec::{
    ActorID, ActorSpec, ClusterSpec, Effect, Effects, Message, Node, NodePhase, SpecConfig,
    apply_packet_effects,
};

impl ActorSpec for Node {
    type Config = SpecConfig;

    type Message = Message;

    type Effect = Effect;

    open spec fn init(config: Self::Config) -> Self {
        Self { id: config.id, phase: NodePhase::Follower, successor: config.successor }
    }

    open spec fn receive(pre: Self, message: Self::Message) -> (Self, Seq<Effect>) {
        if pre.phase == NodePhase::Leader {
            (pre, Effects::none())
        } else {
            match message {
                Message::StartElection => {
                    let msg = Message::Candidate(pre.id);
                    (pre, Effects::send(pre.successor, msg))
                },
                Message::Candidate(x) => {
                    if x < pre.id {
                        (pre, Effects::none())
                    } else if x > pre.id {
                        let msg = Message::Candidate(x);
                        (pre, Effects::send(pre.successor, msg))
                    } else {
                        (Self { phase: NodePhase::Leader, ..pre }, Effects::none())
                    }
                },
            }
        }
    }
}



pub ghost struct Topology {
    pub ring: Seq<ActorID>,
}

pub ghost enum Step {
    StartElection(ActorID),
    Invoke(ActorID, Message),
}


pub open spec fn next_index(topology: Topology, i: int) -> int
    recommends
        0 < topology.ring.len(),
        0 <= i < topology.ring.len(),
{
    if i + 1 < topology.ring.len() {
        i + 1
    } else {
        0
    }
}

pub open spec fn next_hop(topology: Topology, h: ActorID) -> ActorID
    recommends
        0 < topology.ring.len(),
        topology.ring.contains(h),
{
    topology.ring[next_index(topology, topology.ring.index_of(h))]
}

pub open spec fn between(topology: Topology, start: ActorID, mid: ActorID, end: ActorID) -> bool
    recommends
        0 < topology.ring.len(),
        topology.ring.no_duplicates(),
        topology.ring.contains(start),
        topology.ring.contains(mid),
        topology.ring.contains(end),
{
    let start_i = topology.ring.index_of(start);
    let mid_i = topology.ring.index_of(mid);
    let end_i = topology.ring.index_of(end);
    if start_i < end_i {
        start_i < mid_i && mid_i < end_i
    } else {
        mid_i < end_i || start_i < mid_i
    }
}


pub open spec fn ids_match_refs(s: RingState) -> bool {
    forall|h: ActorID| #![trigger s.nodes[h]] s.nodes.contains_key(h) ==> s.nodes[h].id == h
}

pub open spec fn candidate_valid(s: RingState) -> bool {
    forall|dst: ActorID, src: ActorID|
        #![trigger s.network.contains((dst, Message::Candidate(src)))]
        s.network.contains((dst, Message::Candidate(src))) ==> s.nodes.contains_key(dst)
            && s.nodes.contains_key(src)
}

pub open spec fn apply_effects(network: Set<(ActorID, Message)>, effs: Seq<Effect>) -> Set<
    (ActorID, Message),
> {
    apply_packet_effects(network, effs)
}

pub open spec fn init(s: RingState) -> bool {
    &&& s.network == Set::<(ActorID, Message)>::empty()
    &&& forall|dst: ActorID|
        #![trigger s.nodes[dst]]
        s.nodes.contains_key(dst) ==> s.nodes[dst] == Node::init(
            SpecConfig { id: dst, successor: s.nodes[dst].successor },
        )
}

pub open spec fn next(pre: RingState, post: RingState) -> bool {
    <RingState as ClusterSpec>::next(pre, post)
}

pub open spec fn ids_unchanged(pre: RingState, post: RingState) -> bool {
    forall|h: ActorID|
        #![trigger post.nodes[h]]
        pre.nodes.contains_key(h) && post.nodes.contains_key(h) ==> pre.nodes[h].id
            == post.nodes[h].id
}

pub open spec fn successors_unchanged(pre: RingState, post: RingState) -> bool {
    forall|h: ActorID|
        #![trigger post.nodes[h]]
        pre.nodes.contains_key(h) && post.nodes.contains_key(h) ==> pre.nodes[h].successor
            == post.nodes[h].successor
}

pub open spec fn update_actor(
    pre: RingState,
    post: RingState,
    dst: ActorID,
    node_post: Node,
) -> bool {
    &&& pre.nodes.contains_key(dst)
    &&& post.nodes.dom() == pre.nodes.dom()
    &&& post.nodes[dst] == node_post
    &&& forall|h: ActorID|
        #![trigger post.nodes[h]]
        pre.nodes.contains_key(h) && h != dst ==> post.nodes[h] == pre.nodes[h]
}


pub ghost struct RingState {
    pub nodes: Map<ActorID, Node>,
    pub network: Set<(ActorID, Message)>,
}

impl ClusterSpec for RingState {
    type Id = ActorID;
    type Message = Message;
    type Effect = Effect;
    type State = Self;
    type Topology = Topology;
    type Action = Step;

    open spec fn init(s: Self::State) -> bool {
        &&& s.network == Set::<(ActorID, Message)>::empty()
        &&& forall|dst: ActorID|
            #![trigger s.nodes[dst]]
            s.nodes.contains_key(dst) ==> s.nodes[dst] == Node::init(
                SpecConfig { id: dst, successor: s.nodes[dst].successor },
            )
    }

    open spec fn topology_wf(s: Self::State, topology: Self::Topology) -> bool {
        &&& 0 < topology.ring.len()
        &&& topology.ring.no_duplicates()
        &&& forall|i: int| #![auto] 0 <= i < topology.ring.len() ==> s.nodes.contains_key(topology.ring[i])
        &&& forall|h: ActorID| #![auto] s.nodes.contains_key(h) ==> topology.ring.contains(h)
        &&& forall|i: int|
            #![auto]
            0 <= i < topology.ring.len() ==> s.nodes[topology.ring[i]].successor == next_hop(
                topology,
                topology.ring[i],
            )
    }

    open spec fn next_by(pre: Self::State, post: Self::State, action: Self::Action) -> bool {
        match action {
            Step::StartElection(id) => {
                &&& pre.nodes.contains_key(id)
                &&& pre.nodes == post.nodes
                &&& post.network == pre.network.insert((id, Message::StartElection))
            },
            Step::Invoke(dst, msg) => {
                let (node_post, effs) = Node::receive(pre.nodes[dst], msg);
                &&& pre.network.contains((dst, msg))
                &&& update_actor(pre, post, dst, node_post)
                &&& ids_unchanged(pre, post)
                &&& successors_unchanged(pre, post)
                &&& post.network == apply_effects(pre.network, effs)
            },
        }
    }
}

} // verus!
