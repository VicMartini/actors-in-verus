use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::spec::*;
type Cluster = RingState;

proof fn between_next_empty(topology: Topology, start: ActorID, mid: ActorID)
    requires
        0 < topology.ring.len(),
        topology.ring.no_duplicates(),
        topology.ring.contains(start),
        topology.ring.contains(mid),
    ensures
        !between(topology, start, mid, next_hop(topology, start)),
{
}

proof fn between_step_split(topology: Topology, src: ActorID, mid: ActorID, dst: ActorID)
    requires
        0 < topology.ring.len(),
        topology.ring.no_duplicates(),
        topology.ring.contains(src),
        topology.ring.contains(mid),
        topology.ring.contains(dst),
        src != dst,
    ensures
        between(topology, src, mid, next_hop(topology, dst)) ==> mid == dst || between(topology, src, mid, dst),
{
}

proof fn between_self_other(topology: Topology, start: ActorID, mid: ActorID)
    requires
        0 < topology.ring.len(),
        topology.ring.no_duplicates(),
        topology.ring.contains(start),
        topology.ring.contains(mid),
        start != mid,
    ensures
        between(topology, start, mid, start),
{
}

proof fn candidate_valid_inductive(pre: RingState, post: RingState, step: Step, topology: Topology)
    requires
        <Cluster as ClusterSpec>::topology_wf(pre, topology),
        ids_match_refs(pre),
        candidate_valid(pre),
        <Cluster as ClusterSpec>::next_by(pre, post, step),
    ensures
        candidate_valid(post),
{
    assert forall|dst: ActorID, src: ActorID|
        #![trigger post.network.contains((dst, Message::Candidate(src)))]
        post.network.contains((dst, Message::Candidate(src))) implies
            post.nodes.contains_key(dst) && post.nodes.contains_key(src) by {
        if !pre.network.contains((dst, Message::Candidate(src))) {
            if let Step::Invoke(actor, _) = step {
                assert(topology.ring.contains(actor));
                assert(pre.nodes[actor].successor == next_hop(topology, actor));
                assert(dst == pre.nodes[actor].successor);
            }
        }
    }
}

pub open spec fn candidate_dominates(s: RingState, topology: Topology) -> bool {
    forall|src: ActorID, dst: ActorID, mid: ActorID|
        #![trigger s.network.contains((dst, Message::Candidate(src))), s.nodes[mid]]
        s.network.contains((dst, Message::Candidate(src)))
            && s.nodes.contains_key(src)
            && s.nodes.contains_key(dst)
            && s.nodes.contains_key(mid)
            && between(topology, src, mid, dst)
        ==> s.nodes[mid].id < src
}

pub open spec fn leader_max(s: RingState) -> bool {
    forall|leader: ActorID, h: ActorID|
        #![trigger s.nodes[leader], s.nodes[h]]
        s.nodes.contains_key(leader)
            && s.nodes.contains_key(h)
            && leader != h
            && s.nodes[leader].phase == NodePhase::Leader
        ==> s.nodes[h].id < s.nodes[leader].id
}

pub open spec fn safety(s: RingState) -> bool {
    forall|a: ActorID, b: ActorID|
        #![trigger s.nodes[a], s.nodes[b]]
        s.nodes.contains_key(a)
            && s.nodes.contains_key(b)
            && s.nodes[a].phase == NodePhase::Leader
            && s.nodes[b].phase == NodePhase::Leader
        ==> a == b
}

pub open spec fn inv(s: RingState, topology: Topology) -> bool {
    &&& <Cluster as ClusterSpec>::topology_wf(s, topology)
    &&& ids_match_refs(s)
    &&& candidate_valid(s)
    &&& candidate_dominates(s, topology)
    &&& leader_max(s)
}

proof fn init_implies_inv(s: RingState, topology: Topology)
    requires
        <Cluster as ClusterSpec>::init(s),
        <Cluster as ClusterSpec>::topology_wf(s, topology),
    ensures
        inv(s, topology),
{
}

proof fn inv_implies_safety(s: RingState, topology: Topology)
    requires
        inv(s, topology),
    ensures
        safety(s),
{
}

proof fn inv_inductive(pre: RingState, post: RingState, step: Step, topology: Topology)
    requires
        inv(pre, topology),
        <Cluster as ClusterSpec>::next_by(pre, post, step),
    ensures
        inv(post, topology),
{
    candidate_valid_inductive(pre, post, step, topology);
    assert(candidate_dominates(post, topology)) by {
        assert forall|src: ActorID, dst: ActorID, mid: ActorID|
            #![trigger post.network.contains((dst, Message::Candidate(src))), post.nodes[mid]]
            post.network.contains((dst, Message::Candidate(src)))
                && post.nodes.contains_key(src)
                && post.nodes.contains_key(dst)
                && post.nodes.contains_key(mid)
                && between(topology, src, mid, dst)
            implies post.nodes[mid].id < src by {
            if !pre.network.contains((dst, Message::Candidate(src))) {
                if let Step::Invoke(actor, msg) = step {
                    match msg {
                        Message::StartElection => {
                            between_next_empty(topology, actor, mid);
                            assert(topology.ring.contains(actor));
                            assert(pre.nodes[actor].successor == next_hop(topology, actor));
                            assert(dst == next_hop(topology, actor));
                            assert(!between(topology, src, mid, dst));
                            assert(false);
                        }
                        Message::Candidate(_) => {
                            between_step_split(topology, src, mid, actor);
                            assert(topology.ring.contains(actor));
                            assert(pre.nodes[actor].successor == next_hop(topology, actor));
                            assert(between(topology, src, mid, next_hop(topology, actor)));
                            assert(mid == actor || between(topology, src, mid, actor));
                            assert(pre.network.contains((actor, Message::Candidate(src))));
                            if mid == actor {
                                assert(pre.nodes[actor].id < src);
                            } else {
                                assert(pre.nodes[mid].id < src);
                            }
                        }
                    }
                }
            }
        }
    };
    assert(leader_max(post)) by {
        assert forall|leader: ActorID, h: ActorID|
            #![trigger post.nodes[leader], post.nodes[h]]
            post.nodes.contains_key(leader)
                && post.nodes.contains_key(h)
                && leader != h
                && post.nodes[leader].phase == NodePhase::Leader
            implies post.nodes[h].id < post.nodes[leader].id by {
            if let Step::Invoke(dst, Message::Candidate(x)) = step {
                if leader == dst
                    && pre.nodes[dst].phase != NodePhase::Leader
                    && pre.nodes[dst].id == x
                    && h != dst
                {
                    between_self_other(topology, dst, h);
                }
            }
        }
    };
}

}
