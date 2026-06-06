use vstd::prelude::*;

verus! {

use crate::spec::*;
use crate::{HostId, VotePreference};

pub open spec fn vote_yes_msgs_valid(s: ClusterState, topo: Topology) -> bool {
    forall|dst: HostId, src: HostId|
        #![trigger s.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteYes(src))))]
        s.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteYes(src)))) ==> {
            &&& dst == topo.coordinator
            &&& s.participants.contains_key(src)
            &&& s.participants[src].preference == VotePreference::Yes
        }
}

pub open spec fn vote_no_msgs_valid(s: ClusterState, topo: Topology) -> bool {
    forall|dst: HostId, src: HostId|
        #![trigger s.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteNo(src))))]
        s.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteNo(src)))) ==> {
            &&& dst == topo.coordinator
            &&& s.participants.contains_key(src)
            &&& s.participants[src].preference == VotePreference::No
        }
}

pub open spec fn commit_msgs_valid(s: ClusterState) -> bool {
    forall|dst: HostId|
        #![trigger s.network.contains((dst, Message::Participant(ParticipantMessage::Commit)))]
        s.network.contains((dst, Message::Participant(ParticipantMessage::Commit))) ==> {
            &&& s.participants.contains_key(dst)
            &&& s.coordinator.phase == CoordinatorPhase::Commit
        }
}

pub open spec fn abort_msgs_valid(s: ClusterState) -> bool {
    forall|dst: HostId|
        #![trigger s.network.contains((dst, Message::Participant(ParticipantMessage::Abort)))]
        s.network.contains((dst, Message::Participant(ParticipantMessage::Abort))) ==> {
            &&& s.participants.contains_key(dst)
            &&& s.coordinator.phase == CoordinatorPhase::Abort
        }
}

pub open spec fn message_inv(s: ClusterState, topo: Topology) -> bool {
    &&& vote_yes_msgs_valid(s, topo)
    &&& vote_no_msgs_valid(s, topo)
    &&& commit_msgs_valid(s)
    &&& abort_msgs_valid(s)
}

pub open spec fn wf_inv(s: ClusterState, topo: Topology) -> bool {
    topology_wf(s, topo)
}

pub open spec fn votes_match_preferences(s: ClusterState) -> bool {
    forall|h: HostId|
        #![trigger s.coordinator.votes[h], s.participants[h]]
        s.coordinator.votes.dom().contains(h) && s.participants.contains_key(h) ==> {
            &&& s.coordinator.votes[h] == Some(VotePreference::Yes) ==> s.participants[h].preference == VotePreference::Yes
            &&& s.coordinator.votes[h] == Some(VotePreference::No) ==> s.participants[h].preference == VotePreference::No
        }
}

pub open spec fn commit_has_all_yes_votes(s: ClusterState) -> bool {
    s.coordinator.phase == CoordinatorPhase::Commit ==> s.coordinator.vote_state().all_yes()
}

pub open spec fn abort_has_no_vote(s: ClusterState) -> bool {
    s.coordinator.phase == CoordinatorPhase::Abort ==> s.coordinator.vote_state().some_no()
}

pub open spec fn protocol_inv(s: ClusterState) -> bool {
    &&& votes_match_preferences(s)
    &&& commit_has_all_yes_votes(s)
    &&& abort_has_no_vote(s)
}

pub open spec fn participant_decided_commit(p: Participant) -> bool {
    p.phase == ParticipantPhase::Committed
}

pub open spec fn participant_decided_abort(p: Participant) -> bool {
    p.phase == ParticipantPhase::Aborted
}

pub open spec fn all_prefer_yes(s: ClusterState) -> bool {
    forall|h: HostId|
        #![trigger s.participants[h]]
        s.participants.contains_key(h) ==> s.participants[h].preference == VotePreference::Yes
}

pub open spec fn decision_inv(s: ClusterState) -> bool {
    forall|h: HostId|
        #![trigger s.participants[h]]
        s.participants.contains_key(h) ==> {
            &&& participant_decided_commit(s.participants[h]) ==> s.coordinator.phase == CoordinatorPhase::Commit
            &&& participant_decided_abort(s.participants[h]) ==> s.coordinator.phase == CoordinatorPhase::Abort
        }
}

pub open spec fn commit_requires_yes(s: ClusterState) -> bool {
    s.coordinator.phase == CoordinatorPhase::Commit ==> all_prefer_yes(s)
}

pub open spec fn all_yes_excludes_abort(s: ClusterState) -> bool {
    (all_prefer_yes(s) && (s.coordinator.phase == CoordinatorPhase::Commit || s.coordinator.phase == CoordinatorPhase::Abort))
        ==> s.coordinator.phase == CoordinatorPhase::Commit
}

pub open spec fn safety(s: ClusterState) -> bool {
    &&& decision_inv(s)
    &&& commit_requires_yes(s)
    &&& all_yes_excludes_abort(s)
}

pub open spec fn inv(s: ClusterState, topo: Topology) -> bool {
    &&& wf_inv(s, topo)
    &&& message_inv(s, topo)
    &&& protocol_inv(s)
    &&& decision_inv(s)
}

proof fn init_implies_inv(s: ClusterState, topo: Topology)
    requires
        system_init(s),
        topology_wf(s, topo),
    ensures
        inv(s, topo),
{
    assert(votes_match_preferences(s)) by {
        let votes = s.coordinator.vote_state();
        assert(votes.all_pending());
        assert forall|h: HostId|
            #![trigger s.coordinator.votes[h], s.participants[h]]
            s.coordinator.votes.dom().contains(h) && s.participants.contains_key(h) implies {
                &&& s.coordinator.votes[h] == Some(VotePreference::Yes) ==> s.participants[h].preference == VotePreference::Yes
                &&& s.coordinator.votes[h] == Some(VotePreference::No) ==> s.participants[h].preference == VotePreference::No
            } by {
                assert(votes.entries.dom().contains(h));
                crate::spec::votes::lemma_all_pending_implies_none(votes, h);
                assert(s.coordinator.votes[h] == None::<VotePreference>);
            }
    };
    assert(commit_has_all_yes_votes(s));
    assert(abort_has_no_vote(s));
    assert(decision_inv(s));
    assert(message_inv(s, topo));
}

proof fn inv_implies_safety(s: ClusterState, topo: Topology)
    requires
        inv(s, topo),
    ensures
        safety(s),
{
    assert(commit_requires_yes(s)) by {
        if s.coordinator.phase == CoordinatorPhase::Commit {
            let votes = s.coordinator.vote_state();
            assert(commit_has_all_yes_votes(s));
            assert(s.coordinator.wf()) by {
                assert(wf_inv(s, topo));
            }
            assert forall|h: HostId|
                #![trigger s.participants[h]]
                s.participants.contains_key(h) implies s.participants[h].preference == VotePreference::Yes by {
                assert(wf_inv(s, topo));
                assert(votes.participants == s.coordinator.participants);
                assert(topo.participants == s.coordinator.participants);
                assert(topo.participants.contains(h));
                assert(votes.entries.dom().contains(h));
                crate::spec::votes::lemma_all_yes_implies_yes(votes, h);
                assert(votes.entries[h] == Some(VotePreference::Yes));
                assert(votes_match_preferences(s));
            }
        }
    };
    assert(all_yes_excludes_abort(s)) by {
        if all_prefer_yes(s)
            && (s.coordinator.phase == CoordinatorPhase::Commit || s.coordinator.phase == CoordinatorPhase::Abort)
            && s.coordinator.phase == CoordinatorPhase::Abort
        {
            let votes = s.coordinator.vote_state();
            assert(abort_has_no_vote(s));
            crate::spec::votes::lemma_some_no_implies_exists_no(votes);
            let no_voter = choose|h: HostId|
                #![trigger votes.entries[h]]
                votes.entries.dom().contains(h) && votes.entries[h] == Some(VotePreference::No);
            assert(votes.entries[no_voter] == Some(VotePreference::No));
            assert(s.participants.contains_key(no_voter));
            assert(votes_match_preferences(s));
            assert(s.participants[no_voter].preference == VotePreference::No);
            assert(all_prefer_yes(s));
            assert(false);
        }
    };
}

proof fn inv_inductive(pre: ClusterState, post: ClusterState, e: EnvironmentEvent, topo: Topology)
    requires
        inv(pre, topo),
        next_by(pre, post, e),
    ensures
        inv(post, topo),
{
    assert(wf_inv(post, topo)) by {
    }

    assert forall|h: HostId| #![auto]
        pre.participants.contains_key(h) implies
            post.participants.contains_key(h)
                && post.participants[h].preference == pre.participants[h].preference by {
        match e {
            EnvironmentEvent::Start | EnvironmentEvent::InvokeCoordinator(_) => {
                assert(post.participants == pre.participants);
            }
            EnvironmentEvent::InvokeParticipant(_, _) => {
                assert(post.participants.dom() == pre.participants.dom());
            }
        }
    }
    if pre.coordinator.phase == CoordinatorPhase::Commit {
        assert(post.coordinator == pre.coordinator);
    }
    if pre.coordinator.phase == CoordinatorPhase::Abort {
        assert(post.coordinator == pre.coordinator);
    }

    assert(message_inv(post, topo)) by {
        assert(vote_yes_msgs_valid(post, topo)) by {
            assert forall|dst: HostId, src: HostId|
                #![trigger post.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteYes(src))))]
                post.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteYes(src)))) implies {
                    &&& dst == topo.coordinator
                    &&& post.participants.contains_key(src)
                    &&& post.participants[src].preference == VotePreference::Yes
                } by {
                if pre.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteYes(src)))) {
                    assert(vote_yes_msgs_valid(pre, topo));
                    assert(pre.participants.contains_key(src));
                    assert(pre.participants[src].preference == VotePreference::Yes);
                    assert(post.participants.contains_key(src));
                    assert(post.participants[src].preference == pre.participants[src].preference);
                } else {
                    match e {
                        EnvironmentEvent::InvokeParticipant(h, ParticipantMessage::Prepare) => {
                            assert(dst == topo.coordinator);
                            assert(src == h);
                            assert(pre.participants.contains_key(h));
                            assert(pre.participants[h].preference == VotePreference::Yes);
                        }
                        _ => {
                            assert(false);
                        }
                    }
                }
            }
        };

        assert(vote_no_msgs_valid(post, topo)) by {
            assert forall|dst: HostId, src: HostId|
                #![trigger post.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteNo(src))))]
                post.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteNo(src)))) implies {
                    &&& dst == topo.coordinator
                    &&& post.participants.contains_key(src)
                    &&& post.participants[src].preference == VotePreference::No
                } by {
                if pre.network.contains((dst, Message::Coordinator(CoordinatorMessage::VoteNo(src)))) {
                    assert(vote_no_msgs_valid(pre, topo));
                    assert(pre.participants.contains_key(src));
                    assert(pre.participants[src].preference == VotePreference::No);
                    assert(post.participants.contains_key(src));
                    assert(post.participants[src].preference == pre.participants[src].preference);
                } else {
                    match e {
                        EnvironmentEvent::InvokeParticipant(h, ParticipantMessage::Prepare) => {
                            assert(dst == topo.coordinator);
                            assert(src == h);
                            assert(pre.participants.contains_key(h));
                            assert(pre.participants[h].preference == VotePreference::No);
                        }
                        _ => {
                            assert(false);
                        }
                    }
                }
            }
        };

        assert(commit_msgs_valid(post)) by {
            assert forall|dst: HostId|
                #![trigger post.network.contains((dst, Message::Participant(ParticipantMessage::Commit)))]
                post.network.contains((dst, Message::Participant(ParticipantMessage::Commit))) implies {
                    &&& post.participants.contains_key(dst)
                    &&& post.coordinator.phase == CoordinatorPhase::Commit
                } by {
                if pre.network.contains((dst, Message::Participant(ParticipantMessage::Commit))) {
                    assert(commit_msgs_valid(pre));
                    assert(pre.coordinator.phase == CoordinatorPhase::Commit);
                    assert(post.participants.contains_key(dst));
                    assert(post.coordinator == pre.coordinator);
                } else {
                    match e {
                        EnvironmentEvent::InvokeCoordinator(_) => {
                            assert(topo.participants.contains(dst));
                            assert(post.participants.contains_key(dst));
                            assert(post.coordinator.phase == CoordinatorPhase::Commit);
                        }
                        _ => {
                            assert(false);
                        }
                    }
                }
            }
        };

        assert(abort_msgs_valid(post)) by {
            assert forall|dst: HostId|
                #![trigger post.network.contains((dst, Message::Participant(ParticipantMessage::Abort)))]
                post.network.contains((dst, Message::Participant(ParticipantMessage::Abort))) implies {
                    &&& post.participants.contains_key(dst)
                    &&& post.coordinator.phase == CoordinatorPhase::Abort
                } by {
                if pre.network.contains((dst, Message::Participant(ParticipantMessage::Abort))) {
                    assert(abort_msgs_valid(pre));
                    assert(pre.coordinator.phase == CoordinatorPhase::Abort);
                    assert(post.participants.contains_key(dst));
                    assert(post.coordinator == pre.coordinator);
                } else {
                    match e {
                        EnvironmentEvent::InvokeCoordinator(_) => {
                            assert(topo.participants.contains(dst));
                            assert(post.participants.contains_key(dst));
                            assert(post.coordinator.phase == CoordinatorPhase::Abort);
                        }
                        _ => {
                            assert(false);
                        }
                    }
                }
            }
        };
    };

    assert(protocol_inv(post)) by {
        assert(votes_match_preferences(post)) by {
            assert forall|h: HostId|
                #![trigger post.coordinator.votes[h], post.participants[h]]
                post.coordinator.votes.dom().contains(h) && post.participants.contains_key(h) implies {
                    &&& post.coordinator.votes[h] == Some(VotePreference::Yes) ==> post.participants[h].preference == VotePreference::Yes
                    &&& post.coordinator.votes[h] == Some(VotePreference::No) ==> post.participants[h].preference == VotePreference::No
                } by {
                if post.coordinator.votes[h] != pre.coordinator.votes[h] {
                    match e {
                        EnvironmentEvent::InvokeCoordinator(CoordinatorMessage::VoteYes(src)) => {
                            assert(h == src);
                            assert(pre.network.contains((topo.coordinator, Message::Coordinator(CoordinatorMessage::VoteYes(src)))));
                            assert(vote_yes_msgs_valid(pre, topo));
                        }
                        EnvironmentEvent::InvokeCoordinator(CoordinatorMessage::VoteNo(src)) => {
                            assert(h == src);
                            assert(pre.network.contains((topo.coordinator, Message::Coordinator(CoordinatorMessage::VoteNo(src)))));
                            assert(vote_no_msgs_valid(pre, topo));
                        }
                        _ => {
                            assert(false);
                        }
                    }
                }
            }
        };

        assert(commit_has_all_yes_votes(post)) by {
            if post.coordinator.phase == CoordinatorPhase::Commit {
                if pre.coordinator.phase == CoordinatorPhase::Commit {
                    assert(post.coordinator == pre.coordinator);
                    assert(commit_has_all_yes_votes(pre));
                } else {
                    match e {
                        EnvironmentEvent::InvokeCoordinator(CoordinatorMessage::VoteYes(_)) => {}
                        _ => {
                            assert(false);
                        }
                    }
                }
            }
        };

        assert(abort_has_no_vote(post)) by {
            if post.coordinator.phase == CoordinatorPhase::Abort {
                if pre.coordinator.phase == CoordinatorPhase::Abort {
                    assert(post.coordinator == pre.coordinator);
                    assert(abort_has_no_vote(pre));
                } else {
                    match e {
                        EnvironmentEvent::InvokeCoordinator(CoordinatorMessage::VoteNo(src)) => {
                            assert(post.coordinator.votes[src] == Some(VotePreference::No));
                        }
                        _ => {
                            assert(false);
                        }
                    }
                }
            }
        };
    };

    assert(decision_inv(post)) by {
        assert forall|h: HostId|
            #![trigger post.participants[h]]
            post.participants.contains_key(h) implies {
                &&& participant_decided_commit(post.participants[h]) ==> post.coordinator.phase == CoordinatorPhase::Commit
                &&& participant_decided_abort(post.participants[h]) ==> post.coordinator.phase == CoordinatorPhase::Abort
            } by {
            match e {
                EnvironmentEvent::Start | EnvironmentEvent::InvokeCoordinator(_) => {
                    assert(post.participants == pre.participants);
                    if participant_decided_commit(post.participants[h]) {
                        assert(participant_decided_commit(pre.participants[h]));
                        assert(decision_inv(pre));
                        assert(post.coordinator == pre.coordinator);
                    }
                    if participant_decided_abort(post.participants[h]) {
                        assert(participant_decided_abort(pre.participants[h]));
                        assert(decision_inv(pre));
                        assert(post.coordinator == pre.coordinator);
                    }
                }
                EnvironmentEvent::InvokeParticipant(h0, msg) => {
                    if h == h0 {
                        if participant_decided_commit(post.participants[h0]) && !participant_decided_commit(pre.participants[h0]) {
                            assert(msg == ParticipantMessage::Commit);
                            assert(pre.network.contains((h0, Message::Participant(ParticipantMessage::Commit))));
                            assert(commit_msgs_valid(pre));
                        }
                        if participant_decided_abort(post.participants[h0]) && !participant_decided_abort(pre.participants[h0]) {
                            assert(msg == ParticipantMessage::Abort);
                            assert(pre.network.contains((h0, Message::Participant(ParticipantMessage::Abort))));
                            assert(abort_msgs_valid(pre));
                        }
                    } else {
                        if participant_decided_commit(post.participants[h]) {
                            assert(participant_decided_commit(pre.participants[h]));
                            assert(decision_inv(pre));
                        }
                        if participant_decided_abort(post.participants[h]) {
                            assert(participant_decided_abort(pre.participants[h]));
                            assert(decision_inv(pre));
                        }
                    }
                }
            }
        }
    };
}

}
