use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::spec::*;
#[allow(unused_imports)]
use crate::{AcceptorId, Ballot, ProposerId, Value};

use super::ballots::*;
use super::chosen::*;
use super::invariants::*;
use super::model::*;

pub proof fn init_implies_inv(s: ClusterState, topology: Topology)
    requires
        init(s),
        topology_wf(s, topology),
    ensures
        inv(s, topology),
{
}

pub proof fn message_inv_inductive(pre: ClusterState, post: ClusterState, e: EnvironmentEvent, topology: Topology)
    requires
        inv(pre, topology),
        next_by(pre, post, e),
    ensures
        message_inv(post),
{
    assert(prepare_msgs_valid(post));
    assert(promise_msgs_valid(post)) by {
        assert forall|p: ProposerId, b: Ballot, a: AcceptorId, vb_opt: Option<ValBal>|
            #![trigger post.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt)))]
            post.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))) implies {
                &&& p == b.proposer
                &&& post.proposers.contains_key(p)
                &&& post.acceptors.contains_key(a)
                &&& match post.acceptors[a].promised {
                    Some(promised) => ballot_le(b, promised),
                    None => false,
                }
                &&& match vb_opt {
                    Some(vb) => {
                        &&& ballot_valid(post, vb.b)
                        &&& ballot_lt(vb.b, b)
                        &&& proposal_value(post, vb.b, vb.v)
                        &&& match post.acceptors[a].accepted {
                            Some(current) => ballot_le(vb.b, current.b),
                            None => false,
                        }
                    }
                    None => true,
                }
            } by {
            if pre.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))) {
                assert(promise_msgs_valid(pre));
                assert(p == b.proposer);
                assert(pre.proposers.contains_key(p));
                assert(pre.acceptors.contains_key(a));
                assert(match pre.acceptors[a].promised {
                    Some(promised) => ballot_le(b, promised),
                    None => false,
                });
                match vb_opt {
                    Some(vb) => {
                        assert(ballot_valid(pre, vb.b));
                        assert(ballot_lt(vb.b, b));
                        assert(proposal_value(pre, vb.b, vb.v));
                        assert(match pre.acceptors[a].accepted {
                            Some(current) => ballot_le(vb.b, current.b),
                            None => false,
                        });
                    }
                    None => {}
                }
                match e {
                    EnvironmentEvent::DeliverToAcceptor(aid, AcceptorMsg::Prepare(from, msg_b)) => {
                        if a == aid {
                            assert(post.acceptors[aid].promised matches Some(_));
                            if pre.acceptors[aid].promised matches Some(_) {
                                let old = pre.acceptors[aid].promised.unwrap();
                                if ballot_lt(old, msg_b) {
                                    ballot_le_lt_trans(b, old, msg_b);
                                } else {
                                    assert(post.acceptors[aid] == pre.acceptors[aid]);
                                }
                            }
                            match vb_opt {
                                Some(vb) => {
                                    assert(post.acceptors[aid].accepted == pre.acceptors[aid].accepted);
                                    assert(match post.acceptors[a].accepted {
                                        Some(current) => ballot_le(vb.b, current.b),
                                        None => false,
                                    });
                                }
                                None => {}
                            }
                        } else {
                            assert(post.acceptors[a] == pre.acceptors[a]);
                        }
                    }
                    EnvironmentEvent::DeliverToAcceptor(aid, AcceptorMsg::Propose(msg_b, v)) => {
                        if a == aid {
                            assert(post.acceptors[aid].promised matches Some(_));
                            if pre.acceptors[aid].promised matches Some(_) {
                                let old = pre.acceptors[aid].promised.unwrap();
                                if ballot_le(old, msg_b) {
                                    ballot_le_trans(b, old, msg_b);
                                } else {
                                    assert(post.acceptors[aid] == pre.acceptors[aid]);
                                }
                            }
                            match vb_opt {
                                Some(vb) => {
                                    assert(acceptor_valid_promised_and_accepted(pre));
                                    assert(promise_msgs_valid(pre));
                                    if pre.acceptors[aid].accepted == post.acceptors[aid].accepted {
                                        assert(match post.acceptors[a].accepted {
                                            Some(current) => ballot_le(vb.b, current.b),
                                            None => false,
                                        });
                                    } else {
                                        assert(post.acceptors[aid].accepted == Some(ValBal { v, b: msg_b }));
                                        assert(ballot_lt(vb.b, b));
                                        ballot_lt_implies_le(vb.b, b);
                                        ballot_le_trans(vb.b, b, msg_b);
                                    }
                                }
                                None => {}
                            }
                        } else {
                            assert(post.acceptors[a] == pre.acceptors[a]);
                        }
                    }
                    _ => {
                        assert(post.acceptors == pre.acceptors);
                    }
                }
                assert(post.proposers.contains_key(p));
                assert(post.acceptors.contains_key(a));
                assert(match post.acceptors[a].promised {
                    Some(promised) => ballot_le(b, promised),
                    None => false,
                });
                match vb_opt {
                    Some(vb) => {
                        assert(proposal_value(post, vb.b, vb.v));
                    }
                    None => {}
                }
            } else {
                match e {
                    EnvironmentEvent::DeliverToAcceptor(aid, AcceptorMsg::Prepare(from, msg_b)) => {
                        assert(a == aid);
                        assert(p == from);
                        assert(b == msg_b);
                        assert(prepare_msgs_valid(pre));
                        assert(pre.acceptor_messages.contains((aid, AcceptorMsg::Prepare(from, msg_b))));
                        assert(from == msg_b.proposer);
                        assert(pre.proposers.contains_key(from));
                        assert(post.proposers == pre.proposers);
                        assert(post.proposers.contains_key(p));
                        assert(post.acceptors.contains_key(a));
                        match vb_opt {
                            Some(vb) => {
                                assert(pre.acceptors[aid].accepted == Some(vb));
                                assert(acceptor_valid_promised_and_accepted(pre));
                                assert(proposal_value(pre, vb.b, vb.v));
                                assert(proposal_value(post, vb.b, vb.v));
                                assert(pre.acceptors[aid].promised matches Some(_));
                                let old_promised = pre.acceptors[aid].promised.unwrap();
                                assert(ballot_le(vb.b, old_promised));
                                assert(ballot_lt(old_promised, msg_b));
                                ballot_le_lt_trans(vb.b, old_promised, msg_b);
                                assert(ballot_lt(vb.b, msg_b));
                                assert(post.acceptors[aid].accepted == pre.acceptors[aid].accepted);
                                assert(match post.acceptors[a].accepted {
                                    Some(current) => ballot_le(vb.b, current.b),
                                    None => false,
                                });
                            }
                            None => {}
                        }
                        assert(post.acceptors[aid].promised == Some(msg_b));
                        assert(ballot_le(b, msg_b));
                    }
                    _ => {
                        assert(false);
                    }
                }
            }
        }
    };
    assert(promise_messages_unique(post));
    assert(propose_msgs_valid(post)) by {
        assert forall|a: AcceptorId, b: Ballot, v: Value|
            #![trigger post.acceptor_messages.contains((a, AcceptorMsg::Propose(b, v)))]
            post.acceptor_messages.contains((a, AcceptorMsg::Propose(b, v))) implies {
                &&& post.acceptors.contains_key(a)
                &&& proposal_value(post, b, v)
            } by {
            if pre.acceptor_messages.contains((a, AcceptorMsg::Propose(b, v))) {
                assert(propose_msgs_valid(pre));
                assert(pre.proposals.contains_key(b));
                match e {
                    EnvironmentEvent::DeliverToProposer(pid, msg) => {
                        if post.proposals != pre.proposals {
                            assert(post.proposals.contains_key(b));
                        }
                    }
                    _ => {
                        assert(post.proposals == pre.proposals);
                    }
                }
            } else {
                match e {
                    EnvironmentEvent::DeliverToProposer(pid, ProposerMsg::Promise(msg_b, acc, vb_opt)) => {
                        let out = Proposer::receive(pre.proposers[pid], ProposerMsg::Promise(msg_b, acc, vb_opt));
                        assert(post.acceptor_messages == apply_proposer_effects(pre.acceptor_messages, out.1));
                        assert(b == post.proposers[pid].current_ballot);
                        assert(v == post.proposers[pid].current_value);
                        assert(post.proposals.contains_key(b));
                    }
                    _ => {
                        assert(false);
                    }
                }
            }
        }
    };
}

pub proof fn protocol_inv_inductive(pre: ClusterState, post: ClusterState, e: EnvironmentEvent, topology: Topology)
    requires
        inv(pre, topology),
        next_by(pre, post, e),
        message_inv(post),
    ensures
        protocol_inv(post, topology),
{
    assert(proposals_valid(post, topology)) by {
        assert forall|b: Ballot|
            #![trigger post.proposals.contains_key(b)]
            post.proposals.contains_key(b) implies {
                &&& ballot_valid(post, b)
                &&& post.proposal_quorums.contains_key(b)
                &&& post.proposal_heard.contains_key(b)
                &&& post.proposal_quorums[b].finite()
                &&& post.proposal_quorums[b].subset_of(topology.acceptors.to_set())
                &&& has_quorum(topology.f, post.proposal_quorums[b])
                &&& match post.proposal_heard[b] {
                    Some(heard) => {
                        &&& ballot_lt(heard, b)
                        &&& post.proposals.contains_key(heard)
                        &&& post.proposals[heard] == post.proposals[b]
                    }
                    None => true,
                }
            } by {
            if pre.proposals.contains_key(b) {
                assert(proposals_valid(pre, topology));
                match e {
                    EnvironmentEvent::DeliverToProposer(pid, msg) => {
                        if post.proposals != pre.proposals {
                            assert(proposer_valid(pre));
                            assert(!pre.proposals.contains_key(pre.proposers[pid].current_ballot));
                            if b == pre.proposers[pid].current_ballot {
                                assert(false);
                            }
                        }
                    }
                    _ => {}
                }
            } else {
                match e {
                    EnvironmentEvent::DeliverToProposer(pid, ProposerMsg::Promise(msg_b, acc, vb_opt)) => {
                        let out = Proposer::receive(pre.proposers[pid], ProposerMsg::Promise(msg_b, acc, vb_opt));
                        let p_post = out.0;
                        assert(post.proposals == pre.proposals.insert(p_post.current_ballot, p_post.current_value));
                        assert(b == p_post.current_ballot);
                        assert(post.proposal_quorums[b] == p_post.received_promises);
                        assert(post.proposal_heard[b] == p_post.highest_heard_ballot);
                        assert(post.proposers[pid] == p_post);
                        assert(p_post.sent_proposal);
                        assert(!pre.proposers[pid].sent_proposal);
                        assert(pre.proposer_messages.contains((pid, ProposerMsg::Promise(msg_b, acc, vb_opt))));
                        assert(promise_msgs_valid(pre));
                        assert(pre.acceptors.contains_key(acc));
                        assert(topology_wf(pre, topology));
                        received_promises_finite(pre, topology, pid);
                        assert(p_post.received_promises == pre.proposers[pid].received_promises.insert(acc));
                        assert(pre.proposers[pid].received_promises.subset_of(topology.acceptors.to_set()));
                        assert(topology.acceptors.to_set().contains(acc));
                        vstd::set_lib::lemma_set_subset_finite(
                            topology.acceptors.to_set(),
                            p_post.received_promises,
                        );
                        assert(p_post.received_promises.finite());
                        assert(p_post.received_promises.subset_of(topology.acceptors.to_set()));
                        assert(has_quorum(p_post.f, p_post.received_promises));
                        assert(p_post.f == topology.f);
                        match p_post.highest_heard_ballot {
                            Some(heard) => {
                                assert(ballot_lt(heard, p_post.current_ballot));
                                match vb_opt {
                                    Some(vb) => {
                                        if heard == vb.b {
                                            assert(p_post.current_value == vb.v);
                                            assert(proposal_value(pre, vb.b, vb.v));
                                            assert(proposal_value(post, heard, p_post.current_value));
                                        } else {
                                            assert(pre.proposers[pid].highest_heard_ballot == Some(heard));
                                            assert(pre.proposers[pid].current_value == p_post.current_value);
                                            assert(proposer_valid(pre));
                                            assert(proposal_value(pre, heard, pre.proposers[pid].current_value));
                                            assert(proposal_value(post, heard, p_post.current_value));
                                        }
                                    }
                                    None => {
                                        assert(pre.proposers[pid].highest_heard_ballot == Some(heard));
                                        assert(pre.proposers[pid].current_value == p_post.current_value);
                                        assert(proposer_valid(pre));
                                        assert(proposal_value(pre, heard, pre.proposers[pid].current_value));
                                        assert(proposal_value(post, heard, p_post.current_value));
                                    }
                                }
                            }
                            None => {}
                        }
                    }
                    _ => {
                        assert(false);
                    }
                }
            }
        }
    };
    assert(acceptor_valid_promised_and_accepted(post));
    assert(proposer_valid(post)) by {
        assert forall|p: ProposerId|
            #![trigger post.proposers[p]]
            post.proposers.contains_key(p) implies {
                &&& post.proposers[p].current_ballot.proposer == p
                &&& post.proposers[p].next_ballot.proposer == p
                &&& post.proposers[p].started ==> ballot_lt(post.proposers[p].current_ballot, post.proposers[p].next_ballot)
                &&& match post.proposers[p].highest_heard_ballot {
                    Some(heard) => {
                        &&& ballot_lt(heard, post.proposers[p].current_ballot)
                        &&& proposal_value(post, heard, post.proposers[p].current_value)
                    }
                    None => true,
                }
                &&& !post.proposers[p].sent_proposal ==> !post.proposals.contains_key(post.proposers[p].current_ballot)
                &&& forall|b: Ballot|
                    #![trigger post.proposals.contains_key(b)]
                    post.proposals.contains_key(b) && b.proposer == p ==> ballot_lt(b, post.proposers[p].next_ballot)
                &&& post.proposers[p].sent_proposal ==> proposal_value(
                    post,
                    post.proposers[p].current_ballot,
                    post.proposers[p].current_value,
                )
            } by {
            match e {
                EnvironmentEvent::DeliverToProposer(pid, msg) => {
                    if p == pid {
                        assert(post.proposers[p].current_ballot.proposer == p);
                        assert(post.proposers[p].next_ballot.proposer == p);
                        match msg {
                            ProposerMsg::ClientRequest(v) => {
                                assert(proposer_valid(pre));
                                if post.proposers[p] != pre.proposers[p] {
                                    assert(post.proposers[p].current_ballot == pre.proposers[p].next_ballot);
                                    assert(!pre.proposals.contains_key(pre.proposers[p].next_ballot)) by {
                                        if pre.proposals.contains_key(pre.proposers[p].next_ballot) {
                                            assert(ballot_lt(pre.proposers[p].next_ballot, pre.proposers[p].next_ballot));
                                            ballot_lt_irrefl(pre.proposers[p].next_ballot);
                                            assert(false);
                                        }
                                    };
                                }
                            }
                            ProposerMsg::Promise(b, a, vb_opt) => {
                                assert(proposer_valid(pre));
                                if post.proposals != pre.proposals {
                                    assert(post.proposers[p].sent_proposal);
                                    assert(post.proposals.contains_key(post.proposers[p].current_ballot));
                                    assert(ballot_lt(post.proposers[p].current_ballot, post.proposers[p].next_ballot));
                                }
                            }
                        }
                    } else {
                        assert(post.proposers[p] == pre.proposers[p]);
                        assert(proposer_valid(pre));
                        if post.proposals != pre.proposals {
                            assert(!post.proposals.contains_key(post.proposers[p].next_ballot)) by {
                                if post.proposals.contains_key(post.proposers[p].next_ballot) {
                                    assert(post.proposers[p].next_ballot.proposer == p);
                                    let inserted = post.proposers[pid].current_ballot;
                                    assert(inserted == post.proposers[p].next_ballot);
                                    assert(inserted.proposer == pid);
                                    assert(p == pid);
                                    assert(false);
                                }
                            };
                        }
                    }
                }
                _ => {
                    assert(post.proposers == pre.proposers);
                    assert(proposer_valid(pre));
                }
            }
        }
    };
    assert(proposer_promises_valid(post)) by {
        assert forall|p: ProposerId, a: AcceptorId|
            #![trigger post.proposers[p].promise_state().received_promises.contains(a)]
            post.proposers.contains_key(p) && post.proposers[p].promise_state().received_promises.contains(a)
            implies {
                &&& post.acceptors.contains_key(a)
                &&& exists|vb_opt: Option<ValBal>| #![auto]
                    post.proposer_messages.contains((
                        p,
                        ProposerMsg::Promise(post.proposers[p].current_ballot, a, vb_opt),
                    ))
                &&& match post.acceptors[a].promised {
                    Some(promised) => ballot_le(post.proposers[p].current_ballot, promised),
                    None => false,
                }
            } by {
            assert(promise_msgs_valid(post));
            match e {
                EnvironmentEvent::DeliverToProposer(pid, ProposerMsg::Promise(msg_b, acc, vb_opt)) => {
                    if p == pid && !pre.proposers[pid].received_promises.contains(a) {
                        assert(a == acc);
                        assert(post.proposers[p].current_ballot == msg_b);
                        assert(pre.proposer_messages.contains((p, ProposerMsg::Promise(msg_b, a, vb_opt))));
                        assert(post.proposer_messages.contains((p, ProposerMsg::Promise(post.proposers[p].current_ballot, a, vb_opt))));
                    } else if p == pid {
                        assert(pre.proposers[p].received_promises.contains(a));
                        lemma_promise_state_received_promise(pre.proposers[p], a);
                        assert(pre.proposers[p].promise_state().received_promises.contains(a));
                        assert(proposer_promises_valid(pre));
                        let old_vb_opt = choose|old_vb_opt: Option<ValBal>| #![auto]
                            pre.proposer_messages.contains((p, ProposerMsg::Promise(pre.proposers[p].current_ballot, a, old_vb_opt)));
                        assert(post.proposers[p].current_ballot == pre.proposers[p].current_ballot);
                        assert(post.proposer_messages == pre.proposer_messages);
                        assert(post.proposer_messages.contains((p, ProposerMsg::Promise(post.proposers[p].current_ballot, a, old_vb_opt))));
                    } else {
                        assert(post.proposers[p] == pre.proposers[p]);
                        lemma_promise_state_received_promise(pre.proposers[p], a);
                        assert(pre.proposers[p].promise_state().received_promises.contains(a));
                        assert(proposer_promises_valid(pre));
                        let old_vb_opt = choose|old_vb_opt: Option<ValBal>| #![auto]
                            pre.proposer_messages.contains((p, ProposerMsg::Promise(pre.proposers[p].current_ballot, a, old_vb_opt)));
                        assert(post.proposer_messages.contains((p, ProposerMsg::Promise(post.proposers[p].current_ballot, a, old_vb_opt))));
                    }
                }
                EnvironmentEvent::DeliverToProposer(pid, ProposerMsg::ClientRequest(v)) => {
                    if p == pid {
                        assert(post.proposers[p].received_promises == Set::<AcceptorId>::empty() || post.proposers[p] == pre.proposers[p]);
                        if post.proposers[p] != pre.proposers[p] {
                            assert(false);
                        }
                    } else {
                        assert(post.proposers[p] == pre.proposers[p]);
                        assert(proposer_promises_valid(pre));
                        let old_vb_opt = choose|old_vb_opt: Option<ValBal>| #![auto]
                            pre.proposer_messages.contains((p, ProposerMsg::Promise(pre.proposers[p].current_ballot, a, old_vb_opt)));
                        assert(post.proposer_messages.contains((p, ProposerMsg::Promise(post.proposers[p].current_ballot, a, old_vb_opt))));
                    }
                }
                _ => {
                    assert(post.proposers == pre.proposers);
                    assert(proposer_promises_valid(pre));
                    let old_vb_opt = choose|old_vb_opt: Option<ValBal>| #![auto]
                        pre.proposer_messages.contains((p, ProposerMsg::Promise(pre.proposers[p].current_ballot, a, old_vb_opt)));
                    assert(post.proposer_messages.contains((p, ProposerMsg::Promise(post.proposers[p].current_ballot, a, old_vb_opt))));
                }
            }
        }
    };
    assert(proposer_highest_heard_covers_received_promises(post));
    assert(proposal_quorum_promises_backed(post)) by {
        assert forall|b: Ballot, a: AcceptorId|
            #![trigger post.proposal_quorums[b].contains(a)]
            post.proposals.contains_key(b) && post.proposal_quorums.contains_key(b) && post.proposal_quorums[b].contains(a)
            implies exists|vb_opt: Option<ValBal>| #![auto]
                post.proposer_messages.contains((b.proposer, ProposerMsg::Promise(b, a, vb_opt))) by {
            if pre.proposals.contains_key(b) {
                assert(proposal_quorum_promises_backed(pre));
                let old_vb_opt = choose|old_vb_opt: Option<ValBal>| #![auto]
                    pre.proposer_messages.contains((b.proposer, ProposerMsg::Promise(b, a, old_vb_opt)));
                assert(post.proposer_messages.contains((b.proposer, ProposerMsg::Promise(b, a, old_vb_opt))));
            } else {
                match e {
                    EnvironmentEvent::DeliverToProposer(pid, ProposerMsg::Promise(msg_b, acc, vb_opt)) => {
                        let out = Proposer::receive(pre.proposers[pid], ProposerMsg::Promise(msg_b, acc, vb_opt));
                        let p_post = out.0;
                        assert(b == p_post.current_ballot);
                        assert(b.proposer == pid);
                        assert(post.proposers[pid] == p_post);
                        assert(post.proposal_quorums[b] == p_post.received_promises);
                        assert(post.proposers[pid].promise_state().received_promises.contains(a));
                        assert(proposer_promises_valid(post));
                    }
                    _ => {
                        assert(false);
                    }
                }
            }
        }
    };
    assert(proposal_heard_covers_promises(post));
    assert(promise_covers_lower_accepted_ballots(post)) by {
        assert forall|p: ProposerId, b: Ballot, a: AcceptorId, vb: ValBal, vb_opt: Option<ValBal>|
            #![trigger post.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))), acceptor_accepted_ballot(post, a, vb)]
            post.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt)))
                && acceptor_accepted_ballot(post, a, vb)
                && ballot_lt(vb.b, b)
            implies match vb_opt {
                Some(vb2) => ballot_le(vb.b, vb2.b),
                None => false,
            } by {
            match e {
                EnvironmentEvent::DeliverToAcceptor(aid, AcceptorMsg::Prepare(from, msg_b)) => {
                    if !pre.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))) {
                        assert(a == aid);
                        assert(b == msg_b);
                        assert(vb_opt == pre.acceptors[aid].accepted);
                        assert(post.acceptors[aid].accepted == pre.acceptors[aid].accepted);
                        assert(pre.acceptors[aid].accepted == Some(vb));
                        match vb_opt {
                            Some(vb2) => {
                                assert(vb2 == vb);
                            }
                            None => {
                                assert(false);
                            }
                        }
                    } else {
                        assert(promise_covers_lower_accepted_ballots(pre));
                        assert(pre.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))));
                        if a == aid {
                            assert(post.acceptors[aid].accepted == pre.acceptors[aid].accepted);
                            assert(pre.acceptors[aid].accepted == Some(vb));
                        } else {
                            assert(post.acceptors[a] == pre.acceptors[a]);
                            assert(pre.acceptors[a].accepted == Some(vb));
                        }
                        assert(acceptor_accepted_ballot(pre, a, vb));
                    }
                }
                EnvironmentEvent::DeliverToAcceptor(aid, AcceptorMsg::Propose(msg_b, v)) => {
                    if a == aid && !acceptor_accepted_ballot(pre, a, vb) {
                        assert(vb == ValBal { v, b: msg_b });
                        assert(pre.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))));
                        assert(promise_msgs_valid(pre));
                        assert(pre.acceptors[aid].promised matches Some(_));
                        let old_promised = pre.acceptors[aid].promised.unwrap();
                        assert(ballot_le(b, old_promised));
                        assert(ballot_le(old_promised, msg_b));
                        ballot_le_trans(b, old_promised, msg_b);
                        assert(ballot_le(b, msg_b));
                        assert(ballot_lt(msg_b, b));
                        assert(false);
                    } else {
                        assert(promise_covers_lower_accepted_ballots(pre));
                        assert(pre.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))));
                        if a == aid {
                            assert(pre.acceptors[aid].accepted == Some(vb));
                        } else {
                            assert(post.acceptors[a] == pre.acceptors[a]);
                            assert(pre.acceptors[a].accepted == Some(vb));
                        }
                        assert(acceptor_accepted_ballot(pre, a, vb));
                    }
                }
                _ => {
                    assert(promise_covers_lower_accepted_ballots(pre));
                    assert(post.acceptors == pre.acceptors);
                    assert(pre.proposer_messages.contains((p, ProposerMsg::Promise(b, a, vb_opt))));
                    assert(pre.acceptors[a].accepted == Some(vb));
                    assert(acceptor_accepted_ballot(pre, a, vb));
                }
            }
            assert(match vb_opt {
                Some(vb2) => ballot_le(vb.b, vb2.b),
                None => false,
            });
        }
    };
    assert(chosen_value_stable(post)) by {
        assert forall|chosen_vb: ValBal, a: AcceptorId, later_vb: ValBal|
            #![trigger chosen(post, chosen_vb), acceptor_accepted_ballot(post, a, later_vb)]
            chosen(post, chosen_vb)
                && acceptor_accepted_ballot(post, a, later_vb)
                && ballot_le(chosen_vb.b, later_vb.b)
            implies later_vb.v == chosen_vb.v by {
            assert(acceptor_valid_promised_and_accepted(post));
            assert(proposal_value(post, later_vb.b, later_vb.v));
            proposal_value_matches_chosen(post, topology, chosen_vb, later_vb.b);
        }
    };
}

pub proof fn inv_implies_safety(s: ClusterState, topology: Topology)
    requires
        inv(s, topology),
    ensures
        safety(s),
{
    assert forall|vb1: ValBal, vb2: ValBal|
        #![auto]
        chosen(s, vb1) && chosen(s, vb2) implies vb1.v == vb2.v by {
        chosen_values_unique(s, topology, vb1, vb2);
    }
}

pub proof fn inv_inductive(pre: ClusterState, post: ClusterState, e: EnvironmentEvent, topology: Topology)
    requires
        inv(pre, topology),
        next_by(pre, post, e),
    ensures
        inv(post, topology),
{
    assert(wf_inv(post, topology));
    message_inv_inductive(pre, post, e, topology);
    protocol_inv_inductive(pre, post, e, topology);
}

}
