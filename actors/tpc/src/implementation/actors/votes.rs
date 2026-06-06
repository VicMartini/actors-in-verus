use vstd::hash_map::HashMapWithView;
use vstd::prelude::*;

verus! {

use crate::implementation::{ActorRefs, HostId, ParticipantMessage, VotePreference};

#[verifier::ext_equal]
pub struct Votes {
    participants: ActorRefs<ParticipantMessage>,
    entries: HashMapWithView<HostId, Option<VotePreference>>,
}

impl View for Votes {
    type V = Map<HostId, Option<VotePreference>>;

    closed spec fn view(&self) -> Self::V {
        self.entries@
    }
}

impl Votes {
    pub closed spec fn participants_view(&self) -> Seq<HostId> {
        self.participants@
    }

    pub closed spec fn spec_votes(&self) -> crate::spec::Votes {
        crate::spec::Votes { participants: self.participants_view(), entries: self@ }
    }

    pub closed spec fn wf(&self) -> bool {
        self@.dom() == self.participants_view().to_set()
    }

    fn with_capacity(participants: Vec<HostId>) -> (votes: Self)
        ensures
            votes.participants_view() == participants@,
            votes@ == Map::<HostId, Option<VotePreference>>::empty(),
            votes.spec_votes() == (crate::spec::Votes {
                participants: participants@,
                entries: Map::<HostId, Option<VotePreference>>::empty(),
            }),
    {
        let capacity = participants.len();
        Self { participants: ActorRefs::new(participants), entries: HashMapWithView::with_capacity(capacity) }
    }

    pub fn new(participants: Vec<HostId>) -> (votes: Self)
        ensures
            votes.participants_view() == participants@,
            votes.wf(),
            votes.spec_votes().wf(),
            votes.spec_votes().all_pending(),
            votes@ == Map::new(
                |h: HostId| participants@.contains(h),
                |h: HostId| None::<VotePreference>,
            ),
    {
        let mut votes = Self::with_capacity(participants);
        let mut i = 0usize;
        while i < votes.participants.len()
            invariant
                0 <= i <= votes.participants@.len(),
                votes.participants_view() == participants@,
                votes@ == Map::new(
                    |h: HostId| votes.participants_view().take(i as int).contains(h),
                    |h: HostId| None::<VotePreference>,
                ),
            decreases votes.participants@.len() - i
        {
            let ghost prev = votes@;
            let host = votes.participants.id_at(i);
            votes.entries.insert(host, None);
            proof {
                crate::implementation::collections_lemmas::lemma_constant_prefix_map_insert(
                    votes.participants_view(),
                    i as int,
                    None::<VotePreference>,
                );
                assert(host == votes.participants_view()[i as int]);
                assert(prev == Map::new(
                    |h: HostId| votes.participants_view().take(i as int).contains(h),
                    |h: HostId| None::<VotePreference>,
                ));
                assert(votes@ == prev.insert(host, None::<VotePreference>));
                assert(votes@ == Map::new(
                    |h: HostId| votes.participants_view().take((i + 1) as int).contains(h),
                    |h: HostId| None::<VotePreference>,
                ));
            }
            i += 1;
        }
        proof {
            assert(votes.participants_view().take(votes.participants_view().len() as int) == votes.participants_view());
        }
        votes
    }

    pub fn participants(&self) -> (participants: &ActorRefs<ParticipantMessage>)
        ensures
            participants@ == self.participants_view(),
    {
        &self.participants
    }

    pub fn can_vote(&self, host: HostId) -> (ok: bool)
        requires
            self.wf(),
        ensures
            self.wf(),
            self.spec_votes().wf(),
            ok == (self@.dom().contains(host) && self@[host] == None::<VotePreference>),
            ok == self.spec_votes().can_vote(host),
    {
        if self.entries.contains_key(&host) {
            let current_vote = self.entries.get(&host).unwrap();
            current_vote.is_none()
        } else {
            false
        }
    }

    pub fn register_vote(&mut self, host: HostId, vote: VotePreference)
        requires
            old(self).wf(),
            old(self)@.dom().contains(host),
            old(self)@[host] == None::<VotePreference>,
        ensures
            self.participants_view() == old(self).participants_view(),
            self.wf(),
            self.spec_votes().wf(),
            self@ == old(self)@.insert(host, Some(vote)),
            self@.dom() == old(self)@.dom(),
            self.spec_votes() == old(self).spec_votes().register(host, vote),
    {
        self.entries.insert(host, Some(vote));
        proof {
            assert(self.participants_view() == old(self).participants_view());
            assert(self@.dom() == old(self)@.dom());
        }
    }

    pub fn all_yes(&self) -> (ok: bool)
        requires
            self.wf(),
        ensures
            self.wf(),
            self.spec_votes().wf(),
            ok == crate::spec::all_votes_yes(self@),
            ok == self.spec_votes().all_yes(),
    {
        let mut i = 0usize;
        while i < self.participants.len()
            invariant
                0 <= i <= self.participants@.len(),
                self.wf(),
                forall|j: int|
                    0 <= j < i ==> #[trigger] self@[self.participants_view()[j]] == Some(VotePreference::Yes),
            decreases self.participants@.len() - i
        {
            let host = self.participants.id_at(i);
            let vote = self.entries.get(&host).unwrap();
            match *vote {
                Some(VotePreference::Yes) => {
                    proof {
                        assert(self@[host] == Some(VotePreference::Yes));
                        assert(self@[self.participants_view()[i as int]] == Some(VotePreference::Yes));
                    }
                }
                _ => {
                    proof {
                        assert(self@.dom().contains(host));
                        assert(self@[host] == *vote);
                        assert(self@[host] != Some(VotePreference::Yes));
                        lemma_vote_not_yes_excludes_all_votes_yes(self@, host);
                    }
                    return false;
                }
            }
            i += 1;
        }
        proof {
            lemma_participants_all_yes_implies_all_votes_yes(self@, self.participants_view());
        }
        true
    }
}

proof fn lemma_vote_not_yes_excludes_all_votes_yes(
    votes: Map<HostId, Option<VotePreference>>,
    host: HostId,
)
    requires
        votes.dom().contains(host),
        votes[host] != Some(VotePreference::Yes),
    ensures
        !crate::spec::all_votes_yes(votes),
{
    if crate::spec::all_votes_yes(votes) {
        assert(votes[host] == Some(VotePreference::Yes));
        assert(false);
    }
}

proof fn lemma_participants_all_yes_implies_all_votes_yes(
    votes: Map<HostId, Option<VotePreference>>,
    participants: Seq<HostId>,
)
    requires
        votes.dom() == participants.to_set(),
        forall|j: int| 0 <= j < participants.len() ==> #[trigger] votes[participants[j]]
            == Some(VotePreference::Yes),
    ensures
        crate::spec::all_votes_yes(votes),
{
    assert forall|host: HostId| #![auto] votes.dom().contains(host) implies votes[host]
        == Some(VotePreference::Yes) by {
        assert(participants.contains(host));
        let j = choose|j: int| 0 <= j < participants.len() && participants[j] == host;
    };
}

}
