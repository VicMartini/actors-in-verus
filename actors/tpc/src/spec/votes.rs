use vstd::prelude::*;

verus! {

use crate::{HostId, VotePreference};

pub ghost struct Votes {
    pub participants: Seq<HostId>,
    pub entries: Map<HostId, Option<VotePreference>>,
}

impl Votes {
    pub open spec fn wf(self) -> bool {
        self.entries.dom() == self.participants.to_set()
    }

    pub open spec fn can_vote(self, host: HostId) -> bool {
        &&& self.wf()
        &&& self.entries.dom().contains(host)
        &&& self.entries[host] == None::<VotePreference>
    }

    pub open spec fn register(self, host: HostId, vote: VotePreference) -> Votes {
        Votes { entries: self.entries.insert(host, Some(vote)), ..self }
    }

    pub open spec fn all_yes(self) -> bool {
        super::all_votes_yes(self.entries)
    }

    pub open spec fn some_no(self) -> bool {
        super::some_vote_no(self.entries)
    }

    pub open spec fn all_pending(self) -> bool {
        forall|h: HostId| #![auto] self.entries.dom().contains(h) ==> self.entries[h] == None::<VotePreference>
    }
}

pub proof fn lemma_all_yes_implies_yes(votes: Votes, host: HostId)
    requires
        votes.wf(),
        votes.all_yes(),
        votes.entries.dom().contains(host),
    ensures
        votes.entries[host] == Some(VotePreference::Yes),
{
    assert(super::all_votes_yes(votes.entries));
}

pub proof fn lemma_all_pending_implies_none(votes: Votes, host: HostId)
    requires
        votes.all_pending(),
        votes.entries.dom().contains(host),
    ensures
        votes.entries[host] == None::<VotePreference>,
{
    assert(votes.entries[host] == None::<VotePreference>);
}

pub proof fn lemma_some_no_implies_exists_no(votes: Votes)
    requires
        votes.some_no(),
    ensures
        exists|host: HostId|
            votes.entries.dom().contains(host)
                && #[trigger] votes.entries[host] == Some(VotePreference::No),
{
    let host = choose|host: HostId|
        votes.entries.dom().contains(host)
            && #[trigger] votes.entries[host] == Some(VotePreference::No);
    assert(votes.entries.dom().contains(host) && votes.entries[host] == Some(VotePreference::No));
}

}
