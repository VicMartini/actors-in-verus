use vstd::prelude::*;

verus! {

use crate::{HostId, VotePreference};

use super::{
    ActorSpec, CoordinatorMessage, CoordinatorPhase, Effect, Effects, ParticipantMessage, Votes,
};

pub struct CoordinatorConfig {
    pub id: HostId,
    pub participants: Seq<HostId>,
}

pub struct Coordinator {
    pub id: HostId,
    pub participants: Seq<HostId>,
    pub phase: CoordinatorPhase,
    pub votes: Map<HostId, Option<VotePreference>>,
}

pub open spec fn state(o: (Coordinator, Seq<Effect>)) -> Coordinator {
    o.0
}

pub open spec fn effects(o: (Coordinator, Seq<Effect>)) -> Seq<Effect> {
    o.1
}

impl Coordinator {
    pub open spec fn vote_state(self) -> Votes {
        Votes { participants: self.participants, entries: self.votes }
    }

    pub open spec fn wf(self) -> bool {
        self.vote_state().wf()
    }
}

impl ActorSpec for Coordinator {
    type Config = CoordinatorConfig;
    type Message = CoordinatorMessage;
    type Effect = Effect;

    open spec fn init(config: CoordinatorConfig) -> Self {
        Self {
            id: config.id,
            participants: config.participants,
            phase: CoordinatorPhase::Init,
            votes: Map::new(
                |h: HostId| config.participants.contains(h),
                |h: HostId| None::<VotePreference>,
            ),
        }
    }

    open spec fn receive(pre: Self, message: Self::Message) -> (Self, Seq<Self::Effect>) {
        match message {
            CoordinatorMessage::Start => {
                if pre.phase == CoordinatorPhase::Init {
                    (
                        Self { phase: CoordinatorPhase::Waiting, ..pre },
                        Effects::broadcast(pre.participants, ParticipantMessage::Prepare),
                    )
                } else {
                    (pre, Effects::none())
                }
            }
            CoordinatorMessage::VoteYes(from) => {
                if pre.phase == CoordinatorPhase::Waiting
                    && pre.votes.dom().contains(from)
                    && pre.votes[from] == None::<VotePreference>
                {
                    let votes = pre.votes.insert(from, Some(VotePreference::Yes));
                    if super::all_votes_yes(votes) {
                        (
                            Self { phase: CoordinatorPhase::Commit, votes, ..pre },
                            Effects::broadcast(pre.participants, ParticipantMessage::Commit),
                        )
                    } else {
                        (Self { votes, ..pre }, Effects::none())
                    }
                } else {
                    (pre, Effects::none())
                }
            }
            CoordinatorMessage::VoteNo(from) => {
                if pre.phase == CoordinatorPhase::Waiting
                    && pre.votes.dom().contains(from)
                    && pre.votes[from] == None::<VotePreference>
                {
                    let votes = pre.votes.insert(from, Some(VotePreference::No));
                    (
                        Self { phase: CoordinatorPhase::Abort, votes, ..pre },
                        Effects::broadcast(pre.participants, ParticipantMessage::Abort),
                    )
                } else {
                    (pre, Effects::none())
                }
            }
        }
    }
}

}
