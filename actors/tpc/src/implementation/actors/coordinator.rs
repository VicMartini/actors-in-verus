use vstd::prelude::*;

verus! {

use crate::implementation::{
    Actor, ActorRefs, Context, CoordinatorMessage, CoordinatorPhase, HostId, ParticipantMessage,
    VotePreference, Votes,
};

pub struct CoordinatorConfig {
    pub id: HostId,
    pub participants: Vec<HostId>,
}

impl View for CoordinatorConfig {
    type V = crate::spec::CoordinatorConfig;

    closed spec fn view(&self) -> Self::V {
        crate::spec::CoordinatorConfig {
            id: self.id,
            participants: self.participants@,
        }
    }
}

pub struct Coordinator {
    pub id: HostId,
    pub phase: CoordinatorPhase,
    pub votes: Votes,
}

impl View for Coordinator {
    type V = crate::spec::Coordinator;

    closed spec fn view(self: &Self) -> Self::V {
        crate::spec::Coordinator {
            id: self.id,
            participants: self.votes.participants_view(),
            phase: match self.phase {
                CoordinatorPhase::Init => crate::spec::CoordinatorPhase::Init,
                CoordinatorPhase::Waiting => crate::spec::CoordinatorPhase::Waiting,
                CoordinatorPhase::Commit => crate::spec::CoordinatorPhase::Commit,
                CoordinatorPhase::Abort => crate::spec::CoordinatorPhase::Abort,
            },
            votes: self.votes@,
        }
    }
}

impl Coordinator {
    pub fn id(&self) -> HostId {
        self.id
    }

    pub fn participants(&self) -> &ActorRefs<ParticipantMessage> {
        self.votes.participants()
    }

    pub fn phase(&self) -> CoordinatorPhase {
        self.phase
    }
}

impl Actor for Coordinator {
    type Config = CoordinatorConfig;
    type Message = CoordinatorMessage;

    open spec fn wf(&self) -> bool {
        self.votes.wf()
    }

    fn new(config: Self::Config) -> (s: Self)
    {
        let coordinator = Self {
            id: config.id,
            votes: Votes::new(config.participants),
            phase: CoordinatorPhase::Init,
        };
        coordinator
    }

    fn receive(&mut self, message: Self::Message, ctx: &mut Context)
    {
        match message {
            CoordinatorMessage::Start => {
                if let CoordinatorPhase::Init = self.phase {
                    self.phase = CoordinatorPhase::Waiting;
                    ctx.broadcast(self.votes.participants(), ParticipantMessage::Prepare);
                }
            }
            CoordinatorMessage::VoteYes(from) => {
                if let CoordinatorPhase::Waiting = self.phase {
                    if self.votes.can_vote(from) {
                        self.votes.register_vote(from, VotePreference::Yes);

                        if self.votes.all_yes() {
                            self.phase = CoordinatorPhase::Commit;
                            ctx.broadcast(self.votes.participants(), ParticipantMessage::Commit);
                        }
                    }
                }
            }
            CoordinatorMessage::VoteNo(from) => {
                if let CoordinatorPhase::Waiting = self.phase {
                    if self.votes.can_vote(from) {
                        self.votes.register_vote(from, VotePreference::No);
                        self.phase = CoordinatorPhase::Abort;

                        ctx.broadcast(self.votes.participants(), ParticipantMessage::Abort);
                    }
                }
            }
        }
    }
}

}
