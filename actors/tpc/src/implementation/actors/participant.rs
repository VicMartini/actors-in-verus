use vstd::prelude::*;

verus! {

use crate::implementation::{
    Actor, ActorRef, Context, CoordinatorMessage, HostId, ParticipantMessage, ParticipantPhase,
    VotePreference,
};

pub struct ParticipantConfig {
    pub id: HostId,
    pub coordinator: HostId,
    pub preference: VotePreference,
}

impl View for ParticipantConfig {
    type V = crate::spec::ParticipantConfig;

    closed spec fn view(&self) -> Self::V {
        crate::spec::ParticipantConfig {
            id: self.id,
            coordinator: self.coordinator,
            preference: self.preference,
        }
    }
}

pub struct Participant {
    pub id: HostId,
    pub coordinator: ActorRef<CoordinatorMessage>,
    pub preference: VotePreference,
    pub phase: ParticipantPhase,
}

impl View for Participant {
    type V = crate::spec::Participant;

    closed spec fn view(self: &Self) -> Self::V {
        crate::spec::Participant {
            id: self.id,
            coordinator: self.coordinator.id_view(),
            preference: self.preference,
            phase: match self.phase {
                ParticipantPhase::Init => crate::spec::ParticipantPhase::Init,
                ParticipantPhase::Prepared => crate::spec::ParticipantPhase::Prepared,
                ParticipantPhase::VotedNo => crate::spec::ParticipantPhase::VotedNo,
                ParticipantPhase::Committed => crate::spec::ParticipantPhase::Committed,
                ParticipantPhase::Aborted => crate::spec::ParticipantPhase::Aborted,
            },
        }
    }
}

impl Participant {
    pub fn id(&self) -> HostId {
        self.id
    }

    pub fn coordinator(&self) -> HostId {
        self.coordinator.id()
    }

    pub fn phase(&self) -> ParticipantPhase {
        self.phase
    }
}

impl Actor for Participant {
    type Config = ParticipantConfig;
    type Message = ParticipantMessage;

    fn new(config: Self::Config) -> Self {
        Self {
            id: config.id,
            coordinator: ActorRef::new(config.coordinator),
            preference: config.preference,
            phase: ParticipantPhase::Init,
        }
    }

    fn receive(&mut self, message: Self::Message, ctx: &mut Context) {
        match message {
            ParticipantMessage::Prepare => {
                if let ParticipantPhase::Init = self.phase {
                    match self.preference {
                        VotePreference::Yes => {
                            self.phase = ParticipantPhase::Prepared;
                            ctx.send(self.coordinator, CoordinatorMessage::VoteYes(self.id));
                        }
                        VotePreference::No => {
                            self.phase = ParticipantPhase::VotedNo;
                            ctx.send(self.coordinator, CoordinatorMessage::VoteNo(self.id));
                        }
                    }
                }
            }
            ParticipantMessage::Commit => {
                if let ParticipantPhase::Prepared = self.phase {
                    self.phase = ParticipantPhase::Committed;
                }
            }
            ParticipantMessage::Abort => {
                let was_committed = match self.phase {
                    ParticipantPhase::Committed => true,
                    _ => false,
                };
                if !was_committed {
                    self.phase = ParticipantPhase::Aborted;
                }
            }
        }
    }
}

}
