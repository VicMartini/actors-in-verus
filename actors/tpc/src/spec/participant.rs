use vstd::prelude::*;

verus! {

use crate::{HostId, VotePreference};

use super::{ActorSpec, CoordinatorMessage, Effect, Effects, ParticipantMessage, ParticipantPhase};

pub struct ParticipantConfig {
    pub id: HostId,
    pub coordinator: HostId,
    pub preference: VotePreference,
}

pub struct Participant {
    pub id: HostId,
    pub coordinator: HostId,
    pub preference: VotePreference,
    pub phase: ParticipantPhase,
}

pub open spec fn participant_state(o: (Participant, Seq<Effect>)) -> Participant {
    o.0
}

pub open spec fn participant_effects(o: (Participant, Seq<Effect>)) -> Seq<Effect> {
    o.1
}

impl ActorSpec for Participant {
    type Config = ParticipantConfig;
    type Message = ParticipantMessage;
    type Effect = Effect;

    open spec fn init(config: ParticipantConfig) -> Self {
        Self {
            id: config.id,
            coordinator: config.coordinator,
            preference: config.preference,
            phase: ParticipantPhase::Init,
        }
    }

    open spec fn receive(pre: Self, message: Self::Message) -> (Self, Seq<Self::Effect>) {
        match message {
            ParticipantMessage::Prepare => {
                if pre.phase == ParticipantPhase::Init {
                    match pre.preference {
                        VotePreference::Yes => (
                            Self { phase: ParticipantPhase::Prepared, ..pre },
                            Effects::send_to_coordinator(
                                pre.coordinator,
                                CoordinatorMessage::VoteYes(pre.id),
                            ),
                        ),
                        VotePreference::No => (
                            Self { phase: ParticipantPhase::VotedNo, ..pre },
                            Effects::send_to_coordinator(
                                pre.coordinator,
                                CoordinatorMessage::VoteNo(pre.id),
                            ),
                        ),
                    }
                } else {
                    (pre, Effects::none())
                }
            }
            ParticipantMessage::Commit => {
                if pre.phase == ParticipantPhase::Prepared {
                    (Self { phase: ParticipantPhase::Committed, ..pre }, Effects::none())
                } else {
                    (pre, Effects::none())
                }
            }
            ParticipantMessage::Abort => {
                if pre.phase != ParticipantPhase::Committed {
                    (Self { phase: ParticipantPhase::Aborted, ..pre }, Effects::none())
                } else {
                    (pre, Effects::none())
                }
            }
        }
    }
}

}
