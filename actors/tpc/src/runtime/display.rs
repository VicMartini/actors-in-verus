use std::fmt;

use super::{DeliveryRecord, DispatchError, Envelope};
use crate::{
    CoordinatorMessage, CoordinatorPhase, NetworkMessage, ParticipantMessage, ParticipantPhase,
};

impl fmt::Display for DispatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DispatchError::UnknownActor(dst) => write!(f, "unknown actor {}", dst),
            DispatchError::CoordinatorMessageToParticipant(dst) => {
                write!(f, "coordinator message delivered to participant {}", dst)
            }
            DispatchError::ParticipantMessageToCoordinator(dst) => {
                write!(f, "participant message delivered to coordinator {}", dst)
            }
        }
    }
}

impl fmt::Display for CoordinatorMessage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CoordinatorMessage::Start => write!(f, "Start"),
            CoordinatorMessage::VoteYes(id) => write!(f, "VoteYes({id})"),
            CoordinatorMessage::VoteNo(id) => write!(f, "VoteNo({id})"),
        }
    }
}

impl fmt::Display for ParticipantMessage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParticipantMessage::Prepare => write!(f, "Prepare"),
            ParticipantMessage::Commit => write!(f, "Commit"),
            ParticipantMessage::Abort => write!(f, "Abort"),
        }
    }
}

impl fmt::Display for NetworkMessage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NetworkMessage::Coordinator(msg) => write!(f, "Coordinator::{msg}"),
            NetworkMessage::Participant(msg) => write!(f, "Participant::{msg}"),
        }
    }
}

impl fmt::Display for CoordinatorPhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CoordinatorPhase::Init => write!(f, "Init"),
            CoordinatorPhase::Waiting => write!(f, "Waiting"),
            CoordinatorPhase::Commit => write!(f, "Commit"),
            CoordinatorPhase::Abort => write!(f, "Abort"),
        }
    }
}

impl fmt::Display for ParticipantPhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParticipantPhase::Init => write!(f, "Init"),
            ParticipantPhase::Prepared => write!(f, "Prepared"),
            ParticipantPhase::VotedNo => write!(f, "VotedNo"),
            ParticipantPhase::Committed => write!(f, "Committed"),
            ParticipantPhase::Aborted => write!(f, "Aborted"),
        }
    }
}

impl fmt::Display for Envelope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "to {}: {}", self.dst, self.msg)
    }
}

impl fmt::Display for DeliveryRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "deliver {}", self.delivered)?;
        if self.emitted.is_empty() {
            write!(f, " | sends: none")
        } else {
            write!(f, " | sends: ")?;
            for (idx, envelope) in self.emitted.iter().enumerate() {
                if idx > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{envelope}")?;
            }
            Ok(())
        }
    }
}
