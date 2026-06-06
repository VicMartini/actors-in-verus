pub mod implementation;
pub mod runtime;
pub mod safety;
pub mod spec;

pub mod actors {
    pub use crate::implementation::{
        Coordinator, CoordinatorConfig, Participant, ParticipantConfig,
    };
}

pub mod protocol {
    pub use crate::implementation::{
        CoordinatorMessage, CoordinatorPhase, HostId, NetworkMessage, ParticipantMessage,
        ParticipantPhase, VotePreference,
    };
}

pub mod transport {
    pub use crate::implementation::{Actor, ActorRef, ActorRefs, Context, WireMessage};
}

pub use actors::{Coordinator, CoordinatorConfig, Participant, ParticipantConfig};
pub use protocol::{
    CoordinatorMessage, CoordinatorPhase, HostId, NetworkMessage, ParticipantMessage,
    ParticipantPhase, VotePreference,
};
pub(crate) use transport::{Actor, ActorRef, ActorRefs, Context, WireMessage};
