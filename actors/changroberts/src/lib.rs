pub mod implementation;
pub mod runtime;
pub mod safety;
pub mod spec;

pub mod actors {
    pub use crate::implementation::RingMember;
}

pub mod protocol {
    pub use crate::implementation::{ActorID, Config, Message, NetworkMessage, NodePhase};
}

pub mod transport {
    pub use crate::implementation::{Actor, ActorRef, Context, WireMessage};
}

pub use actors::RingMember;
pub use protocol::{ActorID, Config, Message, NetworkMessage, NodePhase};
pub(crate) use transport::{Actor, ActorRef, Context, WireMessage};
