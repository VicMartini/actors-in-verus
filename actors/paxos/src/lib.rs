pub mod implementation;
pub mod runtime;
pub mod safety;
pub mod spec;

pub mod actors {
    pub use crate::implementation::{Acceptor, AcceptorConfig, Proposer, ProposerConfig};
}

pub mod protocol {
    pub use crate::implementation::{
        AcceptorId, AcceptorMsg, Ballot, NetworkMessage, ProposerId, ProposerMsg, ValBal, Value,
    };
}

pub mod transport {
    pub use crate::implementation::{Actor, ActorRef, ActorRefs, Context, WireMessage};
}

pub use actors::{Acceptor, AcceptorConfig, Proposer, ProposerConfig};
pub use protocol::{AcceptorId, AcceptorMsg, Ballot, NetworkMessage, ProposerId, ProposerMsg, ValBal, Value};
pub(crate) use transport::{Actor, ActorRef, ActorRefs, Context, WireMessage};
