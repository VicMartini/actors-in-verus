use std::fmt;

use super::{DeliveryRecord, DispatchError, Envelope};
use crate::{AcceptorMsg, Ballot, NetworkMessage, ProposerMsg, ValBal};

impl fmt::Display for DispatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DispatchError::UnknownProposer(dst) => write!(f, "unknown proposer {}", dst),
            DispatchError::UnknownAcceptor(dst) => write!(f, "unknown acceptor {}", dst),
        }
    }
}

impl fmt::Display for Ballot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}", self.round, self.proposer)
    }
}

impl fmt::Display for ValBal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ValBal(v={}, b={})", self.v, self.b)
    }
}

impl fmt::Display for ProposerMsg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProposerMsg::ClientRequest(v) => write!(f, "ClientRequest({v})"),
            ProposerMsg::Promise(bal, acc, Some(vb)) => {
                write!(f, "Promise(bal={bal}, acc={acc}, accepted={vb})")
            }
            ProposerMsg::Promise(bal, acc, None) => {
                write!(f, "Promise(bal={bal}, acc={acc}, accepted=None)")
            }
        }
    }
}

impl fmt::Display for AcceptorMsg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AcceptorMsg::Prepare(from, bal) => write!(f, "Prepare(from={from}, bal={bal})"),
            AcceptorMsg::Propose(bal, value) => write!(f, "Propose(bal={bal}, value={value})"),
        }
    }
}

impl fmt::Display for NetworkMessage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NetworkMessage::Proposer(msg) => write!(f, "Proposer::{msg}"),
            NetworkMessage::Acceptor(msg) => write!(f, "Acceptor::{msg}"),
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
