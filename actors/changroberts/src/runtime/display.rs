use std::fmt;

use crate::{Message, NetworkMessage, NodePhase};

use super::{DeliveryRecord, Envelope, NodeSnapshot};

impl fmt::Display for Message {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Message::StartElection => write!(f, "StartElection"),
            Message::Candidate(id) => write!(f, "Candidate({id})"),
        }
    }
}

impl fmt::Display for NetworkMessage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NetworkMessage::Node(msg) => write!(f, "{msg}"),
        }
    }
}

impl fmt::Display for NodePhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NodePhase::Follower => write!(f, "Follower"),
            NodePhase::Leader => write!(f, "Leader"),
        }
    }
}

impl<Id, Msg> fmt::Display for Envelope<Id, Msg>
where
    Id: fmt::Display,
    Msg: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "to {}: {}", self.dst, self.msg)
    }
}

impl fmt::Display for NodeSnapshot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "node {} [phase={}, successor={}]",
            self.id, self.phase, self.successor
        )
    }
}

impl<Id, Msg, Snapshot> fmt::Display for DeliveryRecord<Id, Msg, Snapshot>
where
    Id: fmt::Display,
    Msg: fmt::Display,
    Snapshot: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "deliver {} | before: {} | after: {}",
            self.delivered, self.before, self.after
        )?;
        if self.emitted.is_empty() {
            write!(f, " | sends: none")?;
        } else {
            write!(f, " | sends: ")?;
            for (idx, envelope) in self.emitted.iter().enumerate() {
                if idx > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{envelope}")?;
            }
        }
        Ok(())
    }
}
