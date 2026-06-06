use vstd::prelude::*;

verus! {

use crate::implementation::{Actor, ActorID, ActorRef, Context, Message, NodePhase};
use crate::spec;

#[derive(Copy, Clone)]
pub struct Config {
    pub id: ActorID,
    pub successor: ActorID,
}

#[derive(Copy, Clone)]
pub struct RingMember {
    pub id: ActorID,
    pub successor: ActorRef<Message>,
    pub phase: NodePhase,
}

impl RingMember {
    pub fn id(&self) -> ActorID {
        self.id
    }

    pub fn successor(&self) -> ActorID {
        self.successor.id()
    }

    pub fn phase(&self) -> NodePhase {
        self.phase
    }
}

impl View for Config {
    type V = spec::SpecConfig;

    closed spec fn view(&self) -> spec::SpecConfig {
        spec::SpecConfig {
            id: self.id as int,
            successor: self.successor as int,
        }
    }
}

impl View for RingMember {
    type V = spec::Node;

    closed spec fn view(&self) -> spec::Node {
        spec::Node {
            id: self.id as int,
            successor: self.successor@,
            phase: match self.phase {
                NodePhase::Follower => spec::NodePhase::Follower,
                NodePhase::Leader => spec::NodePhase::Leader,
            },
        }
    }
}

impl Actor for RingMember {
    type Config = Config;
    type Message = Message;

    fn new(config: Self::Config) -> Self {
        Self { id: config.id, successor: ActorRef::new(config.successor), phase: NodePhase::Follower }
    }

    fn receive(&mut self, message: Self::Message, ctx: &mut Context) {
        match message {
            Message::StartElection => {
                match self.phase {
                    NodePhase::Follower => {
                        ctx.send(self.successor, Message::Candidate(self.id));
                    }
                    NodePhase::Leader => {}
                }
            }
            Message::Candidate(candidate) => {
                match self.phase {
                    NodePhase::Follower => {
                        if candidate < self.id {
                            return;
                        }
                        if candidate > self.id {
                            ctx.send(self.successor, Message::Candidate(candidate));
                            return;
                        }
                        self.phase = NodePhase::Leader;
                    }
                    NodePhase::Leader => {}
                }
            }
        }
    }
}

}
