use crate::{ActorID, Message, NetworkMessage};

use super::{Harness, RingSystem, RuntimeDeliveryRecord, RuntimeEnvelope};

pub struct Runtime {
    harness: Harness<RingSystem>,
}

impl Runtime {
    pub fn from_ring(ring: &[ActorID]) -> Self {
        Self {
            harness: Harness::new(RingSystem::from_ring(ring)),
        }
    }

    pub fn start_election(&mut self, id: ActorID) {
        self.enqueue(id, Message::StartElection);
    }

    pub fn enqueue(&mut self, dst: ActorID, msg: Message) {
        self.harness.enqueue(dst, NetworkMessage::Node(msg));
    }

    pub fn enqueue_network(&mut self, dst: ActorID, msg: NetworkMessage) {
        self.harness.enqueue(dst, msg);
    }

    pub fn deliver_next(&mut self) -> Option<&RuntimeDeliveryRecord> {
        self.harness.deliver_next()
    }

    pub fn run_until_idle(&mut self, max_steps: usize) {
        self.harness.run_until_idle(max_steps);
    }

    pub fn pending_messages(&self) -> impl Iterator<Item = &RuntimeEnvelope> {
        self.harness.pending_messages()
    }

    pub fn trace(&self) -> &[RuntimeDeliveryRecord] {
        self.harness.trace()
    }

    pub fn leaders(&self) -> Vec<ActorID> {
        self.harness.system().leaders()
    }

    pub fn nodes(&self) -> impl Iterator<Item = super::NodeSnapshot> + '_ {
        self.harness.system().nodes()
    }
}
