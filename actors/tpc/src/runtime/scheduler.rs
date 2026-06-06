use std::collections::VecDeque;

use super::{ActorRegistry, DeliveryRecord, DispatchError, Envelope};
use crate::{HostId, NetworkMessage};

pub struct Runtime {
    registry: ActorRegistry,
    mailbox: VecDeque<Envelope>,
}

impl Runtime {
    pub fn new(registry: ActorRegistry) -> Self {
        Self { registry, mailbox: VecDeque::new() }
    }

    pub fn registry(&self) -> &ActorRegistry {
        &self.registry
    }

    pub fn enqueue(&mut self, dst: HostId, msg: NetworkMessage) {
        self.mailbox.push_back(Envelope { dst, msg });
    }

    pub fn deliver_next(&mut self) -> Result<Option<DeliveryRecord>, DispatchError> {
        let envelope = match self.mailbox.pop_front() {
            Some(envelope) => envelope,
            None => return Ok(None),
        };

        let emitted = self.registry.dispatch(envelope)?;
        self.mailbox.extend(emitted.iter().copied());
        Ok(Some(DeliveryRecord { delivered: envelope, emitted }))
    }

    pub fn run_until_idle(&mut self, max_steps: usize) -> Result<(), DispatchError> {
        for _ in 0..max_steps {
            if self.deliver_next()?.is_none() {
                return Ok(());
            }
        }
        Ok(())
    }

    pub fn pending_messages(&self) -> impl Iterator<Item = &Envelope> {
        self.mailbox.iter()
    }
}
