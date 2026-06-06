use std::collections::BTreeMap;

use crate::{
    Acceptor, AcceptorConfig, Actor, NetworkMessage, Proposer, ProposerConfig,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Envelope {
    pub dst: u32,
    pub msg: NetworkMessage,
}

#[derive(Clone, PartialEq, Eq)]
pub struct DeliveryRecord {
    pub delivered: Envelope,
    pub emitted: Vec<Envelope>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DispatchError {
    UnknownProposer(u32),
    UnknownAcceptor(u32),
}

pub struct ActorRegistry {
    proposers: BTreeMap<u32, Proposer>,
    acceptors: BTreeMap<u32, Acceptor>,
}

impl ActorRegistry {
    pub fn new(proposers: Vec<ProposerConfig>, acceptors: Vec<AcceptorConfig>) -> Self {
        let mut proposer_map = BTreeMap::new();
        for proposer in proposers {
            let prev = proposer_map.insert(proposer.id, <Proposer as Actor>::new(proposer));
            assert!(prev.is_none(), "duplicate proposer id");
        }

        let mut acceptor_map = BTreeMap::new();
        for acceptor in acceptors {
            let prev = acceptor_map.insert(acceptor.id, <Acceptor as Actor>::new(acceptor));
            assert!(prev.is_none(), "duplicate acceptor id");
        }

        Self { proposers: proposer_map, acceptors: acceptor_map }
    }

    pub fn proposer(&self, id: u32) -> Option<&Proposer> {
        self.proposers.get(&id)
    }

    pub fn acceptor(&self, id: u32) -> Option<&Acceptor> {
        self.acceptors.get(&id)
    }

    pub fn proposers(&self) -> impl Iterator<Item = &Proposer> {
        self.proposers.values()
    }

    pub fn acceptors(&self) -> impl Iterator<Item = &Acceptor> {
        self.acceptors.values()
    }

    pub fn dispatch(&mut self, envelope: Envelope) -> Result<Vec<Envelope>, DispatchError> {
        let mut ctx = crate::Context::new();

        match envelope.msg {
            NetworkMessage::Proposer(message) => {
                let proposer = match self.proposers.get_mut(&envelope.dst) {
                    Some(proposer) => proposer,
                    None => return Err(DispatchError::UnknownProposer(envelope.dst)),
                };
                <Proposer as Actor>::receive(proposer, message, &mut ctx);
            }
            NetworkMessage::Acceptor(message) => {
                let acceptor = match self.acceptors.get_mut(&envelope.dst) {
                    Some(acceptor) => acceptor,
                    None => return Err(DispatchError::UnknownAcceptor(envelope.dst)),
                };
                <Acceptor as Actor>::receive(acceptor, message, &mut ctx);
            }
        }

        Ok(ctx
            .into_outbox()
            .into_iter()
            .map(|(dst, msg)| Envelope { dst, msg })
            .collect())
    }
}
