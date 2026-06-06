use crate::spec;
use vstd::prelude::*;

verus! {

use crate::implementation::{AcceptorId, AcceptorMsg, Actor, ActorRef, Ballot, Context, ProposerMsg, ValBal};

pub struct AcceptorConfig {
    pub id: AcceptorId,
}

pub struct Acceptor {
    pub id: AcceptorId,
    pub promised: Option<Ballot>,
    pub accepted: Option<ValBal>,
}

impl View for AcceptorConfig {
    type V = spec::AcceptorConfig;

    open spec fn view(&self) -> Self::V {
        spec::AcceptorConfig { id: self.id }
    }
}

impl View for Acceptor {
    type V = spec::Acceptor;

    open spec fn view(&self) -> Self::V {
        spec::Acceptor {
            id: self.id,
            promised: self.promised,
            accepted: match self.accepted {
                Some(vb) => Some(vb@),
                None => None,
            },
        }
    }
}

impl Acceptor {
    pub fn id(&self) -> AcceptorId {
        self.id
    }

    pub fn promised(&self) -> Option<Ballot> {
        self.promised
    }

    pub fn accepted(&self) -> Option<ValBal> {
        self.accepted
    }
}

impl Actor for Acceptor {
    type Config = AcceptorConfig;
    type Message = AcceptorMsg;

    fn new(config: Self::Config) -> Self {
        Self {
            id: config.id,
            promised: None,
            accepted: None,
        }
    }

    fn receive(&mut self, message: Self::Message, ctx: &mut Context) {
        match message {
            AcceptorMsg::Prepare(from, bal) => {
                if self.promised.is_none() || self.promised.unwrap().lt(bal) {
                    self.promised = Some(bal);
                    ctx.send(
                        ActorRef::new(from),
                        ProposerMsg::Promise(bal, self.id, self.accepted),
                    );
                }
            }
            AcceptorMsg::Propose(bal, val) => {
                if self.promised.is_none() || self.promised.unwrap().le(bal) {
                    let vb = ValBal { v: val, b: bal };
                    self.promised = Some(bal);
                    self.accepted = Some(vb);
                }
            }
        }
    }
}

}
