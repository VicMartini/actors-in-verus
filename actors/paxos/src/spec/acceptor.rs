use vstd::prelude::*;

verus! {

use crate::{AcceptorId, Ballot};

#[allow(unused_imports)]
use super::{AcceptorMsg, ActorSpec, Effect, Message, ProposerMsg, ValBal};

pub struct AcceptorConfig {
    pub id: AcceptorId,
}

pub struct Acceptor {
    pub id: AcceptorId,
    pub promised: Option<Ballot>,
    pub accepted: Option<ValBal>,
}

pub open spec fn acceptor_state(o: (Acceptor, Seq<Effect>)) -> Acceptor {
    o.0
}

pub open spec fn acceptor_effects(o: (Acceptor, Seq<Effect>)) -> Seq<Effect> {
    o.1
}

impl ActorSpec for Acceptor {
    type Config = AcceptorConfig;
    type Message = AcceptorMsg;
    type Effect = Effect;

    open spec fn init(config: Self::Config) -> Self {
        Self {
            id: config.id,
            promised: None,
            accepted: None,
        }
    }

    open spec fn receive(pre: Self, message: Self::Message) -> (Self, Seq<Effect>) {
        match message {
            AcceptorMsg::Prepare(from, bal) => {
                if pre.promised.is_none() || super::ballot_lt(pre.promised.unwrap(), bal) {
                    (
                        Acceptor { promised: Some(bal), ..pre },
                        seq![(
                            from,
                            Message::Proposer(ProposerMsg::Promise(bal, pre.id, pre.accepted)),
                        )],
                    )
                } else {
                    (pre, Seq::<Effect>::empty())
                }
            }
            AcceptorMsg::Propose(bal, val) => {
                if pre.promised.is_none() || super::ballot_le(pre.promised.unwrap(), bal) {
                    let vb = ValBal { v: val, b: bal };
                    (
                        Acceptor { promised: Some(bal), accepted: Some(vb), ..pre },
                        Seq::<Effect>::empty(),
                    )
                } else {
                    (pre, Seq::<Effect>::empty())
                }
            }
        }
    }
}

}
