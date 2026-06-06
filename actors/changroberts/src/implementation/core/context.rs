use vstd::prelude::*;

verus! {

use crate::implementation::{ActorID, ActorRef, NetworkMessage, WireMessage};
use crate::spec::Effect;

pub struct Context {
    pub outbox: Vec<(ActorID, NetworkMessage)>,
    pub sent: Ghost<Seq<Effect>>,
}

impl View for Context {
    type V = Seq<Effect>;

    closed spec fn view(&self) -> Seq<Effect> {
        self.sent@
    }
}

impl Context {
    #[verifier::external_body]
    pub fn new() -> (ctx: Self)
        ensures
            ctx@ == Seq::<Effect>::empty(),
    {
        Self { outbox: Vec::new(), sent: Ghost(Seq::<Effect>::empty()) }
    }

    #[verifier::external_body]
    fn send_host<M: WireMessage>(&mut self, dst: ActorID, message: M)
        ensures
            self@ == old(self)@.push((dst as int, M::to_spec_message(message@))),
    {
        let network_message = message.into_network();
        self.outbox.push((dst, network_message));
    }

    pub fn send<M: WireMessage>(&mut self, dst: ActorRef<M>, message: M)
        ensures
            self@ == old(self)@.push((dst@, M::to_spec_message(message@))),
    {
        self.send_host(dst.id(), message);
    }

    pub fn into_outbox(self) -> Vec<(ActorID, NetworkMessage)> {
        self.outbox
    }
}

}
