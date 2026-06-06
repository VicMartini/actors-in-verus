use vstd::prelude::*;

verus! {
broadcast use vstd::seq_lib::group_seq_properties;

use crate::implementation::{ActorRef, ActorRefs, NetworkMessage, WireMessage};

pub struct Context {
    pub outbox: Vec<(u32, NetworkMessage)>,
    pub sent: Ghost<Seq<crate::spec::Effect>>,
}

impl View for Context {
    type V = Seq<crate::spec::Effect>;

    closed spec fn view(&self) -> Self::V {
        self.sent@
    }
}

impl Context {
    #[verifier::external_body]
    pub fn new() -> (ctx: Self)
        ensures
            ctx@ == Seq::<crate::spec::Effect>::empty(),
    {
        Self { outbox: Vec::new(), sent: Ghost(Seq::<crate::spec::Effect>::empty()) }
    }

    #[verifier::external_body]
    fn send_host<M: WireMessage>(&mut self, dst: u32, msg: M)
        ensures
            self@ =~= old(self)@.push((dst, M::to_spec_message(msg@))),
    {
        let network_msg = msg.into_network();
        self.outbox.push((dst, network_msg));
    }

    pub fn send<M: WireMessage>(&mut self, dst: ActorRef<M>, msg: M)
        ensures
            self@ =~= old(self)@.push((dst.id_view(), M::to_spec_message(msg@))),
    {
        self.send_host(dst.id(), msg);
    }

    pub fn broadcast<M: WireMessage>(&mut self, recipients: &ActorRefs<M>, msg: M)
        ensures
            self@ =~= old(self)@ + recipients@.map_values(|id: u32| (id, M::to_spec_message(msg@))),
    {
        let mut i = 0usize;
        while i < recipients.len()
            invariant
                0 <= i <= recipients@.len(),
                self@ =~= old(self)@ + recipients@.take(i as int).map_values(|id: u32| (id, M::to_spec_message(msg@))),
            decreases recipients@.len() - i
        {
            proof {
                lemma_broadcast_take_succ::<M>(recipients@, msg@, i as int);
            }
            let ghost prev = self@;
            let id = recipients.id_at(i);
            self.send_host(id, msg);
            proof {
                assert(prev =~= old(self)@ + recipients@.take(i as int).map_values(|id: u32| (id, M::to_spec_message(msg@))));
                assert(self@ =~= prev.push((id, M::to_spec_message(msg@))));
                assert(self@ =~= old(self)@ + recipients@.take((i + 1) as int).map_values(|id: u32| (id, M::to_spec_message(msg@))));
            }
            i += 1;
        }
    }

    pub fn into_outbox(self) -> Vec<(u32, NetworkMessage)> {
        self.outbox
    }
}

proof fn lemma_broadcast_take_succ<M: WireMessage>(recipients: Seq<u32>, msg: M::V, i: int)
    requires
        0 <= i < recipients.len(),
    ensures
        recipients.take(i + 1).map_values(|id: u32| (id, M::to_spec_message(msg)))
            =~= recipients.take(i).map_values(|id: u32| (id, M::to_spec_message(msg))).push((
                recipients[i],
                M::to_spec_message(msg),
            )),
{
    recipients.lemma_map_take_succ(|id: u32| (id, M::to_spec_message(msg)), i);
}

}
