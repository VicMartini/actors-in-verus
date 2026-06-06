use crate::spec::Effect;
use core::marker::PhantomData;
use vstd::prelude::*;

verus! {

use crate::implementation::{HostId, NetworkMessage};

#[verifier::reject_recursive_types(M)]
pub struct ActorRef<M> {
    id: HostId,
    marker: PhantomData<M>,
}

impl<M> Clone for ActorRef<M> {
    #[verifier::external_body]
    fn clone(&self) -> Self {
        Self { id: self.id, marker: PhantomData }
    }
}

impl<M> Copy for ActorRef<M> {}

impl<M> ActorRef<M> {
    pub fn new(id: HostId) -> (actor_ref: Self)
        ensures
            actor_ref.id_view() == id,
    {
        Self { id, marker: PhantomData }
    }

    pub fn id(&self) -> (id: HostId)
        ensures
            id == self.id_view(),
    {
        self.id
    }

    pub closed spec fn id_view(&self) -> HostId {
        self.id
    }
}

impl<M> View for ActorRef<M> {
    type V = HostId;

    closed spec fn view(&self) -> Self::V {
        self.id
    }
}

#[verifier::reject_recursive_types(M)]
pub struct ActorRefs<M> {
    ids: Vec<HostId>,
    marker: PhantomData<M>,
}

impl<M> ActorRefs<M> {
    pub fn new(ids: Vec<HostId>) -> (actor_refs: Self)
        ensures
            actor_refs@ == ids@,
    {
        Self { ids, marker: PhantomData }
    }

    pub fn len(&self) -> (len: usize)
        ensures
            len == self@.len(),
    {
        self.ids.len()
    }

    pub fn id_at(&self, i: usize) -> (id: HostId)
        requires
            i < self@.len(),
        ensures
            id == self@[i as int],
    {
        self.ids[i]
    }
}

impl<M> View for ActorRefs<M> {
    type V = Seq<HostId>;

    closed spec fn view(&self) -> Self::V {
        self.ids@
    }
}

pub trait WireMessage: View + Copy {
    spec fn to_spec_message(msg: Self::V) -> crate::spec::Message;

    fn into_network(self) -> (msg: NetworkMessage)
        ensures
            msg@ == Self::to_spec_message(self@);
}

pub struct Context {
    pub outbox: Vec<(HostId, NetworkMessage)>,
    pub sent: Ghost<Seq<Effect>>,
}

impl View for Context {
    type V = Seq<Effect>;

    closed spec fn view(&self) -> Self::V {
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
    fn send_host<M: WireMessage>(&mut self, dst: HostId, msg: M)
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

    pub fn broadcast<M: WireMessage>(&mut self, participants: &ActorRefs<M>, msg: M)
        ensures
            self@ =~= old(self)@ + participants@.map_values(|h: HostId| (h, M::to_spec_message(msg@))),
    {
        let mut i = 0usize;
        while i < participants.len()
            invariant
                0 <= i <= participants@.len(),
                self@ =~= old(self)@ + participants@.take(i as int).map_values(|h: HostId| (h, M::to_spec_message(msg@))),
            decreases participants@.len() - i
        {
            proof {
                lemma_broadcast_take_succ::<M>(participants@, msg@, i as int);
            }
            let ghost prev = self@;
            let host = participants.id_at(i);
            self.send_host(host, msg);
            proof {
                assert(prev =~= old(self)@ + participants@.take(i as int).map_values(|h: HostId| (h, M::to_spec_message(msg@))));
                assert(self@ =~= prev.push((host, M::to_spec_message(msg@))));
                assert(self@ =~= old(self)@ + participants@.take((i + 1) as int).map_values(|h: HostId| (h, M::to_spec_message(msg@))));
            }
            i += 1;
        }
    }

    pub fn into_outbox(self) -> Vec<(HostId, NetworkMessage)> {
        self.outbox
    }
}

proof fn lemma_broadcast_take_succ<M: WireMessage>(
    participants: Seq<HostId>,
    msg: M::V,
    i: int,
)
    requires
        0 <= i < participants.len(),
    ensures
        participants.take(i + 1).map_values(|h: HostId| (h, M::to_spec_message(msg)))
            =~= participants.take(i).map_values(|h: HostId| (h, M::to_spec_message(msg))).push((
                participants[i],
                M::to_spec_message(msg),
            )),
{
    participants.lemma_map_take_succ(|h: HostId| (h, M::to_spec_message(msg)), i);
}

}
