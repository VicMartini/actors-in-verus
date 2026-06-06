use core::marker::PhantomData;
use vstd::prelude::*;

verus! {

broadcast use {vstd::multiset::group_multiset_axioms, vstd::seq::group_seq_axioms, vstd::set::group_set_axioms};

#[allow(unused_imports)]
use crate::spec::ActorSpec;
use crate::implementation::{Context, NetworkMessage};
use crate::spec;
use crate::spec::Effect;

pub type ActorID = u32;

#[verifier::reject_recursive_types(M)]
pub struct ActorRef<M> {
    id: ActorID,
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
    pub fn new(id: ActorID) -> (actor_ref: Self)
        ensures
            actor_ref@ == id as int,
    {
        Self { id, marker: PhantomData }
    }

    pub fn id(&self) -> (id: ActorID)
        ensures
            id as int == self@,
    {
        self.id
    }
}

impl<M> View for ActorRef<M> {
    type V = int;

    closed spec fn view(&self) -> Self::V {
        self.id as int
    }
}

pub trait WireMessage: View + Copy {
    spec fn to_spec_message(msg: Self::V) -> crate::spec::Message;

    fn into_network(self) -> (msg: NetworkMessage)
        ensures
            msg@ == Self::to_spec_message(self@);
}

pub trait Actor: View + Sized {
    type Config: View;
    type Message: View;

    open spec fn wf(&self) -> bool {
        true
    }

    open spec fn step_refines(
        pre: Self::V,
        post: Self::V,
        message: <Self::Message as View>::V,
        old_effects: Seq<Effect>,
        new_effects: Seq<Effect>,
    ) -> bool
        where
            Self::V: spec::ActorSpec<Message = <Self::Message as View>::V, Effect = Effect>,
    {
        let (expected_post, expected_effects) =
            <Self::V as spec::ActorSpec>::receive(pre, message);
        expected_post == post && new_effects =~= old_effects + expected_effects
    }

    open spec fn init_refines(
        config: <Self::Config as View>::V,
        state: Self::V,
    ) -> bool
        where
            Self::V: spec::ActorSpec<Config = <Self::Config as View>::V>,
    {
        state == <Self::V as spec::ActorSpec>::init(config)
    }

    fn new(config: Self::Config) -> (actor: Self)
        where
            Self::V: spec::ActorSpec<Config = <Self::Config as View>::V>,
        ensures
            actor.wf(),
            Self::init_refines(config@, actor@);

    fn receive(&mut self, message: Self::Message, transport: &mut Context)
        where
            Self::V: spec::ActorSpec<Message = <Self::Message as View>::V, Effect = Effect>,
        requires
            old(self).wf(),
        ensures
            self.wf(),
            Self::step_refines(old(self)@, self@, message@, old(transport)@, transport@);
}

}
