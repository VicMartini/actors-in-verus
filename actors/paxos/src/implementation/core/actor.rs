use crate::spec;
use core::marker::PhantomData;
use vstd::prelude::*;

verus! {

use crate::implementation::{Context, NetworkMessage};

#[verifier::reject_recursive_types(M)]
pub struct ActorRef<M> {
    id: u32,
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
    pub fn new(id: u32) -> (actor_ref: Self)
        ensures
            actor_ref.id_view() == id,
    {
        Self { id, marker: PhantomData }
    }

    pub fn id(&self) -> (id: u32)
        ensures
            id == self.id_view(),
    {
        self.id
    }

    pub closed spec fn id_view(&self) -> u32 {
        self.id
    }
}

impl<M> View for ActorRef<M> {
    type V = u32;

    closed spec fn view(&self) -> Self::V {
        self.id
    }
}

#[verifier::reject_recursive_types(M)]
pub struct ActorRefs<M> {
    ids: Vec<u32>,
    marker: PhantomData<M>,
}

impl<M> ActorRefs<M> {
    pub fn new(ids: Vec<u32>) -> (actor_refs: Self)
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

    pub fn id_at(&self, i: usize) -> (id: u32)
        requires
            i < self@.len(),
        ensures
            id == self@[i as int],
    {
        self.ids[i]
    }
}

impl<M> View for ActorRefs<M> {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Self::V {
        self.ids@
    }
}

pub trait WireMessage: View + Copy {
    spec fn to_spec_message(msg: Self::V) -> spec::Message;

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
        old_effects: Seq<spec::Effect>,
        new_effects: Seq<spec::Effect>,
    ) -> bool
        where
            Self::V: spec::ActorSpec<Message = <Self::Message as View>::V, Effect = spec::Effect>,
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

    fn receive(&mut self, message: Self::Message, ctx: &mut Context)
        where
            Self::V: spec::ActorSpec<Message = <Self::Message as View>::V, Effect = spec::Effect>,
        requires
            old(self).wf(),
        ensures
            self.wf(),
            Self::step_refines(old(self)@, self@, message@, old(ctx)@, ctx@),
    ;
}

}
