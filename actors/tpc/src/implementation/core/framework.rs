use vstd::prelude::*;

verus! {

use crate::implementation::Context;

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
        old_effects: Seq<crate::spec::Effect>,
        new_effects: Seq<crate::spec::Effect>,
    ) -> bool
        where
            Self::V: crate::spec::ActorSpec<
                Message = <Self::Message as View>::V,
                Effect = crate::spec::Effect,
            >,
    {
        let (expected_post, expected_effects) =
            <Self::V as crate::spec::ActorSpec>::receive(pre, message);
        expected_post == post && new_effects =~= old_effects + expected_effects
    }

    open spec fn init_refines(
        config: <Self::Config as View>::V,
        state: Self::V,
    ) -> bool
        where
            Self::V: crate::spec::ActorSpec<
                Config = <Self::Config as View>::V,
            >,
    {
        state == <Self::V as crate::spec::ActorSpec>::init(config)
    }

    fn new(config: Self::Config) -> (actor: Self)
        where
            Self::V: crate::spec::ActorSpec<
                Config = <Self::Config as View>::V,
            >,
        ensures
            actor.wf(),
            Self::init_refines(config@, actor@);

    fn receive(&mut self, message: Self::Message, transport: &mut Context)
        where
            Self::V: crate::spec::ActorSpec<
                Message = <Self::Message as View>::V,
                Effect = crate::spec::Effect,
            >,
        requires
            old(self).wf(),
        ensures
            self.wf(),
            Self::step_refines(old(self)@, self@, message@, old(transport)@, transport@);
}

}
