use vstd::prelude::*;

verus! {

pub trait ActorSpec: Sized {
    type Config;
    type Message;
    type Effect;

    spec fn init(config: Self::Config) -> Self;

    spec fn receive(pre: Self, message: Self::Message) -> (Self, Seq<Self::Effect>);
}

pub trait ClusterSpec
    where Self: Sized
{
    type Id;
    type Message;
    type Effect;
    type State;
    type Topology;
    type Action;

    spec fn init(s: Self::State) -> bool;

    spec fn topology_wf(s: Self::State, topology: Self::Topology) -> bool;

    spec fn next_by(pre: Self::State, post: Self::State, action: Self::Action) -> bool;

    open spec fn next(pre: Self::State, post: Self::State) -> bool {
        exists|action: Self::Action| Self::next_by(pre, post, action)
    }
}

}
