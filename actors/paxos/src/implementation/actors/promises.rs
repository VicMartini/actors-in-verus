use vstd::hash_set::HashSetWithView;
use vstd::prelude::*;

verus! {

use crate::implementation::{AcceptorId, Ballot, ValBal, Value};

#[verifier::ext_equal]
pub struct Promises {
    received_promises: HashSetWithView<AcceptorId>,
    current_value: Value,
    highest_heard_ballot: Option<Ballot>,
}

impl View for Promises {
    type V = crate::spec::Promises;

    closed spec fn view(&self) -> Self::V {
        crate::spec::Promises {
            received_promises: self.received_promises@,
            current_value: self.current_value,
            highest_heard_ballot: self.highest_heard_ballot,
        }
    }
}

impl Promises {
    pub fn new(initial_value: Value) -> (promises: Self)
        ensures
            promises@ == (crate::spec::Promises {
                received_promises: Set::<AcceptorId>::empty(),
                current_value: initial_value,
                highest_heard_ballot: None,
            }),
    {
        Self {
            received_promises: HashSetWithView::new(),
            current_value: initial_value,
            highest_heard_ballot: None,
        }
    }

    pub fn can_record(&self, acc: AcceptorId) -> (ok: bool)
        ensures
            ok == self@.can_record(acc),
    {
        !self.received_promises.contains(&acc)
    }

    pub fn set_current_value(&mut self, v: Value)
        ensures
            self@ == old(self)@.with_current_value(v),
    {
        self.current_value = v;
    }

    pub fn record(&mut self, acc: AcceptorId, vb_opt: Option<ValBal>)
        requires
            old(self)@.can_record(acc),
        ensures
            self@ == old(self)@.record(
                acc,
                match vb_opt {
                    Some(vb) => Some(vb@),
                    None => None,
                },
            ),
    {
        self.received_promises.insert(acc);
        let heard_newer = match (self.highest_heard_ballot, vb_opt) {
            (Some(old), Some(vb)) => old.le(vb.b),
            (None, Some(_)) => true,
            (_, None) => false,
        };
        match vb_opt {
            Some(vb) => {
                if heard_newer {
                    self.current_value = vb.v;
                    self.highest_heard_ballot = Some(vb.b);
                }
            }
            None => {}
        }
    }

    pub fn has_quorum(&self, f: usize) -> (ok: bool)
        ensures
            ok == self@.has_quorum(f as nat),
    {
        self.received_promises.len() > f
    }

    pub fn len(&self) -> (len: usize)
        ensures
            len == self@.received_promises.len(),
    {
        self.received_promises.len()
    }

    pub fn proposal_value(&self) -> (value: Value)
        ensures
            value == self@.current_value,
    {
        self.current_value
    }

    pub fn highest_heard_ballot(&self) -> (ballot: Option<Ballot>)
        ensures
            ballot == self@.highest_heard_ballot,
    {
        self.highest_heard_ballot
    }
}

}
