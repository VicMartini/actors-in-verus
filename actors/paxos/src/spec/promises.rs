use vstd::prelude::*;

verus! {

use crate::{AcceptorId, Ballot, Value};

pub ghost struct Promises {
    pub received_promises: Set<AcceptorId>,
    pub current_value: Value,
    pub highest_heard_ballot: Option<Ballot>,
}

impl Promises {
    pub open spec fn with_current_value(self, v: Value) -> Promises {
        Promises { current_value: v, ..self }
    }

    pub open spec fn can_record(self, acc: AcceptorId) -> bool {
        !self.received_promises.contains(acc)
    }

    pub open spec fn record(self, acc: AcceptorId, vb_opt: Option<super::ValBal>) -> Promises {
        let heard_newer = match (self.highest_heard_ballot, vb_opt) {
            (Some(old), Some(vb)) => super::ballot_le(old, vb.b),
            (None, Some(vb)) => true,
            (_, None) => false,
        };
        let current_value = match vb_opt {
            Some(vb) => if heard_newer { vb.v } else { self.current_value },
            None => self.current_value,
        };
        let highest_heard_ballot = match vb_opt {
            Some(vb) => if heard_newer { Some(vb.b) } else { self.highest_heard_ballot },
            None => self.highest_heard_ballot,
        };
        Promises {
            received_promises: self.received_promises.insert(acc),
            current_value,
            highest_heard_ballot,
        }
    }

    pub open spec fn has_quorum(self, f: nat) -> bool {
        super::proposer::has_quorum(f, self.received_promises)
    }
}

}
