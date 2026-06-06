use vstd::prelude::*;

verus! {

#[allow(unused_imports)]
use crate::spec::*;
#[allow(unused_imports)]
use crate::Ballot;

pub proof fn ballot_lt_implies_le(a: Ballot, b: Ballot)
    requires
        ballot_lt(a, b),
    ensures
        ballot_le(a, b),
{
}

pub proof fn ballot_lt_irrefl(a: Ballot)
    ensures
        !ballot_lt(a, a),
{
}

pub proof fn ballot_lt_next(a: Ballot)
    requires
        a.round < u32::MAX,
    ensures
        ballot_lt(a, crate::spec::proposer::ballot_next(a)),
{
}

pub proof fn ballot_le_trans(a: Ballot, b: Ballot, c: Ballot)
    requires
        ballot_le(a, b),
        ballot_le(b, c),
    ensures
        ballot_le(a, c),
{
    if a == b || b == c {
    } else {
        assert(ballot_lt(a, b));
        assert(ballot_lt(b, c));
        if a.round < b.round {
            if b.round < c.round {
                assert(a.round < c.round);
            } else {
                assert(b.round == c.round);
                assert(a.round < c.round);
            }
        } else {
            assert(a.round == b.round);
            assert(a.proposer < b.proposer);
            if b.round < c.round {
                assert(a.round < c.round);
            } else {
                assert(b.round == c.round);
                assert(a.round == c.round);
                assert(b.proposer < c.proposer);
                assert(a.proposer < c.proposer);
            }
        }
        assert(ballot_lt(a, c));
    }
}

pub proof fn ballot_le_lt_trans(a: Ballot, b: Ballot, c: Ballot)
    requires
        ballot_le(a, b),
        ballot_lt(b, c),
    ensures
        ballot_lt(a, c),
{
    if a == b {
    } else {
        assert(ballot_lt(a, b));
        if a.round < b.round {
            if b.round < c.round {
                assert(a.round < c.round);
            } else {
                assert(b.round == c.round);
                assert(a.round < c.round);
            }
        } else {
            assert(a.round == b.round);
            assert(a.proposer < b.proposer);
            if b.round < c.round {
                assert(a.round < c.round);
            } else {
                assert(b.round == c.round);
                assert(a.round == c.round);
                assert(b.proposer < c.proposer);
                assert(a.proposer < c.proposer);
            }
        }
    }
}

}
