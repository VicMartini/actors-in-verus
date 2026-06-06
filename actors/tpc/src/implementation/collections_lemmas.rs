use vstd::prelude::*;

verus! {

pub proof fn lemma_constant_prefix_map_insert<K, V>(items: Seq<K>, i: int, value: V)
    requires
        0 <= i < items.len(),
    ensures
        Map::new(
            |k: K| items.take(i + 1).contains(k),
            |k: K| value,
        ) == Map::new(
            |k: K| items.take(i).contains(k),
            |k: K| value,
        ).insert(items[i], value),
{
    items.lemma_take_succ_push(i);
    let item = items[i];
    let prefix = Map::new(
        |k: K| items.take(i).contains(k),
        |k: K| value,
    );
    let expected = Map::new(
        |k: K| items.take(i + 1).contains(k),
        |k: K| value,
    );

    assert(expected == prefix.insert(item, value)) by {
        assert forall|k: K|
            #[trigger] expected.contains_key(k)
            implies prefix.insert(item, value).contains_key(k) by {
            if expected.contains_key(k) {
                assert(items.take(i + 1) == items.take(i).push(item));
                assert(items.take(i).contains(k) || k == item);
            }
        }

        assert forall|k: K|
            #[trigger] prefix.insert(item, value).contains_key(k)
            implies expected.contains_key(k) by {
            if prefix.insert(item, value).contains_key(k) {
                assert(items.take(i + 1) == items.take(i).push(item));
                if prefix.contains_key(k) {
                    assert(items.take(i).contains(k));
                    assert(items.take(i + 1).contains(k));
                } else {
                    assert(k == item);
                    assert(items.take(i + 1)[i] == item);
                    assert(items.take(i + 1).contains(item));
                }
                assert(expected.contains_key(k));
            }
        }

        assert forall|k: K|
            #[trigger] expected.contains_key(k)
            implies expected[k] == prefix.insert(item, value)[k] by {
            assert(expected[k] == value);
        }
    }
}

}
