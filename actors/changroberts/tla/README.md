# RingLeader TLA+

This TLA+ model mirrors the Verus Chang-Roberts spec in
`/Users/vmartini/Documents/actors-in-verus/actors/changroberts/src/spec.rs`.

Alignment points:

- `nodes` is a function from node id to `[id, phase, successor]`
- `network` is a set of `(dst, msg)` packets
- `NodeReceive` follows the same cases as `Node::receive`
- `SystemNextBy` has the same two step forms:
  - inject `StartElection`
  - invoke a queued packet
- invoking a packet does not remove it from `network`; this is deliberate and
  matches the current Verus cluster spec

Run TLC with:

```sh
java -cp ../endive/tla2tools-checkall.jar tlc2.TLC actors/changroberts/tla/RingLeader.tla -config actors/changroberts/tla/RingLeader.cfg
```

The sample ring is currently fixed in `RingLeader.tla` as `<<1, 3, 2, 4>>`.
If you want a different ring, edit the `Ring == ...` definition in the module.
