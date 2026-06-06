# Tpc TLA+

This TLA+ model mirrors the Verus TPC spec in:

- `/Users/vmartini/Documents/actors-in-verus/actors/tpc/src/spec/coordinator.rs`
- `/Users/vmartini/Documents/actors-in-verus/actors/tpc/src/spec/participant.rs`
- `/Users/vmartini/Documents/actors-in-verus/actors/tpc/src/spec/cluster.rs`

Alignment points:

- system state is split into `coordinator`, `participants`, and `network`
- `CoordinatorReceive` and `ParticipantReceive` follow the same cases as the
  Verus actor specs
- `network` is a set of `(dst, msg)` packets
- actor steps add their effects into the network and do not remove the invoked
  packet, matching the current Verus cluster semantics
- the checked invariants mirror the current Verus safety structure:
  `MessageInv`, `ProtocolInv`, `DecisionInv`, and `Safety`

Run TLC with:

```sh
java -cp ../endive/tla2tools-checkall.jar tlc2.TLC actors/tpc/tla/Tpc.tla -config actors/tpc/tla/Tpc.cfg
```

The sample instance is currently fixed in `Tpc.tla`:

- coordinator id `0`
- participants `<<1, 2, 3>>`
- preferences `[1 |-> "Yes", 2 |-> "Yes", 3 |-> "No"]`

If you want a different instance, edit `CoordinatorId`, `ParticipantOrder`, and
`Preference` in the module.
