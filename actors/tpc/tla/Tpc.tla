---- MODULE Tpc ----
EXTENDS Naturals, FiniteSets, Sequences, TLC


\* This model is intentionally aligned with the Verus TPC spec in:
\* - `actors/tpc/src/spec/coordinator.rs`
\* - `actors/tpc/src/spec/participant.rs`
\* - `actors/tpc/src/spec/cluster.rs`
\*
\* In particular:
\* - system state is split into `coordinator`, `participants`, and `network`
\* - actor transitions return a post-state plus a sequence of effects
\* - `network` is a monotone set of packets
\* - invoking a queued packet does not remove it from `network`, matching the
\*   current Verus cluster semantics exactly
VARIABLES coordinator, participants, network

CoordinatorId == 0
ParticipantOrder == << 1, 2, 3 >>
ParticipantSet == {ParticipantOrder[i]: i \in 1 .. Len(ParticipantOrder)}
Preference ==
  [id \in ParticipantSet |->
    IF id = 1 THEN "Yes" ELSE IF id = 2 THEN "Yes" ELSE "No"
  ]

InitPhase == "Init"
WaitingPhase == "Waiting"
CommitPhase == "Commit"
AbortPhase == "Abort"

ParticipantInitPhase == "Init"
PreparedPhase == "Prepared"
VotedNoPhase == "VotedNo"
CommittedPhase == "Committed"
AbortedPhase == "Aborted"

PendingVote == "Pending"
YesVote == "Yes"
NoVote == "No"

NoDuplicates(seq) == Cardinality({seq[i]: i \in 1 .. Len(seq)}) = Len(seq)

CStartMsg == [ actor |-> "Coordinator", kind |-> "Start" ]
CVoteYes(id) == [ actor |-> "Coordinator", kind |-> "VoteYes", from |-> id ]
CVoteNo(id) == [ actor |-> "Coordinator", kind |-> "VoteNo", from |-> id ]

PPrepareMsg == [ actor |-> "Participant", kind |-> "Prepare" ]
PCommitMsg == [ actor |-> "Participant", kind |-> "Commit" ]
PAbortMsg == [ actor |-> "Participant", kind |-> "Abort" ]

CoordinatorMessages ==
  { CStartMsg } \cup {CVoteYes(id): id \in ParticipantSet} \cup
    {CVoteNo(id):
      id \in ParticipantSet
    }

ParticipantMessages == { PPrepareMsg, PCommitMsg, PAbortMsg }

EffectsNone == <<>>
EffectsSendToCoordinator(dst, msg) == << << dst, msg >> >>
EffectsSendToParticipant(dst, msg) == << << dst, msg >> >>
EffectsBroadcast(msg) ==
  [i \in 1 .. Len(ParticipantOrder) |-> << ParticipantOrder[i], msg >>
  ]

EffectMessages(effs) == {effs[i]: i \in 1 .. Len(effs)}

ApplyEffects(net, effs) == net \cup EffectMessages(effs)

VotesInit == [id \in ParticipantSet |-> PendingVote]

AllVotesYes(votes) == \A id \in ParticipantSet: votes[id] = YesVote
SomeVoteNo(votes) == \E id \in ParticipantSet: votes[id] = NoVote
AllPending(votes) == \A id \in ParticipantSet: votes[id] = PendingVote

CoordinatorInit ==
  [ id |-> CoordinatorId,
    participants |-> ParticipantOrder,
    phase |-> InitPhase,
    votes |-> VotesInit
  ]

ParticipantInit(id) ==
  [ id |-> id,
    coordinator |-> CoordinatorId,
    preference |-> Preference[id],
    phase |-> ParticipantInitPhase
  ]

CoordinatorReceive(pre, msg) ==
  IF msg.kind = "Start"
  THEN IF pre.phase = InitPhase
    THEN [ post |-> [pre EXCEPT !.phase = WaitingPhase],
        effs |-> EffectsBroadcast(PPrepareMsg)
      ]
    ELSE [ post |-> pre, effs |-> EffectsNone ]
  ELSE IF msg.kind = "VoteYes"
    THEN IF pre.phase = WaitingPhase /\ msg.from \in ParticipantSet /\
          pre.votes[msg.from] = PendingVote
      THEN LET votes1 == [pre.votes EXCEPT ![msg.from] = YesVote]
        IN IF AllVotesYes(votes1)
            THEN [ post |-> [pre EXCEPT !.phase = CommitPhase, !.votes = votes1],
                effs |-> EffectsBroadcast(PCommitMsg)
              ]
            ELSE [ post |-> [pre EXCEPT !.votes = votes1],
                effs |-> EffectsNone
              ]
      ELSE [ post |-> pre, effs |-> EffectsNone ]
    ELSE IF msg.kind = "VoteNo"
      THEN IF pre.phase = WaitingPhase /\ msg.from \in ParticipantSet /\
            pre.votes[msg.from] = PendingVote
        THEN LET votes1 == [pre.votes EXCEPT ![msg.from] = NoVote]
          IN [ post |-> [pre EXCEPT !.phase = AbortPhase, !.votes = votes1],
                effs |-> EffectsBroadcast(PAbortMsg)
              ]
        ELSE [ post |-> pre, effs |-> EffectsNone ]
      ELSE [ post |-> pre, effs |-> EffectsNone ]

ParticipantReceive(pre, msg) ==
  IF msg.kind = "Prepare"
  THEN IF pre.phase = ParticipantInitPhase
    THEN IF pre.preference = YesVote
      THEN [ post |-> [pre EXCEPT !.phase = PreparedPhase],
          effs |-> EffectsSendToCoordinator(pre.coordinator, CVoteYes(pre.id))
        ]
      ELSE [ post |-> [pre EXCEPT !.phase = VotedNoPhase],
          effs |-> EffectsSendToCoordinator(pre.coordinator, CVoteNo(pre.id))
        ]
    ELSE [ post |-> pre, effs |-> EffectsNone ]
  ELSE IF msg.kind = "Commit"
    THEN IF pre.phase = PreparedPhase
      THEN [ post |-> [pre EXCEPT !.phase = CommittedPhase],
          effs |-> EffectsNone
        ]
      ELSE [ post |-> pre, effs |-> EffectsNone ]
    ELSE IF msg.kind = "Abort"
      THEN IF pre.phase # CommittedPhase
        THEN [ post |-> [pre EXCEPT !.phase = AbortedPhase],
            effs |-> EffectsNone
          ]
        ELSE [ post |-> pre, effs |-> EffectsNone ]
      ELSE [ post |-> pre, effs |-> EffectsNone ]

SystemInit ==
  /\ coordinator = CoordinatorInit
  /\ participants = [id \in ParticipantSet |-> ParticipantInit(id)]
  /\ network = {}

TopologyWF ==
  /\ coordinator.id = CoordinatorId
  /\ coordinator.participants = ParticipantOrder
  /\ NoDuplicates(ParticipantOrder)
  /\ DOMAIN participants = ParticipantSet
  /\ DOMAIN coordinator.votes = ParticipantSet
  /\ \A id \in ParticipantSet: /\ participants[id].id = id
                               /\ participants[id].coordinator = CoordinatorId

VoteYesMsgsValid ==
  \A pkt \in network:
    LET dst == pkt[1]
    IN LET msg == pkt[2]
        IN ( msg.actor = "Coordinator" /\ msg.kind = "VoteYes" ) =>
              /\ dst = CoordinatorId
              /\ msg.from \in ParticipantSet
              /\ participants[msg.from].preference = YesVote

VoteNoMsgsValid ==
  \A pkt \in network:
    LET dst == pkt[1]
    IN LET msg == pkt[2]
        IN ( msg.actor = "Coordinator" /\ msg.kind = "VoteNo" ) =>
              /\ dst = CoordinatorId
              /\ msg.from \in ParticipantSet
              /\ participants[msg.from].preference = NoVote

CommitMsgsValid ==
  \A pkt \in network:
    LET dst == pkt[1]
    IN LET msg == pkt[2]
        IN ( msg.actor = "Participant" /\ msg.kind = "Commit" ) =>
              /\ dst \in ParticipantSet
              /\ coordinator.phase = CommitPhase

AbortMsgsValid ==
  \A pkt \in network:
    LET dst == pkt[1]
    IN LET msg == pkt[2]
        IN ( msg.actor = "Participant" /\ msg.kind = "Abort" ) =>
              /\ dst \in ParticipantSet
              /\ coordinator.phase = AbortPhase

MessageInv ==
  /\ VoteYesMsgsValid
  /\ VoteNoMsgsValid
  /\ CommitMsgsValid
  /\ AbortMsgsValid

VotesMatchPreferences ==
  \A id \in ParticipantSet:
    /\ ( coordinator.votes[id] = YesVote =>
           participants[id].preference = YesVote
       )
    /\ ( coordinator.votes[id] = NoVote => participants[id].preference = NoVote
       )

CommitHasAllYesVotes ==
  coordinator.phase = CommitPhase => AllVotesYes(coordinator.votes)

AbortHasNoVote ==
  coordinator.phase = AbortPhase => SomeVoteNo(coordinator.votes)

ProtocolInv ==
  /\ VotesMatchPreferences
  /\ CommitHasAllYesVotes
  /\ AbortHasNoVote

ParticipantDecidedCommit(p) == p.phase = CommittedPhase
ParticipantDecidedAbort(p) == p.phase = AbortedPhase

AllPreferYes == \A id \in ParticipantSet: participants[id].preference = YesVote

DecisionInv ==
  \A id \in ParticipantSet:
    /\ ( ParticipantDecidedCommit(participants[id]) =>
           coordinator.phase = CommitPhase
       )
    /\ ( ParticipantDecidedAbort(participants[id]) =>
           coordinator.phase = AbortPhase
       )

CommitRequiresAllYes == coordinator.phase = CommitPhase => AllPreferYes

AllYesExcludesAbort ==
  ( AllPreferYes /\ coordinator.phase \in { CommitPhase, AbortPhase } ) =>
    coordinator.phase = CommitPhase

Safety ==
  /\ DecisionInv
  /\ CommitRequiresAllYes
  /\ AllYesExcludesAbort

Inv ==
  /\ TopologyWF
  /\ MessageInv
  /\ ProtocolInv
  /\ DecisionInv

StartStep ==
  /\ UNCHANGED << coordinator, participants >>
  /\ network' = network \cup { << CoordinatorId, CStartMsg >> }

InvokeCoordinator(msg) ==
  /\ msg \in CoordinatorMessages
  /\ << CoordinatorId, msg >> \in network
  /\ LET out == CoordinatorReceive(coordinator, msg)
     IN /\ coordinator' = out.post
        /\ participants' = participants
        /\ network' = ApplyEffects(network, out.effs)

InvokeParticipant(id, msg) ==
  /\ id \in ParticipantSet
  /\ msg \in ParticipantMessages
  /\ << id, msg >> \in network
  /\ LET out == ParticipantReceive(participants[id], msg)
     IN /\ coordinator' = coordinator
        /\ participants' = [participants EXCEPT ![id] = out.post]
        /\ network' = ApplyEffects(network, out.effs)

Next ==
  \/ StartStep
  \/ \E msg \in CoordinatorMessages: InvokeCoordinator(msg)
  \/ \E id \in ParticipantSet:
       \E msg \in ParticipantMessages: InvokeParticipant(id, msg)

vars == << coordinator, participants, network >>

Spec == SystemInit /\ [][Next]_vars

=============================================================================
