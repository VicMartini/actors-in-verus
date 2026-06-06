---- MODULE RingLeader ----
EXTENDS Naturals, FiniteSets, Sequences, TLC



Ring == << 1, 3, 2, 4 >>

Follower == "Follower"
Leader == "Leader"

StartElectionMsg == [ kind |-> "StartElection" ]
CandidateMsg(id) == [ kind |-> "Candidate", candidate |-> id ]

NodeSet(seq) == {seq[i]: i \in 1 .. Len(seq)}
Nodes == NodeSet(Ring)

NoDuplicates(seq) == Cardinality(NodeSet(seq)) = Len(seq)

IndexOf(seq, x) == CHOOSE i \in 1 .. Len(seq): seq[i] = x

VARIABLES nodes, network

NextIndex(i) == IF i < Len(Ring) THEN i + 1 ELSE 1

NextHop(id) == LET i == IndexOf(Ring, id) IN Ring[NextIndex(i)]

Between(start, mid, finish) ==
  LET startI == IndexOf(Ring, start)
  IN LET midI == IndexOf(Ring, mid)
      IN LET finishI == IndexOf(Ring, finish)
          IN IF startI < finishI
              THEN startI < midI /\ midI < finishI
              ELSE midI < finishI \/ startI < midI

NodeInit(id) == [ id |-> id, phase |-> Follower, successor |-> NextHop(id) ]

EffectsNone == <<>>
EffectsSend(dst, msg) == << << dst, msg >> >>

EffectMessages(effs) == {effs[i]: i \in 1 .. Len(effs)}

ApplyEffects(net, effs) == net \cup EffectMessages(effs)

NodeReceive(pre, msg) ==
  IF pre.phase = Leader
  THEN [ post |-> pre, effs |-> EffectsNone ]
  ELSE IF msg.kind = "StartElection"
    THEN [ post |-> pre,
        effs |-> EffectsSend(pre.successor, CandidateMsg(pre.id))
      ]
    ELSE IF msg.kind = "Candidate"
      THEN IF msg.candidate < pre.id
        THEN [ post |-> pre, effs |-> EffectsNone ]
        ELSE IF msg.candidate > pre.id
          THEN [ post |-> pre,
              effs |-> EffectsSend(pre.successor, CandidateMsg(msg.candidate))
            ]
          ELSE [ post |-> [pre EXCEPT !.phase = Leader], effs |-> EffectsNone ]
      ELSE [ post |-> pre, effs |-> EffectsNone ]

SystemInit ==
  /\ nodes = [n \in Nodes |-> NodeInit(n)]
  /\ network = {}

TopologyWF ==
  /\ Len(Ring) > 0
  /\ NoDuplicates(Ring)
  /\ DOMAIN nodes = Nodes
  /\ \A n \in Nodes: /\ nodes[n].id = n
                     /\ nodes[n].successor = NextHop(n)

IdsMatchRefs == \A n \in Nodes: nodes[n].id = n

CandidateValid ==
  \A pkt \in network:
    LET dst == pkt[1]
    IN LET msg == pkt[2] IN msg.kind = "Candidate" => /\ dst \in Nodes
                                                      /\ msg.candidate \in Nodes

CandidateDominates ==
  \A pkt \in network:
    LET dst == pkt[1]
    IN LET msg == pkt[2]
        IN msg.kind = "Candidate" =>
              \A mid \in Nodes:
                Between(msg.candidate, mid, dst) =>
                  nodes[mid].id < msg.candidate

LeaderMax ==
  \A leader \in Nodes:
    nodes[leader].phase = Leader =>
      \A h \in Nodes \ { leader }: nodes[h].id < nodes[leader].id

Safety == \A a, b \in Nodes: /\ nodes[a].phase = Leader
                             /\ nodes[b].phase = Leader
    => a = b

Inv ==
  /\ TopologyWF
  /\ IdsMatchRefs
  /\ CandidateValid
  /\ CandidateDominates
  /\ LeaderMax

StartElectionStep(id) == [ kind |-> "StartElection", id |-> id ]
InvokeStep(dst, msg) == [ kind |-> "Invoke", dst |-> dst, msg |-> msg ]

SystemNextBy(step) ==
  IF step.kind = "StartElection"
  THEN /\ step.id \in Nodes
       /\ UNCHANGED nodes
       /\ network' = network \cup { << step.id, StartElectionMsg >> }
  ELSE /\ step.kind = "Invoke"
       /\ step.dst \in Nodes
       /\ << step.dst, step.msg >> \in network
       /\ LET out == NodeReceive(nodes[step.dst], step.msg)
          IN /\ nodes' = [nodes EXCEPT ![step.dst] = out.post]
             /\ network' = ApplyEffects(network, out.effs)

Next ==
  \/ \E id \in Nodes: SystemNextBy(StartElectionStep(id))
  \/ \E dst \in Nodes:
       \E msg \in { StartElectionMsg } \cup {CandidateMsg(id): id \in Nodes}:
         SystemNextBy(InvokeStep(dst, msg))

vars == << nodes, network >>

Spec == SystemInit /\ [][Next]_vars

=============================================================================
