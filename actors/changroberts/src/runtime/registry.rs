use std::collections::{BTreeMap, VecDeque};

use crate::{Actor, ActorID, Config, Context, NetworkMessage, NodePhase, RingMember};

#[derive(Clone, PartialEq, Eq)]
pub struct Envelope<Id, Msg> {
    pub dst: Id,
    pub msg: Msg,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NodeSnapshot {
    pub id: ActorID,
    pub successor: ActorID,
    pub phase: NodePhase,
}

pub struct DeliveryRecord<Id, Msg, Snapshot> {
    pub delivered: Envelope<Id, Msg>,
    pub before: Snapshot,
    pub after: Snapshot,
    pub emitted: Vec<Envelope<Id, Msg>>,
}

pub trait ActorSystem {
    type Id: Copy + Ord;
    type Message: Clone;
    type Snapshot;

    fn has_actor(&self, id: Self::Id) -> bool;
    fn snapshot(&self, id: Self::Id) -> Self::Snapshot;
    fn deliver(&mut self, dst: Self::Id, msg: Self::Message) -> Vec<(Self::Id, Self::Message)>;
}

pub struct Harness<S: ActorSystem> {
    system: S,
    mailbox: VecDeque<Envelope<S::Id, S::Message>>,
    trace: Vec<DeliveryRecord<S::Id, S::Message, S::Snapshot>>,
}

impl<S: ActorSystem> Harness<S> {
    pub fn new(system: S) -> Self {
        Self {
            system,
            mailbox: VecDeque::new(),
            trace: Vec::new(),
        }
    }

    pub fn system(&self) -> &S {
        &self.system
    }

    pub fn enqueue(&mut self, dst: S::Id, msg: S::Message) {
        assert!(self.system.has_actor(dst), "unknown actor");
        self.mailbox.push_back(Envelope { dst, msg });
    }

    pub fn deliver_next(&mut self) -> Option<&DeliveryRecord<S::Id, S::Message, S::Snapshot>> {
        let envelope = self.mailbox.pop_front()?;
        let before = self.system.snapshot(envelope.dst);
        let emitted = self
            .system
            .deliver(envelope.dst, envelope.msg.clone())
            .into_iter()
            .map(|(dst, msg)| Envelope { dst, msg })
            .collect::<Vec<_>>();
        let after = self.system.snapshot(envelope.dst);

        self.mailbox.extend(emitted.iter().cloned());
        self.trace.push(DeliveryRecord {
            delivered: envelope,
            before,
            after,
            emitted,
        });
        self.trace.last()
    }

    pub fn run_until_idle(&mut self, max_steps: usize) {
        for _ in 0..max_steps {
            if self.deliver_next().is_none() {
                return;
            }
        }
    }

    pub fn pending_messages(&self) -> impl Iterator<Item = &Envelope<S::Id, S::Message>> {
        self.mailbox.iter()
    }

    pub fn trace(&self) -> &[DeliveryRecord<S::Id, S::Message, S::Snapshot>] {
        &self.trace
    }
}

pub struct RingSystem {
    nodes: BTreeMap<ActorID, RingMember>,
}

impl RingSystem {
    pub fn from_ring(ring: &[ActorID]) -> Self {
        assert!(!ring.is_empty(), "ring must not be empty");

        let mut nodes = BTreeMap::new();
        for (idx, id) in ring.iter().copied().enumerate() {
            let successor = ring[(idx + 1) % ring.len()];
            let node = <RingMember as Actor>::new(Config { id, successor });
            nodes.insert(id, node);
        }

        Self { nodes }
    }

    pub fn leaders(&self) -> Vec<ActorID> {
        self.nodes
            .values()
            .filter(|node| node.phase() == NodePhase::Leader)
            .map(RingMember::id)
            .collect()
    }

    pub fn nodes(&self) -> impl Iterator<Item = NodeSnapshot> + '_ {
        self.nodes.values().map(snapshot)
    }
}

impl ActorSystem for RingSystem {
    type Id = ActorID;
    type Message = NetworkMessage;
    type Snapshot = NodeSnapshot;

    fn has_actor(&self, id: Self::Id) -> bool {
        self.nodes.contains_key(&id)
    }

    fn snapshot(&self, id: Self::Id) -> Self::Snapshot {
        let node = self
            .nodes
            .get(&id)
            .unwrap_or_else(|| panic!("missing actor {}", id));
        snapshot(node)
    }

    fn deliver(&mut self, dst: Self::Id, msg: Self::Message) -> Vec<(Self::Id, Self::Message)> {
        let node = self
            .nodes
            .get_mut(&dst)
            .unwrap_or_else(|| panic!("missing actor {}", dst));

        let mut ctx = Context::new();
        match msg {
            NetworkMessage::Node(message) => {
                <RingMember as Actor>::receive(node, message, &mut ctx);
            }
        }
        ctx.into_outbox()
    }
}

pub type RuntimeEnvelope = Envelope<ActorID, NetworkMessage>;
pub type RuntimeDeliveryRecord = DeliveryRecord<ActorID, NetworkMessage, NodeSnapshot>;

fn snapshot(node: &RingMember) -> NodeSnapshot {
    NodeSnapshot {
        id: node.id(),
        successor: node.successor(),
        phase: node.phase(),
    }
}
