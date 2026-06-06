use std::collections::BTreeMap;

use crate::{
    Actor, Context, Coordinator, CoordinatorConfig, HostId, NetworkMessage, Participant,
    ParticipantConfig,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Envelope {
    pub dst: HostId,
    pub msg: NetworkMessage,
}

#[derive(Clone, PartialEq, Eq)]
pub struct DeliveryRecord {
    pub delivered: Envelope,
    pub emitted: Vec<Envelope>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DispatchError {
    UnknownActor(HostId),
    CoordinatorMessageToParticipant(HostId),
    ParticipantMessageToCoordinator(HostId),
}

pub struct ActorRegistry {
    coordinator: Coordinator,
    participants: BTreeMap<HostId, Participant>,
}

impl ActorRegistry {
    pub fn new(coordinator: CoordinatorConfig, participants: Vec<ParticipantConfig>) -> Self {
        let coordinator_id = coordinator.id;
        let expected_participants = coordinator.participants.clone();
        let coordinator = <Coordinator as Actor>::new(coordinator);

        let mut participant_map = BTreeMap::new();
        for participant in participants {
            assert!(
                participant.id != coordinator_id,
                "participant {} reuses the coordinator id",
                participant.id
            );
            assert!(
                participant.coordinator == coordinator_id,
                "participant {} points to coordinator {} instead of {}",
                participant.id,
                participant.coordinator,
                coordinator_id
            );

            let prev = participant_map.insert(participant.id, <Participant as Actor>::new(participant));
            assert!(prev.is_none(), "duplicate participant id");
        }

        assert_eq!(
            participant_map.len(),
            expected_participants.len(),
            "participant registry does not match coordinator configuration"
        );
        for id in expected_participants {
            assert!(
                participant_map.contains_key(&id),
                "coordinator expects participant {} but it is missing from the registry",
                id
            );
        }

        Self { coordinator, participants: participant_map }
    }

    pub fn coordinator(&self) -> &Coordinator {
        &self.coordinator
    }

    pub fn participant(&self, id: HostId) -> Option<&Participant> {
        self.participants.get(&id)
    }

    pub fn participants(&self) -> impl Iterator<Item = &Participant> {
        self.participants.values()
    }

    pub fn has_actor(&self, id: HostId) -> bool {
        id == self.coordinator.id() || self.participants.contains_key(&id)
    }

    pub fn dispatch(&mut self, envelope: Envelope) -> Result<Vec<Envelope>, DispatchError> {
        let mut ctx = Context::new();

        if envelope.dst == self.coordinator.id() {
            match envelope.msg {
                NetworkMessage::Coordinator(message) => {
                    <Coordinator as Actor>::receive(&mut self.coordinator, message, &mut ctx);
                }
                NetworkMessage::Participant(_) => {
                    return Err(DispatchError::ParticipantMessageToCoordinator(envelope.dst));
                }
            }
        } else {
            let participant = match self.participants.get_mut(&envelope.dst) {
                Some(participant) => participant,
                None => return Err(DispatchError::UnknownActor(envelope.dst)),
            };

            match envelope.msg {
                NetworkMessage::Participant(message) => {
                    <Participant as Actor>::receive(participant, message, &mut ctx);
                }
                NetworkMessage::Coordinator(_) => {
                    return Err(DispatchError::CoordinatorMessageToParticipant(envelope.dst));
                }
            }
        }

        Ok(ctx
            .into_outbox()
            .into_iter()
            .map(|(dst, msg)| Envelope { dst, msg })
            .collect())
    }
}
