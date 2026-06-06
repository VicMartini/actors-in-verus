use actors_tpc::runtime::{ActorRegistry, Runtime};
use actors_tpc::actors::{CoordinatorConfig, ParticipantConfig};
use actors_tpc::protocol::{CoordinatorMessage, HostId, NetworkMessage, VotePreference};

fn main() {
    let coordinator: HostId = 0;
    let participants = vec![1, 2, 3];

    let registry = ActorRegistry::new(
        CoordinatorConfig { id: coordinator, participants: participants.clone() },
        vec![
            ParticipantConfig {
                id: 1,
                coordinator,
                preference: VotePreference::Yes,
            },
            ParticipantConfig {
                id: 2,
                coordinator,
                preference: VotePreference::Yes,
            },
            ParticipantConfig {
                id: 3,
                coordinator,
                preference: VotePreference::No,
            },
        ],
    );

    let mut runtime = Runtime::new(registry);
    runtime.enqueue(coordinator, NetworkMessage::Coordinator(CoordinatorMessage::Start));

    println!("TPC demo");
    println!("coordinator: {coordinator}");
    println!("participants: {:?}", participants);
    println!("delivery trace:");

    let mut step = 1usize;
    loop {
        match runtime.deliver_next() {
            Ok(Some(record)) => {
                println!("  {:02}: {}", step, record);
                step += 1;
            }
            Ok(None) => break,
            Err(err) => {
                eprintln!("runtime error: {err}");
                std::process::exit(1);
            }
        }
    }

    println!("pending messages: {}", runtime.pending_messages().count());
    println!("final coordinator phase: {}", runtime.registry().coordinator().phase());
    println!("final participants:");
    for participant in runtime.registry().participants() {
        println!("  participant {} -> {}", participant.id(), participant.phase());
    }
}
