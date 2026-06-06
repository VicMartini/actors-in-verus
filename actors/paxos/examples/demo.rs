use actors_paxos::runtime::{ActorRegistry, Runtime};
use actors_paxos::actors::{AcceptorConfig, ProposerConfig};
use actors_paxos::protocol::{NetworkMessage, ProposerMsg};

fn main() {
    let proposer_id = 1;
    let acceptors = vec![10, 11, 12];
    let value = 42;

    let registry = ActorRegistry::new(
        vec![ProposerConfig {
            id: proposer_id,
            f: 1,
            acceptors: acceptors.clone(),
            preferred_value: value,
        }],
        acceptors
            .iter()
            .copied()
            .map(|id| AcceptorConfig { id })
            .collect(),
    );

    let mut runtime = Runtime::new(registry);
    runtime.enqueue(
        proposer_id,
        NetworkMessage::Proposer(ProposerMsg::ClientRequest(value)),
    );

    println!("Paxos demo");
    println!("proposer: {proposer_id}");
    println!("acceptors: {:?}", acceptors);
    println!("requested value: {value}");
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
    println!("final proposers:");
    for proposer in runtime.registry().proposers() {
        println!(
            "  proposer {} -> started={}, sent_proposal={}, promises={}, preferred_value={}, current_value={}, highest_heard_ballot={:?}",
            proposer.id(),
            proposer.started(),
            proposer.sent_proposal(),
            proposer.promise_count(),
            proposer.preferred_value(),
            proposer.current_value(),
            proposer.highest_heard_ballot(),
        );
    }

    println!("final acceptors:");
    for acceptor in runtime.registry().acceptors() {
        let accepted = match acceptor.accepted() {
            Some(vb) => vb.to_string(),
            None => "None".to_string(),
        };
        println!(
            "  acceptor {} -> promised={:?}, accepted={}",
            acceptor.id(),
            acceptor.promised(),
            accepted,
        );
    }
}
