use actors_changroberts::runtime::Runtime;

fn main() {
    let ring = [3, 1, 4, 2, 5];
    let mut runtime = Runtime::from_ring(&ring);
    for id in ring {
        runtime.start_election(id);
    }
    runtime.run_until_idle(64);

    println!("Chang-Roberts demo");
    println!("ring order: {:?}", ring);
    println!("leaders: {:?}", runtime.leaders());
    println!("delivery trace:");
    for (step, record) in runtime.trace().iter().enumerate() {
        println!("  {:02}: {}", step + 1, record);
    }

    let pending = runtime.pending_messages().count();
    println!("pending messages: {pending}");
    println!("final nodes:");
    for node in runtime.nodes() {
        println!("  {}", node);
    }
}
