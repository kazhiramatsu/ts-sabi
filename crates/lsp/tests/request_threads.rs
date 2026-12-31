//! The threads the requests' work runs on: work after work reuses a thread,
//! and work at the same time never waits for other work.

use std::collections::HashSet;
use std::sync::mpsc::channel;
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

use tsc_lsp::request_threads::RequestThreads;

#[test]
fn work_after_work_runs_on_the_same_thread() {
    let threads = Arc::new(RequestThreads::default());
    let (sender, receiver) = channel();
    let run = || {
        let sender = sender.clone();
        threads
            .run(move || sender.send(thread::current().id()).unwrap())
            .unwrap();
        receiver.recv().unwrap()
    };
    // A thread waits for work a moment after it sent its answer, so the next
    // work may start another one; from then on the last to finish is taken.
    let mut used = HashSet::new();
    let deadline = Instant::now() + Duration::from_secs(5);
    while used.insert(run()) {
        assert!(Instant::now() < deadline, "no thread was used again");
        thread::sleep(Duration::from_millis(10));
    }
}

#[test]
fn work_at_the_same_time_does_not_wait() {
    let threads = Arc::new(RequestThreads::default());
    let (sender, receiver) = channel();
    for _ in 0..2 {
        // Every piece of work ends only once all of them run.
        let together = Arc::new(Barrier::new(8));
        for _ in 0..8 {
            let (sender, together) = (sender.clone(), Arc::clone(&together));
            threads
                .run(move || {
                    together.wait();
                    sender.send(()).unwrap();
                })
                .unwrap();
        }
        for _ in 0..8 {
            receiver.recv_timeout(Duration::from_secs(30)).unwrap();
        }
    }
}
