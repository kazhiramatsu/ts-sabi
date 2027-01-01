//! The threads the requests' work runs on. tsgo starts a goroutine for each
//! request, which costs it next to nothing; a thread with a compiler's stack
//! is not that cheap, so a thread that has finished its work waits a while
//! for the next. Work never waits for other work: when no thread waits, a new
//! one starts.

use std::io;
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::{self, ThreadId};
use std::time::Duration;

/// How long a thread waits for work before it ends.
const WAIT: Duration = Duration::from_secs(10);

type Work = Box<dyn FnOnce() + Send>;

struct Waiting {
    thread: ThreadId,
    work: Sender<Work>,
}

/// The threads that wait for work, the last to finish at the end.
#[derive(Default)]
pub struct RequestThreads {
    waiting: Mutex<Vec<Waiting>>,
}

impl RequestThreads {
    /// Runs `work` at once: on the thread that finished last, its memory
    /// still in the processor's caches, or on a new one.
    pub fn run(self: &Arc<Self>, work: impl FnOnce() + Send + 'static) -> io::Result<()> {
        let work: Work = Box::new(work);
        let waiting = self.lock().pop();
        if let Some(waiting) = waiting {
            // A thread taken from the list does not end before its work comes.
            let _ = waiting.work.send(work);
            return Ok(());
        }
        let threads = Arc::clone(self);
        thread::Builder::new()
            .name("ts-sabi-lsp-request".to_owned())
            .stack_size(tsc_program::WORKER_STACK_BYTES)
            .spawn(move || {
                let (sender, receiver) = channel();
                let mut next = Some(work);
                while let Some(work) = next {
                    work();
                    next = threads.next(&sender, &receiver);
                }
            })?;
        Ok(())
    }

    /// The current thread's next work; none when none came in time.
    fn next(&self, sender: &Sender<Work>, receiver: &Receiver<Work>) -> Option<Work> {
        let thread = thread::current().id();
        self.lock().push(Waiting {
            thread,
            work: sender.clone(),
        });
        if let Ok(work) = receiver.recv_timeout(WAIT) {
            return Some(work);
        }
        let mut waiting = self.lock();
        let place = waiting.iter().position(|waiting| waiting.thread == thread);
        if let Some(place) = place {
            waiting.remove(place);
            return None;
        }
        // Taken from the list in the meantime: its work is on its way.
        drop(waiting);
        receiver.recv().ok()
    }

    fn lock(&self) -> MutexGuard<'_, Vec<Waiting>> {
        self.waiting.lock().unwrap_or_else(PoisonError::into_inner)
    }
}
