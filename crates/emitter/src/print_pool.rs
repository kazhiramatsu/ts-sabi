//! Scoped execution of owned emit work on the unused part of a worker budget.

use std::any::Any;
use std::collections::VecDeque;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::{mpsc, Arc, Condvar, Mutex};

/// Units an owner may retain before their results are published, the unit it
/// prepares next included. The byte limit bounds the inputs of the waiting
/// prints; this bounds what is left of the finished ones behind them.
pub(crate) const PENDING_UNITS_PER_OWNER: usize = 256;

type Panic = Box<dyn Any + Send + 'static>;
type Job<'scope> = Box<dyn FnOnce(&mut Option<crate::Printer>) + Send + 'scope>;

#[derive(Clone, Copy, Debug, Default)]
pub struct PrintPoolPeak {
    pub units: usize,
    pub charged_bytes: usize,
    pub submitted: usize,
    pub workers: usize,
}

#[derive(Default)]
struct Usage {
    units: usize,
    charged_bytes: usize,
    peak: PrintPoolPeak,
}

#[derive(Default)]
struct SignalState {
    closed: bool,
    retired: u64,
}

/// What the idle workers wait for. It is apart from the jobs, which borrow:
/// a credit may outlive the pool (a tree released on a thread of its own
/// holds one) and signals its end here.
#[derive(Default)]
struct Signals {
    state: Mutex<SignalState>,
    ready: Condvar,
}

struct WorkQueue<'scope> {
    jobs: Mutex<VecDeque<Job<'scope>>>,
    signals: Arc<Signals>,
}

impl<'scope> WorkQueue<'scope> {
    /// The job that has waited longest.
    fn take(&self) -> Option<Job<'scope>> {
        self.jobs.lock().expect("emit queue").pop_front()
    }

    fn waits(&self) -> bool {
        !self.jobs.lock().expect("emit queue").is_empty()
    }

    /// Queue a job and wake a worker for it. The job is in the queue before
    /// the signals' lock is taken, so a worker that found none before this
    /// is waiting by then.
    fn push(&self, job: Job<'scope>) {
        self.jobs.lock().expect("emit queue").push_back(job);
        let state = self.signals.state.lock().expect("emit signals");
        assert!(!state.closed, "emit pool is open");
        self.signals.ready.notify_one();
    }
}

struct Credits {
    signals: Arc<Signals>,
    usage: Mutex<Usage>,
    units: usize,
    bytes: usize,
}

/// Acquired before a producer retains its next input, and retained through
/// printing, cleanup and delivery of the result to the owner.
#[derive(Clone)]
pub(crate) struct PrintCredit(Arc<CreditState>);

struct CreditState {
    credits: Arc<Credits>,
}

pub(crate) struct PrintCharge {
    credit: PrintCredit,
    bytes: usize,
}

impl Drop for PrintCharge {
    fn drop(&mut self) {
        let mut usage = self.credit.0.credits.usage.lock().expect("emit credits");
        usage.charged_bytes -= self.bytes;
    }
}

impl PrintCredit {
    /// Inputs release their byte charge after cleanup. Their unit credit
    /// still covers result delivery and any waiting output text.
    pub(crate) fn try_charge(&self, bytes: usize) -> Option<PrintCharge> {
        let mut usage = self.0.credits.usage.lock().expect("emit credits");
        let total = usage.charged_bytes.checked_add(bytes)?;
        if total > self.0.credits.bytes {
            return None;
        }
        usage.charged_bytes = total;
        usage.peak.charged_bytes = usage.peak.charged_bytes.max(total);
        Some(PrintCharge {
            credit: self.clone(),
            bytes,
        })
    }
}

impl Drop for CreditState {
    fn drop(&mut self) {
        let mut usage = self.credits.usage.lock().expect("emit credits");
        usage.units -= 1;
        drop(usage);
        // Results were allocated by a print worker and can be freed here
        // by the owner. Wake idle workers so their allocator can collect
        // those remote frees before more output accumulates.
        let signals = &self.credits.signals;
        let mut state = signals.state.lock().expect("emit signals");
        state.retired = state.retired.wrapping_add(1);
        signals.ready.notify_all();
    }
}

/// What an owner has still to transform, for as long as it emits.
pub(crate) struct OwnerWork<'pool> {
    remaining: &'pool Mutex<Vec<usize>>,
    owner: usize,
}

impl OwnerWork<'_> {
    /// `work` of what the owner announced is transformed.
    pub(crate) fn transformed(&self, work: usize) {
        self.remaining.lock().expect("emit work")[self.owner] -= work;
    }

    /// Whether no other owner has more to transform.
    fn is_longest(&self) -> bool {
        let remaining = self.remaining.lock().expect("emit work");
        remaining.iter().all(|&work| work <= remaining[self.owner])
    }
}

impl Drop for OwnerWork<'_> {
    fn drop(&mut self) {
        // Also reached by a panic, which must not become a second one.
        if let Ok(mut remaining) = self.remaining.lock() {
            remaining[self.owner] = 0;
        }
    }
}

pub(crate) struct PendingPrint<T> {
    result: mpsc::Receiver<(Result<T, Panic>, PrintCredit)>,
    ready: Option<(Result<T, Panic>, PrintCredit)>,
}

impl<T> PendingPrint<T> {
    pub(crate) fn is_ready(&mut self) -> bool {
        if self.ready.is_none() {
            match self.result.try_recv() {
                Ok(result) => self.ready = Some(result),
                Err(mpsc::TryRecvError::Empty) => return false,
                Err(mpsc::TryRecvError::Disconnected) => panic!("emit worker returned no result"),
            }
        }
        true
    }

    pub(crate) fn finish(mut self) -> (T, PrintCredit) {
        let (result, credit) = self
            .ready
            .take()
            .unwrap_or_else(|| self.result.recv().expect("emit worker returned a result"));
        match result {
            Ok(result) => (result, credit),
            Err(panic) => resume_unwind(panic),
        }
    }
}

#[derive(Default)]
struct Workers<'scope> {
    handles: Vec<std::thread::ScopedJoinHandle<'scope, ()>>,
    refused: bool,
}

pub struct EmitPrintPool<'scope, 'env> {
    scope: &'scope std::thread::Scope<'scope, 'env>,
    /// Where a worker writes the files it printed; without one, the prints
    /// hand their files back to the owner.
    sink: Option<&'scope dyn crate::SharedOutputSink>,
    queue: Arc<WorkQueue<'scope>>,
    credits: Arc<Credits>,
    workers: Mutex<Workers<'scope>>,
    /// Workers no owner uses: the budget's unused part, plus one for every
    /// owner that has finished its own work ([`Self::release_owner`]).
    spare: std::sync::atomic::AtomicUsize,
    reserved: std::sync::atomic::AtomicUsize,
    active: Arc<std::sync::atomic::AtomicUsize>,
    /// What every owner that emits has still to transform ([`OwnerWork`]).
    remaining: Mutex<Vec<usize>>,
    owners: usize,
    print_limit: usize,
    start_failure: Arc<Mutex<Option<Panic>>>,
}

impl<'scope> EmitPrintPool<'scope, '_> {
    /// Where the prints write their files themselves.
    pub(crate) fn sink(&self) -> Option<&'scope dyn crate::SharedOutputSink> {
        self.sink
    }

    /// Small plans keep two printer heaps; larger plans can use three.
    /// Call before submissions, when the program's emit plan is fixed.
    pub fn set_planned_units(&mut self, units: usize) {
        self.print_limit = units.div_ceil(128).clamp(2, 3);
    }

    /// Existing source preparation reserves its share until it completes.
    pub fn set_reserved_workers(&self, count: usize) {
        self.reserved
            .store(count, std::sync::atomic::Ordering::Release);
    }

    /// An owner that has finished its own work gives its worker to the
    /// prints: the pool may run one more print worker (within the print
    /// limit). The fast preset's checkers take every worker while they check,
    /// so its pool starts with no spare worker and grows so.
    pub fn release_owner(&self) {
        self.spare.fetch_add(1, std::sync::atomic::Ordering::AcqRel);
        if self.queue.waits() {
            self.start_workers();
        }
    }

    /// How many print workers the pool may run now.
    fn worker_limit(&self) -> usize {
        use std::sync::atomic::Ordering;
        self.spare
            .load(Ordering::Acquire)
            .saturating_sub(self.reserved.load(Ordering::Acquire))
            .min(self.owners * 2)
            .min(self.print_limit)
    }

    /// An owner starts to emit units with `work` to transform, in a measure
    /// the owners share.
    pub(crate) fn enter(&self, work: usize) -> OwnerWork<'_> {
        let mut remaining = self.remaining.lock().expect("emit work");
        remaining.push(work);
        OwnerWork {
            remaining: &self.remaining,
            owner: remaining.len() - 1,
        }
    }

    /// Whether a unit this owner prepares now should print in the pool. Any
    /// thread can print, but only its owner can transform a unit (against
    /// the checker that checked it), so the owner with the most left to
    /// transform decides when the emit ends. The prints of the others may
    /// wait in half of the byte limit; that owner has the other half to
    /// itself and leaves its prints to them.
    pub(crate) fn has_room(&self, owner: &OwnerWork<'_>) -> bool {
        let charged = self
            .credits
            .usage
            .lock()
            .expect("emit credits")
            .charged_bytes;
        charged < self.credits.bytes / 2 || (charged < self.credits.bytes && owner.is_longest())
    }

    /// Run the print that has waited longest, if one waits: what an owner
    /// does when there is no room for its next one, and instead of sleeping
    /// until its own print is finished.
    pub(crate) fn run_waiting(&self, printer: &mut Option<crate::Printer>) -> bool {
        match self.queue.take() {
            Some(job) => {
                job(printer);
                true
            }
            None => false,
        }
    }

    /// Run as many workers as there are prints for, within the limit. With
    /// none (every worker still belongs to an owner, or the system refused a
    /// thread) the prints wait for the owners.
    fn start_workers(&self) {
        use std::sync::atomic::Ordering;
        let mut workers = self.workers.lock().expect("emit workers");
        let limit = self.worker_limit().min(self.active.load(Ordering::Acquire));
        while workers.handles.len() < limit && !workers.refused {
            let queue = Arc::clone(&self.queue);
            let failure = Arc::clone(&self.start_failure);
            match std::thread::Builder::new()
                .name("ts-sabi-worker".to_owned())
                .stack_size(tsc_program::WORKER_STACK_BYTES)
                .spawn_scoped(self.scope, move || {
                    if let Err(panic) = catch_unwind(tsc_program::run_thread_start_hook) {
                        *failure.lock().expect("worker start failure") = Some(panic);
                    }
                    let signals = &queue.signals;
                    let mut printer = None;
                    let mut collected = None;
                    loop {
                        let mut state = signals.state.lock().expect("emit signals");
                        let job = loop {
                            if let Some(job) = queue.take() {
                                break Some(job);
                            }
                            if state.closed {
                                break None;
                            }
                            if collected != Some(state.retired) {
                                let retired = state.retired;
                                drop(state);
                                if let Err(panic) = catch_unwind(tsc_program::run_worker_idle_hook)
                                {
                                    failure
                                        .lock()
                                        .expect("worker idle failure")
                                        .get_or_insert(panic);
                                }
                                collected = Some(retired);
                                state = signals.state.lock().expect("emit signals");
                            } else {
                                state = signals.ready.wait(state).expect("emit signals");
                            }
                        };
                        drop(state);
                        match job {
                            Some(job) => {
                                job(&mut printer);
                                collected = None;
                            }
                            None => break,
                        }
                    }
                }) {
                Ok(handle) => workers.handles.push(handle),
                Err(_) => workers.refused = true,
            }
        }
        self.credits
            .usage
            .lock()
            .expect("emit credits")
            .peak
            .workers = workers.handles.len();
    }

    /// A credit for one more unit, unless every unit credit is taken. It
    /// never waits: the owners that hold the credits may be waiting for each
    /// other's prints.
    pub(crate) fn acquire(&self) -> Option<PrintCredit> {
        let mut usage = self.credits.usage.lock().expect("emit credits");
        if usage.units == self.credits.units {
            return None;
        }
        usage.units += 1;
        usage.peak.units = usage.peak.units.max(usage.units);
        Some(PrintCredit(Arc::new(CreditState {
            credits: Arc::clone(&self.credits),
        })))
    }

    /// Queue a print. A worker runs it, or an owner in
    /// [`Self::run_waiting`]: whoever waits for the result calls that first.
    pub(crate) fn submit<T: Send + 'static>(
        &self,
        credit: PrintCredit,
        work: impl FnOnce(&mut Option<crate::Printer>) -> T + Send + 'scope,
    ) -> PendingPrint<T> {
        self.credits
            .usage
            .lock()
            .expect("emit credits")
            .peak
            .submitted += 1;
        let (sender, result) = mpsc::sync_channel(1);
        let active = Arc::clone(&self.active);
        active.fetch_add(1, std::sync::atomic::Ordering::Release);
        let job: Job<'scope> = Box::new(move |printer: &mut Option<crate::Printer>| {
            let output = catch_unwind(AssertUnwindSafe(|| work(printer)));
            if output.is_err() {
                *printer = None;
            }
            active.fetch_sub(1, std::sync::atomic::Ordering::Release);
            // A canceled owner still releases the result and its credit here.
            let _ = sender.send((output, credit));
        });
        // The producer acquired a unit credit before retaining this input.
        self.queue.push(job);
        self.start_workers();
        PendingPrint {
            result,
            ready: None,
        }
    }

    pub fn peak(&self) -> PrintPoolPeak {
        self.credits.usage.lock().expect("emit credits").peak
    }
}

impl Drop for EmitPrintPool<'_, '_> {
    fn drop(&mut self) {
        {
            let signals = &self.queue.signals;
            signals.state.lock().expect("emit signals").closed = true;
            signals.ready.notify_all();
        }
        let handles = std::mem::take(&mut self.workers.lock().expect("emit workers").handles);
        let mut failure = None;
        for handle in handles {
            if let Err(panic) = handle.join() {
                failure.get_or_insert(panic);
            }
        }
        failure = failure.or_else(|| {
            self.start_failure
                .lock()
                .expect("worker start failure")
                .take()
        });
        if !std::thread::panicking() {
            if let Some(panic) = failure {
                resume_unwind(panic);
            }
        }
    }
}

impl<'scope, 'env> EmitPrintPool<'scope, 'env> {
    /// A pool for `owners` within a budget of `workers`, whose threads run in
    /// `scope`; a one-worker budget has none. When the owners take every
    /// worker, the pool starts without a spare one: its prints wait until an
    /// owner runs them ([`Self::run_waiting`]) or releases its worker
    /// ([`Self::release_owner`]). With a `sink`, a print writes its files.
    pub fn for_budget(
        scope: &'scope std::thread::Scope<'scope, 'env>,
        workers: usize,
        owners: usize,
        byte_limit: usize,
        sink: Option<&'scope dyn crate::SharedOutputSink>,
    ) -> Option<Self> {
        if workers < 2 || owners == 0 {
            return None;
        }
        let spare = workers.saturating_sub(owners);
        let capacity = owners * PENDING_UNITS_PER_OWNER;
        let signals = Arc::new(Signals::default());
        let pool = Self {
            scope,
            sink,
            queue: Arc::new(WorkQueue {
                jobs: Mutex::default(),
                signals: Arc::clone(&signals),
            }),
            credits: Arc::new(Credits {
                signals,
                usage: Mutex::new(Usage::default()),
                units: capacity,
                bytes: byte_limit,
            }),
            workers: Mutex::new(Workers::default()),
            spare: std::sync::atomic::AtomicUsize::new(spare),
            reserved: std::sync::atomic::AtomicUsize::new(0),
            active: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
            remaining: Mutex::default(),
            owners,
            print_limit: 3,
            start_failure: Arc::new(Mutex::new(None)),
        };
        Some(pool)
    }
}

#[cfg(test)]
fn with_print_pool<T>(
    workers: usize,
    owners: usize,
    byte_limit: usize,
    operation: impl FnOnce(Option<&EmitPrintPool<'_, '_>>) -> T,
) -> T {
    std::thread::scope(|scope| {
        let pool = EmitPrintPool::for_budget(scope, workers, owners, byte_limit, None);
        operation(pool.as_ref())
    })
}

#[cfg(test)]
#[path = "../tests/unit/print_pool.rs"]
mod tests;
