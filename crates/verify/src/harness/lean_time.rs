//! Synchronous Lean child processes are owned by the current worker.
//! Snapshot per-thread counters around a case so parallel invocations and
//! the cold module build cannot be attributed to it. Timings are wall time.
use super::{micros, report::timing};
use serde_json::{json, Value};
use std::{cell::Cell, time::Instant};

#[derive(Clone, Copy, Default)]
struct Phase {
    calls: u64,
    us: u64,
}

impl Phase {
    fn add(&mut self, us: u64) {
        self.calls += 1;
        self.us += us;
    }

    fn since(self, old: Self) -> Self {
        Self {
            calls: self.calls - old.calls,
            us: self.us - old.us,
        }
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct Times {
    search: Phase,
    proof: Phase,
}

thread_local! {
    static CLOCK: Cell<Times> = Cell::default();
}

#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Search,
    Proof,
}

impl Kind {
    fn record(self, us: u64) {
        let mut times = CLOCK.get();
        match self {
            Self::Search => times.search.add(us),
            Self::Proof => times.proof.add(us),
        }
        CLOCK.set(times);
    }

    pub(crate) fn time<T>(self, run: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let result = run();
        self.record(micros(start));
        result
    }
}

pub(super) fn measure<T>(run: impl FnOnce() -> T) -> (T, Times) {
    let before = CLOCK.get();
    let result = run();
    let after = CLOCK.get();
    (
        result,
        Times {
            search: after.search.since(before.search),
            proof: after.proof.since(before.proof),
        },
    )
}

impl Times {
    pub fn json(self) -> Value {
        if self.search.calls + self.proof.calls == 0 {
            return Value::Null;
        }
        json!({
            "search_calls": self.search.calls, "search_us": self.search.us,
            "proof_calls": self.proof.calls, "proof_us": self.proof.us,
        })
    }
}

// Include retries in the per-case sum. Do not contribute artificial
// zero-duration observations for cases that never ran a particular phase.
pub(super) fn summary(rows: impl IntoIterator<Item = Times>) -> Value {
    let mut search = Vec::new();
    let mut proof = Vec::new();
    let (mut searches, mut proofs) = (0, 0);
    for row in rows {
        if row.search.calls != 0 {
            search.push(row.search.us);
            searches += row.search.calls;
        }
        if row.proof.calls != 0 {
            proof.push(row.proof.us);
            proofs += row.proof.calls;
        }
    }
    if searches + proofs == 0 {
        return Value::Null;
    }
    json!({
        "search_calls": searches, "search": timing(search),
        "proof_calls": proofs, "proof": timing(proof),
    })
}

#[test]
fn only_this_workers_current_attempts_count() {
    Kind::Proof.record(999);
    let (out, first) = measure(|| {
        Kind::Search.record(7);
        std::thread::spawn(|| Kind::Search.record(300))
            .join()
            .unwrap();
        Kind::Proof.record(13);
        Kind::Proof.record(17);
        Err::<(), _>("proof failed")
    });
    assert!(out.is_err());
    assert_eq!(
        first.json(),
        json!({"search_calls":1,"search_us":7,"proof_calls":2,"proof_us":30})
    );
    let (_, second) = measure(|| Kind::Proof.record(4));
    let (_, empty) = measure(|| {});
    assert!(empty.json().is_null());
    let report = summary([first, second, empty]);
    assert_eq!(report["search"]["n"], 1);
    assert_eq!(report["proof"]["n"], 2);
    assert_eq!(report["proof_calls"], 3);
    assert_eq!(report["proof"]["sum_us"], 34);
    assert_eq!(report["proof"]["p95_us"], 30);
}
