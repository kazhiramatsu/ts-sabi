import PromiseRead

namespace ECMA.PromiseChains.ReadTests
open Objects Source AsyncFunctions
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Snapshots of async/then.ts and its tsc-rs ESNext output. The rejecting
-- branch runs the catch handler. A fulfilled value skips it.
private def source := letters "export function use(x: bigint): Promise<bigint> {
    return Promise.resolve(x)
        .then(y => {
            if (y < 0n) { throw -y; }
            return y;
        })
        .catch((err: bigint) => err)
        .then(z => z + 1n);
}
function use_ensures(x: bigint, result: bigint): boolean {
    return x < 0n ? result === 1n - x : result === x + 1n;
}
"

private def emitted := letters "export function use(x) {
    return Promise.resolve(x)
        .then(y => {
        if (y < 0n) {
            throw -y;
        }
        return y;
    })
        .catch((err) => err)
        .then(z => z + 1n);
}
function use_ensures(x, result) {
    return x < 0n ? result === 1n - x : result === x + 1n;
}
"

private theorem valid : ProgramCorrect source emitted := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args,
      Seed.eval, Sequence.eval, Stage.eval, Link.eval_success, Link.eval_failure, Link.eval_branch, Link.ok,
      Link.err, Callback.apply, ActionCode.eval, Arithmetic.eval, Condition.eval, Comparison.eval,
      Effect.put]
    grind

example (x : Int) : check source emitted x = some true := program_iff.mp valid x

private def events (x : Int) :=
  (runFile (readJS emitted) (letters "use") x).map fun (p, s) => (p, s.events, s.jobs)
private def ok (n : Int) : Promises.Outcome := .ok (.big n)
private def failed (n : Int) : Promises.Outcome := .error (.thrown (.big n))

example : events (-4) = some (10, [
    .settle 1 (ok (-4)), .handler 2 (ok (-4)), .settle 4 (failed 4),
    .handler 6 (failed 4), .settle 7 (ok 4), .handler 8 (ok 4), .settle 10 (ok 5)], []) := by rfl'
example : events 4 = some (10, [
    .settle 1 (ok 4), .handler 2 (ok 4), .settle 4 (ok 4),
    .settle 7 (ok 4), .handler 8 (ok 4), .settle 10 (ok 5)], []) := by rfl'

private def ts (body : String) (post := "result === x + 1n") := letters
  ("export function use(x: bigint): Promise<bigint> { return " ++ body ++
   "; } function use_ensures(x: bigint, result: bigint): boolean { return " ++ post ++ "; }")

private def js (body : String) (post := "result === x + 1n") := letters
  ("export function use(x) { return " ++ body ++
   "; } function use_ensures(x, result) { return " ++ post ++ "; }")

private def increment := "Promise.resolve(x).then(y => y + 1n)"
private def decrement := "Promise.resolve(x).then(y => y - 1n)"
example : ProgramCorrect (ts increment) (js increment) := by
  apply verify
  · rfl'
  · intro x
    simp [Numeral.digit, File.judge, File.output, File.locals, File.args,
      Seed.eval, Sequence.eval, Stage.eval, Link.eval_success, Link.ok, Callback.apply, ActionCode.eval,
      Arithmetic.eval, Condition.eval, Comparison.eval, Effect.put]

example : ¬ ProgramCorrect (ts decrement) (js decrement) := by
  apply failed_at 0
  rfl'

private def recover := "Promise.reject(x).then(undefined, e => e + 1n)"
example : ProgramCorrect (ts recover) (js recover) := by
  apply verify
  · rfl'
  · intro x
    simp [Numeral.digit, File.judge, File.output, File.locals, File.args,
      Seed.eval, Sequence.eval, Stage.eval, Link.eval_failure, Link.err, Callback.apply, ActionCode.eval,
      Arithmetic.eval, Condition.eval, Comparison.eval, Effect.put]

private def uncaught := "Promise.resolve(x).then(y => { throw y; }, e => e).then(z => z + 1n)"
example : ¬ ProgramCorrect (ts uncaught) (js uncaught) := by
  apply failed_at (-18446744073709551617)
  rfl'
example : (runFile (readJS (js uncaught)) (letters "use") 8).map
    (fun (p, s) => s.promises p) = some (some (.rejected (.thrown (.big 8)))) := by rfl'

private def aliasTS :=
  "Promise.resolve<bigint>(x).then((y: bigint) => { const z: bigint = y + 1n; return z; })"
private def aliasJS := "Promise.resolve(x).then((y) => { const z = y + 1n; return z; })"
example : check (ts aliasTS) (js aliasJS) 1234567890123456789012345678901234567890 =
    some true := by rfl'
private def captured := "Promise.resolve(x).then().then(() => x + 1n)"
example : check (ts captured) (js captured) (-5) = some true := by rfl'
private def shadow := "Promise.resolve(x + 1n).then(x => x)"
example : check (ts shadow) (js shadow) 2 = some true := by rfl'
private def direct := "Promise.resolve(x + 1n)"
example : check (ts direct) (js direct) 9 = some true := by rfl'
example : runFile (readJS emitted) (letters "use_ensures") 5 = none := by rfl'

private def through := "Promise.resolve(x).finally(() => x * x).then(y => y + 1n)"
private def cleanupTS :=
  "Promise.reject<bigint>(x).finally(() => 9n).catch((e: bigint) => e + 1n)"
private def cleanupJS := "Promise.reject(x).finally(() => 9n).catch((e) => e + 1n)"
private def overrideTS :=
  "Promise.resolve(x).finally(() => { throw x + 1n; }).catch((e: bigint) => e)"
private def overrideJS := "Promise.resolve(x).finally(() => { throw x + 1n; }).catch((e) => e)"
private def throwCleanup := "Promise.reject(x).finally(() => { throw x + 1n; })"
private def twice := "Promise.resolve(x + 1n).finally(() => {}).finally(() => x)"
private def conditional := "Promise.resolve(x).finally(() => { if (x < 0n) { throw -x; } return x; })"
private def magnitude := "x < 0n ? result === -x : result === x"

example : ProgramCorrect (ts through) (js through) := by
  apply verify
  · rfl'
  · intro x
    simp [Numeral.digit, File.judge, File.output, File.locals, File.args, Seed.eval,
      Sequence.eval, Stage.eval, Cleanup.eval, Cleanup.restore_success, Link.eval_success, Link.ok,
      Callback.apply, ActionCode.eval, Arithmetic.eval, Condition.eval, Comparison.eval, Effect.put]

example : ProgramCorrect (ts cleanupTS) (js cleanupJS) := by
  apply verify
  · rfl'
  · intro x
    simp [Numeral.digit, File.judge, File.output, File.locals, File.args, Seed.eval,
      Sequence.eval, Stage.eval, Cleanup.eval, Cleanup.restore_success, Link.eval_failure, Link.err,
      Callback.apply, ActionCode.eval, Arithmetic.eval, Condition.eval, Comparison.eval, Effect.put]

example : ProgramCorrect (ts overrideTS) (js overrideJS) := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args,
      Sequence.eval, Stage.eval, Cleanup.eval, Cleanup.restore_failure, Link.eval_failure, Link.err,
      Callback.apply, ActionCode.eval, Arithmetic.eval, Condition.eval, Comparison.eval, Effect.put]

example : ProgramCorrect (ts twice) (js twice) := by
  apply verify
  · rfl'
  · intro x
    simp [Numeral.digit, File.judge, File.output, File.locals, File.args, Seed.eval,
      Sequence.eval, Stage.eval, Cleanup.eval, Cleanup.restore_empty, Cleanup.restore_success, ActionCode.eval,
      Arithmetic.eval, Condition.eval, Comparison.eval, Effect.put]

example : ProgramCorrect (ts (conditional ++ ".catch((e: bigint) => e)") magnitude)
    (js (conditional ++ ".catch((e) => e)") magnitude) := by
  apply verify
  · rfl'
  · intro x
    simp [Source.letters, Numeral.digit, File.judge, File.output, File.locals, File.args,
      Seed.eval, Sequence.eval, Stage.eval, Cleanup.eval, Cleanup.restore_success,
      Cleanup.restore_failure, Cleanup.restore_branch, Link.eval_success, Link.eval_failure,
      Link.eval_branch, Link.ok, Link.err, Callback.apply, ActionCode.eval, Arithmetic.eval,
      Condition.eval, Comparison.eval, Effect.put]
    grind

example : ¬ ProgramCorrect (ts throwCleanup) (js throwCleanup) := by
  apply failed_at 0
  rfl'

example : (runFile (readJS (js throwCleanup)) (letters "use") 7).map
    (fun (p, s) => s.promises p) = some (some (.rejected (.thrown (.big 8)))) := by rfl'

private def schedule (cleanup : Cleanup) : Option (List Nat × Nat × Option Promises.Status) := do
  let s ← start (fun _ => 0) (.success 8) [(Stage.cleanup cleanup).link]
  let t ← cleanupTurns s (cleanup.eval (fun _ => 0))
  return ((t.previous ++ [t.last]).map (·.jobs.length), t.last.next, t.last.promises (promise 1))

-- The thunk, thenable job and adoption run only on a normal cleanup.
example : schedule .empty = some ([2,1,1,0], 5, some (.fulfilled (.big 8))) := by rfl'
example : schedule (.body (.raise (.big 99))) =
    some ([0], 2, some (.rejected (.thrown (.big 99)))) := by rfl'

-- A different emitted callback, missing job, or changed postcondition
-- cannot supply a certificate, even if sample values could coincide.
example : readPair (ts increment) (js decrement) = none := by rfl'
example : readPair (ts through) (js increment) = none := by rfl'
example : readPair (ts cleanupTS) (js overrideJS) = none := by rfl'
example : readJS (js "Promise.resolve(x).finally(y => y)") = none := by rfl'
example : readJS (js "Promise.resolve(x).finally(() => Promise.resolve(x))") = none := by rfl'
example : readJS (js "Promise.resolve(x).finally(() => { mutate(); })") = none := by rfl'
example : readJS (js "Promise.resolve(x).finally(()\n=> x)") = none := by rfl'
example : readPair (ts increment) (js direct) = none := by rfl'
example : readPair (ts increment) (js increment "true") = none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS source = none := by rfl'
example : readJS (letters "export function use(Promise) { return Promise.resolve(Promise); }
    function use_ensures(x, r) { return r === x; }") = none := by rfl'
example : readJS (letters "export function Promise(x) { return Promise.resolve(x); }
    function Promise_ensures(x, r) { return r === x; }") = none := by rfl'
example : readJS (letters "import {Promise} from 'p';" ++ emitted) = none := by rfl'
example : readJS (js "other.resolve(x).then(y => y)") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y => missing)") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(async y => y)") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y => Promise.resolve(y))") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y\n=> y)") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y => { throw\ny; })") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y => { const z = z; return z; })") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y => { return y; mutate(); })") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y => y / 0n)") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y => y + 1)") = none := by rfl'
example : readJS (js "Promise.resolve(x).then(y => y + 1n, e => e, z => z)") = none := by rfl'
example : readJS (js increment "result === y") = none := by rfl'
example : readJS (js increment "result = x") = none := by rfl'
example : readJS (js increment ++ letters "function extra() {}") = none := by rfl'

end ECMA.PromiseChains.ReadTests
