import PromiseDeferredDispatch

namespace RaceEntryTests
open ECMA.Promises.Deferred.Entry
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def tsChain := _root_.Source.letters "export function deferredRaceChain(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.race([first.promise, second.promise]);
    if (x < 0n) {
        second.reject(x + 1n);
    } else {
        second.resolve(x);
    }
    first.resolve(x - 1n);
    return out.then(y => y + 1n).catch((e: bigint) => e).finally(() => {});
}

function deferredRaceChain_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
"
private def jsChain := _root_.Source.letters "export function deferredRaceChain(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    const out = Promise.race([first.promise, second.promise]);
    if (x < 0n) {
        second.reject(x + 1n);
    }
    else {
        second.resolve(x);
    }
    first.resolve(x - 1n);
    return out.then(y => y + 1n).catch((e) => e).finally(() => { });
}
function deferredRaceChain_ensures(x, result) {
    return result === x + 1n;
}
"
private def tsFinally := _root_.Source.letters "export function deferredRaceFinally(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.race([first.promise, second.promise]);
    return out.then(y => y + 1n).finally(() => { throw x - 2n; });
}

function deferredRaceFinally_rejects(x: bigint, error: bigint): boolean {
    return error === x - 2n;
}
"
private def jsFinally := _root_.Source.letters "export function deferredRaceFinally(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    second.reject(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.race([first.promise, second.promise]);
    return out.then(y => y + 1n).finally(() => { throw x - 2n; });
}
function deferredRaceFinally_rejects(x, error) {
    return error === x - 2n;
}
"
private def tsChainBroken := _root_.Source.letters "export function deferredRaceChainBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.reject(x + 1n);
    const out = Promise.race([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out.then(y => y + 1n).finally(() => {});
}

function deferredRaceChainBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsChainBroken := _root_.Source.letters "export function deferredRaceChainBroken(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    second.reject(x + 1n);
    const out = Promise.race([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out.then(y => y + 1n).finally(() => { });
}
function deferredRaceChainBroken_ensures(x, result) {
    return result === x;
}
"
private def tsChainPending := _root_.Source.letters "export function deferredRaceChainPending(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.race([first.promise, second.promise]);
    return out.catch((e: bigint) => e).finally(() => { throw x; });
}

function deferredRaceChainPending_rejects(x: bigint, error: bigint): boolean {
    return error === x;
}
"
private def jsChainPending := _root_.Source.letters "export function deferredRaceChainPending(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    const out = Promise.race([first.promise, second.promise]);
    return out.catch((e) => e).finally(() => { throw x; });
}
function deferredRaceChainPending_rejects(x, error) {
    return error === x;
}
"

set_option linter.unusedSimpArgs false in
example : ProgramCorrect tsChain jsChain := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required,
      ECMA.Promises.Deferred.File.output, ECMA.Promises.Deferred.File.required,
      ECMA.Promises.Deferred.File.commands, ECMA.Promises.Deferred.File.early, ECMA.Promises.Deferred.File.late,
      ECMA.Promises.Deferred.reactionOrder, ECMA.Promises.Deferred.History.arrayOrder,
      ECMA.Promises.Deferred.History.replay, ECMA.Promises.Deferred.history,
      ECMA.Promises.Deferred.Statement.eval, ECMA.Promises.Deferred.Request.eval,
      ECMA.Promises.Deferred.Payload.eval, ECMA.Promises.Deferred.environment,
      ECMA.Promises.Deferred.Contract.eval, ECMA.Promises.Deferred.History.add, ECMA.Promises.Deferred.expected,
      ECMA.PromiseRace.predicted, ECMA.PromiseRace.projected, ECMA.PromiseRace.answer, ECMA.PromiseRace.fulfilled, ECMA.PromiseRace.rejected,
      ECMA.PromiseChains.Sequence.eval, ECMA.PromiseChains.Stage.eval, ECMA.PromiseChains.Cleanup.eval,
      ECMA.PromiseChains.Cleanup.restore_empty, ECMA.PromiseChains.Cleanup.restore_success,
      ECMA.PromiseChains.Cleanup.restore_failure, ECMA.PromiseChains.Cleanup.restore_branch,
      ECMA.PromiseChains.Link.eval_success, ECMA.PromiseChains.Link.eval_failure, ECMA.PromiseChains.Link.eval_branch,
      ECMA.PromiseChains.Link.ok, ECMA.PromiseChains.Link.err, ECMA.PromiseChains.Callback.apply,
      ECMA.PromiseChains.ActionCode.eval, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

set_option linter.unusedSimpArgs false in
example : ProgramCorrect tsFinally jsFinally := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required,
      ECMA.Promises.Deferred.File.output, ECMA.Promises.Deferred.File.required,
      ECMA.Promises.Deferred.File.commands, ECMA.Promises.Deferred.File.early, ECMA.Promises.Deferred.File.late,
      ECMA.Promises.Deferred.reactionOrder, ECMA.Promises.Deferred.History.arrayOrder,
      ECMA.Promises.Deferred.History.replay, ECMA.Promises.Deferred.history,
      ECMA.Promises.Deferred.Statement.eval, ECMA.Promises.Deferred.Request.eval,
      ECMA.Promises.Deferred.Payload.eval, ECMA.Promises.Deferred.environment,
      ECMA.Promises.Deferred.Contract.eval, ECMA.Promises.Deferred.History.add, ECMA.Promises.Deferred.expected,
      ECMA.PromiseRace.predicted, ECMA.PromiseRace.projected, ECMA.PromiseRace.answer, ECMA.PromiseRace.fulfilled, ECMA.PromiseRace.rejected,
      ECMA.PromiseChains.Sequence.eval, ECMA.PromiseChains.Stage.eval, ECMA.PromiseChains.Cleanup.eval,
      ECMA.PromiseChains.Cleanup.restore_empty, ECMA.PromiseChains.Cleanup.restore_success,
      ECMA.PromiseChains.Cleanup.restore_failure, ECMA.PromiseChains.Cleanup.restore_branch,
      ECMA.PromiseChains.Link.eval_success, ECMA.PromiseChains.Link.eval_failure, ECMA.PromiseChains.Link.eval_branch,
      ECMA.PromiseChains.Link.ok, ECMA.PromiseChains.Link.err, ECMA.PromiseChains.Callback.apply,
      ECMA.PromiseChains.ActionCode.eval, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put] <;> grind

private theorem failed : check tsChainBroken jsChainBroken 0 = some false := by rfl'
example : ¬ ProgramCorrect tsChainBroken jsChainBroken := failed_at 0 failed
example : ∃ f, Corresponds tsChainBroken jsChainBroken f ∧
    Witness tsChainBroken jsChainBroken f 0 (.rejection 1) ∧
    (.rejection 1 : Answer) ≠ f.required 0 := wrong_result failed (by rfl')
example : required tsChainBroken jsChainBroken 0 = some (.winner 0) := by rfl'
private theorem stalled : terminal tsChainPending jsChainPending 0 = some .pending := by rfl'
example : ¬ ProgramCorrect tsChainPending jsChainPending := failed_at 0 (pending_result stalled).1
example : ∃ f, Corresponds tsChainPending jsChainPending f ∧ PendingForever f 0 :=
  (pending_result stalled).2

private def source := Source.letters "export function f(x:bigint):Promise<bigint>{
const a=Promise.withResolvers<bigint>();const b=Promise.withResolvers<bigint>();
const t=Promise.race([a.promise,b.promise]);a.resolve(x);return t.then(y=>y);}
function f_ensures(x:bigint,r:bigint):boolean{return r===x;}"

private def target (links : String) (method := "race") :=
  Source.letters ("export function f(x){" ++
    "const a=Promise.withResolvers();const b=Promise.withResolvers();" ++
    "const t=Promise." ++ method ++ "([a.promise,b.promise]);a.resolve(x);return t" ++ links ++ ";}" ++
    "function f_ensures(x,r){return r===x;}")

example : check source (target ".then(y=>y)") 340282366920938463463374607431768211457 =
    some true := by rfl'
example : readPair source (target "") = none := by decide +kernel
example : readPair source (target ".then(y=>y+1n)") = none := by decide +kernel
example : readJS (target ".then(y=>y)" "any") = none := by decide +kernel
example : ECMA.Promises.Deferred.readJS (target ".then(y=>y)") = none := by decide +kernel
#guard readJS (target ".then(y=>y).unknown()") = none
#guard readJS (target ".then(y=>a.resolve(y))") = none
#guard readJS (target ".then(y=>Promise.resolve(y))") = none
#guard readJS (target ".then(y\n=>y)") = none
#guard readJS (target ".catch()") = none
#guard readJS (target ".finally(y=>y)") = none
#guard readJS (target ".then(y=>y);return t") = none
#guard readJS (target ".then(y=>y)" "all") = none

end RaceEntryTests
