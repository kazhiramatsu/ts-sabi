import PromiseDeferredContract

namespace ECMA.Promises.Deferred.ReadTests
open _root_.Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def tsSettled := _root_.Source.letters "export function deferredSettled(x: bigint): Promise<PromiseSettledResult<bigint>[]> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.allSettled([first.promise, second.promise]);
    second.reject(x + 1n);
    first.resolve(x - 1n);
    second.resolve(42n);
    first.reject(0n);
    return out;
}

function deferredSettled_ensures(x: bigint, result: PromiseSettledResult<bigint>[]): boolean {
    return result[0].status === \"fulfilled\" && result[0].value === x - 1n &&
        result[1].status === \"rejected\" && result[1].reason === x + 1n;
}
"
private def jsSettled := _root_.Source.letters "export function deferredSettled(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    const out = Promise.allSettled([first.promise, second.promise]);
    second.reject(x + 1n);
    first.resolve(x - 1n);
    second.resolve(42n);
    first.reject(0n);
    return out;
}
function deferredSettled_ensures(x, result) {
    return result[0].status === \"fulfilled\" && result[0].value === x - 1n &&
        result[1].status === \"rejected\" && result[1].reason === x + 1n;
}
"
private def tsAny := _root_.Source.letters "export function deferredAny(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    if (x < 0n) {
        second.reject(x);
    } else {
        second.resolve(x + 1n);
    }
    first.resolve(1n + x);
    second.resolve(42n);
    return out;
}

function deferredAny_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
"
private def jsAny := _root_.Source.letters "export function deferredAny(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    const out = Promise.any([first.promise, second.promise]);
    if (x < 0n) {
        second.reject(x);
    }
    else {
        second.resolve(x + 1n);
    }
    first.resolve(1n + x);
    second.resolve(42n);
    return out;
}
function deferredAny_ensures(x, result) {
    return result === x + 1n;
}
"
private def tsRejects := _root_.Source.letters "export function deferredRejects(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    second.reject(x + 1n);
    first.reject(x - 1n);
    first.resolve(0n);
    return out;
}

function deferredRejects_rejects(x: bigint, error: AggregateError): boolean {
    return error.errors[0] === x - 1n && error.errors[1] === x + 1n;
}
"
private def jsRejects := _root_.Source.letters "export function deferredRejects(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    const out = Promise.any([first.promise, second.promise]);
    second.reject(x + 1n);
    first.reject(x - 1n);
    first.resolve(0n);
    return out;
}
function deferredRejects_rejects(x, error) {
    return error.errors[0] === x - 1n && error.errors[1] === x + 1n;
}
"
private def tsBroken := _root_.Source.letters "export function deferredBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    return out;
}

function deferredBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x - 1n;
}
"
private def jsBroken := _root_.Source.letters "export function deferredBroken(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    const out = Promise.any([first.promise, second.promise]);
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    return out;
}
function deferredBroken_ensures(x, result) {
    return result === x - 1n;
}
"
private def tsPending := _root_.Source.letters "export function deferredPending(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    const out = Promise.any([first.promise, second.promise]);
    first.reject(x);
    first.resolve(x);
    return out;
}

function deferredPending_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
"
private def jsPending := _root_.Source.letters "export function deferredPending(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    const out = Promise.any([first.promise, second.promise]);
    first.reject(x);
    first.resolve(x);
    return out;
}
function deferredPending_ensures(x, result) {
    return result === x;
}
"

set_option linter.unusedSimpArgs false in
example : ProgramCorrect tsSettled jsSettled := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

set_option linter.unusedSimpArgs false in
example : ProgramCorrect tsAny jsAny := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

set_option linter.unusedSimpArgs false in
example : ProgramCorrect tsRejects jsRejects := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

private def tsEarly := _root_.Source.letters "export function deferredEarly(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.any([first.promise, second.promise]);
    return out;
}

function deferredEarly_ensures(x: bigint, result: bigint): boolean {
    return result === x - 1n;
}
"
private def jsEarly := _root_.Source.letters "export function deferredEarly(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.any([first.promise, second.promise]);
    return out;
}
function deferredEarly_ensures(x, result) {
    return result === x - 1n;
}
"
private def tsMixed := _root_.Source.letters "export function deferredMixed(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    const out = Promise.any([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out;
}

function deferredMixed_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
"
private def jsMixed := _root_.Source.letters "export function deferredMixed(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    second.resolve(x + 1n);
    const out = Promise.any([first.promise, second.promise]);
    first.resolve(x - 1n);
    return out;
}
function deferredMixed_ensures(x, result) {
    return result === x + 1n;
}
"
private def tsEarlyBroken := _root_.Source.letters "export function deferredEarlyBroken(x: bigint): Promise<bigint> {
    const first = Promise.withResolvers<bigint>();
    const second = Promise.withResolvers<bigint>();
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.any([first.promise, second.promise]);
    return out;
}

function deferredEarlyBroken_ensures(x: bigint, result: bigint): boolean {
    return result === x + 1n;
}
"
private def jsEarlyBroken := _root_.Source.letters "export function deferredEarlyBroken(x) {
    const first = Promise.withResolvers();
    const second = Promise.withResolvers();
    second.resolve(x + 1n);
    first.resolve(x - 1n);
    const out = Promise.any([first.promise, second.promise]);
    return out;
}
function deferredEarlyBroken_ensures(x, result) {
    return result === x + 1n;
}
"

set_option linter.unusedSimpArgs false in
example : ProgramCorrect tsEarly jsEarly := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

set_option linter.unusedSimpArgs false in
example : ProgramCorrect tsMixed jsMixed := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

private theorem earlyWrong : check tsEarlyBroken jsEarlyBroken 0 = some false := by rfl'
example : ¬ ProgramCorrect tsEarlyBroken jsEarlyBroken := failed_at 0 earlyWrong
example : ∃ f, Corresponds tsEarlyBroken jsEarlyBroken f ∧ Witness tsEarlyBroken jsEarlyBroken f 0
    (.winner (-1)) ∧ Answer.winner (-1) ≠ f.required 0 := wrong_result earlyWrong (by rfl')
example : required tsEarlyBroken jsEarlyBroken 0 = some (.winner 1) := by rfl'

private theorem bad : check tsBroken jsBroken 0 = some false := by rfl'
example : ¬ ProgramCorrect tsBroken jsBroken := failed_at 0 bad
example : ∃ f, Corresponds tsBroken jsBroken f ∧ Witness tsBroken jsBroken f 0 (.winner 1) ∧
    Answer.winner 1 ≠ f.required 0 := wrong_result bad (by rfl')
example : required tsBroken jsBroken 0 = some (.winner (-1)) := by rfl'

private theorem stalled : terminal tsPending jsPending 0 = some .pending := by rfl'
example : ¬ ProgramCorrect tsPending jsPending := failed_at 0 (pending_result stalled).1
example : ∃ f t, Corresponds tsPending jsPending f ∧
    execute f.method (f.commands 0) (f.jobs 0) = some t ∧
    Combinators.Source.PendingForever arena t := (pending_result stalled).2

example : ∃ f t, Corresponds tsPending jsPending f ∧
    mixedExecute f.method (f.early 0) (f.late 0) (f.jobs 0) = some t ∧
    Combinators.Source.PendingForever arena t := (mixed_pending_result stalled).2

-- Small paired inputs also isolate rejection of altered call order,
-- accidental shadowing of Promise, and malformed postconditions.
private def source := letters "export function f(x:bigint):Promise<bigint>{
const a=Promise.withResolvers<bigint>();const b=Promise.withResolvers<bigint>();
const t=Promise.any([a.promise,b.promise]);a.resolve(x);b.resolve(0n);return t;}
function f_ensures(x:bigint,r:bigint):boolean{return r===x;}"

private def target (calls := "a.resolve(x);b.resolve(0n);") (param := "x") (name := "f")
    (args := "a.promise,b.promise") (post := "r===x") (prior := "") :=
  letters ("export function " ++ name ++ "(" ++ param ++ "){" ++
    "const a=Promise.withResolvers();const b=Promise.withResolvers();" ++
    prior ++ "const t=Promise.any([" ++ args ++ "]);" ++ calls ++ "return t;}" ++
    "function " ++ name ++ "_ensures(x,r){return " ++ post ++ ";}")

example : check source (target) 340282366920938463463374607431768211457 = some true := by rfl'
example : readPair source (target "b.resolve(0n);a.resolve(x);") = none := by decide +kernel
example : readPair source (target (post := "r===0n")) = none := by decide +kernel
example : readJS (target (param := "Promise")) = none := by decide +kernel
example : readJS (target (name := "Promise")) = none := by decide +kernel
example : readJS (target (args := "b.promise,a.promise")) = none := by decide +kernel
-- Even with the same settlement order and result, moving registration
-- across a settling request changes the source history.
example : readPair source (target "b.resolve(0n);" (prior := "a.resolve(x);")) = none :=
  by decide +kernel
#guard readJS (target (prior := "a.resolve(t);")) = none
#guard readJS (target (prior := "return t;")) = none
#guard readJS (target (prior := "if(x>0n){a.resolve(x);}")) = none
#guard readJS (target (args := "b.promise,b.promise")) = none
#guard readJS (target (args := "a.promise")) = none
#guard readJS (target (args := "a,b")) = none
#guard readJS (target (param := "b")) = none
#guard readJS (target "a.resolve(missing);") = none
#guard readJS (target "a.resolve(0n);a.resolve(missing);") = none
#guard readJS (target "a.resolve(b.promise);") = none
#guard readJS (target "a.resolve(x,0n);") = none
#guard readJS (target "if(x>0n){a.resolve(x);}") = none
#guard readJS (target "b.resolve=a.resolve;") = none
#guard readJS (target (post := "true")) = none
#guard readJS (target (post := "r==x")) = none

private def contract? (m : Method) (reject : Bool) (s : String) : Option Contract := do
  let items ← Reader.items (letters ("return " ++ s ++ ";"))
  Reader.contract m reject (letters "x") (letters "r") 160 items

example : contract? .allSettled false
    "r[0].status==='fulfilled'&&r[0].reason===x&&r[1].status==='rejected'&&r[1].reason===x" =
    none := by decide +kernel
example : contract? .any true "r.errors[1]===x&&r.errors[0]===x" = none := by decide +kernel
#guard contract? .allSettled false
  "r[0].status==='fulfilled'&&r[0].value===x&&r[1].status==='rejected'&&r[0].reason===x" = none
#guard contract? .allSettled false
  "r[0].status==='fulfilled'&&r[0].value===x&&r[1].status==='rejected'&&r[1].value===x" = none
#guard contract? .allSettled false "r[0].status==='fulfilled'&&r[0].value===x" = none
#guard contract? .any true "r.errors[0]===x&&r.errors[0]===x" = none
#guard contract? .any false "r.errors[0]===x&&r.errors[1]===x" = none
#guard contract? .any true "r===x" = none

-- Summaries below are compact pairs. The differential also compiles
-- and compares the exact text and emitted JS of each checked-in fixture.
private def small (typed : Bool) (method prior later check : String) (reject : Bool := false) :=
  let arg := if typed then ":bigint" else ""
  let gen := if typed then "<bigint>" else ""
  let ty := if method == "all" then "bigint[]" else "bigint"
  let ann := if typed then ":Promise<" ++ ty ++ ">" else ""
  let output := if typed then ":" ++ (if reject then "bigint" else ty) else ""
  let boolean := if typed then ":boolean" else ""
  let post := if reject then "f_rejects" else "f_ensures"
  letters ("export function f(x" ++ arg ++ ")" ++ ann ++ "{" ++
    "const a=Promise.withResolvers" ++ gen ++ "();const b=Promise.withResolvers" ++ gen ++ "();" ++
    prior ++ "const t=Promise." ++ method ++ "([a.promise,b.promise]);" ++ later ++ "return t;}" ++
    "function " ++ post ++ "(x" ++ arg ++ ",r" ++ output ++ ")" ++ boolean ++ "{return " ++ check ++ ";}")

private def race (typed : Bool) :=
  small typed "race" "b.reject(x+1n);a.resolve(x-1n);" "a.reject(0n);" "r===x-1n"
private def raceReject (typed : Bool) :=
  small typed "race" "b.reject(x+1n);" "a.resolve(x-1n);" "r===x+1n" true
private def raceBroken (typed : Bool) :=
  small typed "race" "b.reject(x+1n);" "a.resolve(x-1n);" "r===x-1n"
private def allValues (typed : Bool) :=
  small typed "all" "b.resolve(x+1n);" "a.resolve(x-1n);b.reject(x);" "r[0]===x-1n&&r[1]===x+1n"
private def allReject (typed : Bool) :=
  small typed "all" "" "b.reject(x+1n);b.resolve(0n);" "r===x+1n" true
private def allBroken (typed : Bool) :=
  small typed "all" "b.resolve(x+1n);" "a.resolve(x-1n);" "r[0]===x+1n&&r[1]===x-1n"
private def allPending (typed : Bool) :=
  small typed "all" "b.resolve(x+1n);" "b.reject(x);" "r[0]===x-1n&&r[1]===x+1n"

set_option linter.unusedSimpArgs false in
example : ProgramCorrect (race true) (race false) := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

set_option linter.unusedSimpArgs false in
example : ProgramCorrect (raceReject true) (raceReject false) := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

set_option linter.unusedSimpArgs false in
example : ProgramCorrect (allValues true) (allValues false) := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

set_option linter.unusedSimpArgs false in
example : ProgramCorrect (allReject true) (allReject false) := by
  apply verify
  · rfl'
  · intro x
    simp [_root_.Source.letters, Numeral.digit, File.judge, File.output, File.required, File.commands, File.early, File.late,
      reactionOrder, History.arrayOrder, History.replay, history,
      Statement.eval, Request.eval, Payload.eval, environment, Contract.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.Effect.put, History.add, expected] <;> grind

private theorem wrongRace : check (raceBroken true) (raceBroken false) 0 = some false := by rfl'
example : ¬ ProgramCorrect (raceBroken true) (raceBroken false) := failed_at 0 wrongRace
example : ∃ f, Corresponds (raceBroken true) (raceBroken false) f ∧
    Witness (raceBroken true) (raceBroken false) f 0 (.rejection 1) ∧
    Answer.rejection 1 ≠ f.required 0 := wrong_result wrongRace (by rfl')
private theorem wrongAll : check (allBroken true) (allBroken false) 0 = some false := by rfl'
example : ¬ ProgramCorrect (allBroken true) (allBroken false) := failed_at 0 wrongAll
example : ∃ f, Corresponds (allBroken true) (allBroken false) f ∧
    Witness (allBroken true) (allBroken false) f 0 (.values (-1) 1) ∧
    Answer.values (-1) 1 ≠ f.required 0 := wrong_result wrongAll (by rfl')
private theorem pendingAll : terminal (allPending true) (allPending false) 0 = some .pending := by rfl'
example : ¬ ProgramCorrect (allPending true) (allPending false) :=
  failed_at 0 (mixed_pending_result pendingAll).1
example : readPair (race true) (raceBroken false) = none := by decide +kernel
example : contract? .all false "r[1]===x&&r[0]===x" = none := by decide +kernel
#guard contract? .all true "r.errors[0]===x&&r.errors[1]===x" = none
#guard contract? .all false "r===x" = none
#guard contract? .race true "r[0]===x&&r[1]===x" = none
#guard contract? .race false "r===x&&r===x" = none

end ECMA.Promises.Deferred.ReadTests
