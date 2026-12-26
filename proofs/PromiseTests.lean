import PromiseLaws

namespace ECMA.Promises.Tests
open Objects

-- Shared with the executable differential checks in PromiseCases.lean.
def failed : Abrupt := .thrown (.big 8)
def wrong : Abrupt := .error .typeError
def status (p : Ref) (s : Option State) := s.bind fun t => t.promises p
def turn (host : Host) (s : State) := (step host s).map Prod.fst

example : status 1 (construct {} 1 [] {}) = some (.pending []) := by rfl
example : status 1 (construct {} 1 [.resolve (.big 3), .reject failed, .raise wrong] {}) =
    some (.fulfilled (.big 3)) := by rfl
example : status 1 (construct {} 1 [.reject failed, .resolve (.big 3), .raise wrong] {}) =
    some (.rejected failed) := by rfl
example : status 1 (construct {} 1 [.raise failed, .resolve (.big 3)] {}) =
    some (.rejected failed) := by rfl
example : status 1 (construct {} 1 [.resolve (.ref 1)] {}) = some (.rejected wrong) := by rfl
example : (construct {} 1 [] {} >>= create 1) = none := by rfl
example : (construct {} 1 [] {} >>= reject ⟨2, 0⟩ failed) = none := by rfl
example : step {} {} = none := by rfl
example : (promiseResolve {} 1 (.big 7) {}).map (fun (p, s) => (p, s.promises p, s.jobs)) =
    some (1, some (.fulfilled (.big 7)), []) := by rfl
example : (construct {} 1 [.reject failed] {} >>= promiseResolve {} 2 (.ref 1)).map
    (fun (p, s) => (p, s.next, s.promises 2)) = some (1, 1, none) := by rfl

def waiters : Option State := do
  let (pair, s) ← create 1 {}
  let s ← subscribe 1 6 s
  let s ← subscribe 1 2 s
  let s ← reject pair failed s
  subscribe 1 5 s

example : waiters.map State.jobs = some [.reaction (.resume 6) (.error failed),
    .reaction (.resume 2) (.error failed), .reaction (.resume 5) (.error failed)] := by rfl'
example : (waiters >>= step {}).map (fun (s, tag) => (s.jobs, tag)) = some
    ([.reaction (.resume 2) (.error failed), .reaction (.resume 5) (.error failed)],
      some (6, .error failed)) := by rfl'

-- Following a pending promise locks the original resolver immediately.
-- A second pair, made during the thenable job, can forward the settlement.
def following : Option State := do
  let s ← construct {} 1 [] {}
  let s ← construct {} 2 [.resolve (.ref 1), .reject failed] s
  subscribe 2 9 s

example : following.map (fun s => (s.cells 1, s.promises 2, s.jobs)) =
    some (some (2, true), some (.pending [.resume 9]), [.thenable 2 1 0]) := by rfl'
example : (following >>= turn {}).map (fun s => (s.cells 2, s.promises 1, s.jobs)) =
    some (some (2, false), some (.pending [.adopt ⟨2, 2⟩]), []) := by rfl'
example : (following >>= turn {} >>= resolve {} ⟨1, 0⟩ (.big 4) >>= turn {}).map
    (fun s => (s.promises 2, s.jobs)) =
    some (some (.fulfilled (.big 4)), [.reaction (.resume 9) (.ok (.big 4))]) := by rfl'
example : (following >>= reject ⟨1, 0⟩ failed >>= turn {} >>= turn {}).map
    (fun s => (s.promises 2, s.jobs)) =
    some (some (.rejected failed), [.reaction (.resume 9) (.error failed)]) := by rfl'

def cycle : Option State := do
  let (a, s) ← create 1 {}
  let (b, s) ← create 2 s
  let s ← resolve {} a (.ref 2) s
  let s ← resolve {} b (.ref 1) s
  turn {} (← turn {} s)

-- A cycle of two distinct promises does not trigger the self-resolution check.
example : cycle.map (fun s => (s.promises 1, s.promises 2, s.jobs)) =
    some (some (.pending [.adopt ⟨2, 3⟩]), some (.pending [.adopt ⟨1, 2⟩]), []) := by rfl'

private def inherited (descriptor : Property) : State :=
  { heap := fun
    | 10 => {proto := some 11}
    | 11 => {props := [(thenKey, {kind := descriptor})]}
    | _ => {} }

private def effectAndThrow : Action Val := do
  commit 12 {proto := some 13} (.prototype 12 (some 13))
  abrupt failed

def host : Host where
  hooks := fun fn self args =>
    match fn, self, args with
    | 20, .ref 10, [] => ret (.ref 21)
    | 22, .ref 10, [] => effectAndThrow
    | _, _, _ => unsupported
  callable := fun fn => fn == 21 || fn == 22 || fn == 23
  thenBody := fun fn receiver _ _ =>
    match fn, receiver with
    | 21, 10 => some [.resolve (.big 7), .reject failed, .raise wrong]
    | 23, 10 => some [.raise failed]
    | _, _ => none
  handler := fun fn arg =>
    match fn, arg with
    | 22, .ok _ => effectAndThrow
    | 23, .error _ => ret (.big 6)
    | _, _ => unsupported

def inspectThen (descriptor : Property) :=
  construct host 1 [.resolve (.ref 10), .reject wrong] (inherited descriptor)

example : status 1 (inspectThen (.data (.ref 42) true)) =
    some (.fulfilled (.ref 10)) := by rfl'
example : inspectThen (.accessor (some 19) none) = none := by rfl'
example : (inspectThen (.accessor (some 22) none)).map
    (fun s => (s.promises 1, (s.heap 12).proto, s.events, s.jobs)) = some
    (some (.rejected failed), some 13, [.getThen 10, .object (.call 22 (.ref 10) []),
      .object (.prototype 12 (some 13)), .settle 1 (.error failed)], []) := by rfl'

def capture := inspectThen (.accessor (some 20) none)
example : capture.map (fun s => (s.promises 1, s.events, s.jobs)) = some
    (some (.pending []), [.getThen 10, .object (.call 20 (.ref 10) [])],
      [.thenable 1 10 21]) := by rfl'

-- Remove the getter before dispatch. The job calls the captured function
-- once with the original receiver, and a fresh resolver wins over a throw.
example : (capture >>= fun s => turn host {s with heap := put s.heap 11 {}}).map
    (fun s => (s.promises 1, s.cells 1, s.events, s.jobs)) = some
    (some (.fulfilled (.big 7)), some (1, true), [.getThen 10,
      .object (.call 20 (.ref 10) []), .callThen 10 21 ⟨1, 1⟩,
      .settle 1 (.ok (.big 7))], []) := by rfl'
example : status 1 (inspectThen (.data (.ref 23) true) >>= turn host) =
    some (.rejected failed) := by rfl'
example : status 1 (inspectThen (.data (.ref host.promiseThen) true) >>= turn host) =
    some (.rejected wrong) := by rfl'
example : (construct host 1 [.resolve (.big 5), .effect 22 (.ref 10) [], .raise wrong] {}).map
    (fun s => (s.promises 1, (s.heap 12).proto)) =
    some (some (.fulfilled (.big 5)), some 13) := by rfl'

def chained : Option State := do
  let s ← construct host 1 [.resolve (.big 0)] {}
  let s ← chain host 1 2 (.ref 22) .undef s
  let s ← chain host 2 3 .undef (.bool true) s
  chain host 3 4 .undef (.ref 23) s

example : chained.map (fun s => (s.promises 2, s.events)) =
    some (some (.pending [.handlers ⟨3, 2⟩ none none]), [.settle 1 (.ok (.big 0))]) := by rfl'
example : (chained >>= turn host >>= turn host >>= turn host).map
    (fun s => (s.promises 2, s.promises 3, s.promises 4, (s.heap 12).proto, s.jobs, s.events)) =
    some (some (.rejected failed), some (.rejected failed), some (.fulfilled (.big 6)),
      some 13, [], [.settle 1 (.ok (.big 0)), .handler 22 (.ok (.big 0)),
        .object (.prototype 12 (some 13)), .settle 2 (.error failed),
        .settle 3 (.error failed), .handler 23 (.error failed), .settle 4 (.ok (.big 6))]) := by rfl'

-- The handler returns exactly the promise created by the .then call.
def handlerCycle : Option State := do
  let self : Host := {host with handler := fun _ _ => ret (.ref 2)}
  let s ← construct self 1 [.resolve .undef] {}
  let s ← chain self 1 2 (.ref 22) .undef s
  turn self s

example : status 2 handlerCycle = some (.rejected wrong) := by rfl'

-- A previously non-thenable value may have acquired a callable property
-- by the time a second promise adopts the original promise's result.
def changedValue : Option State := do
  let s ← construct host 1 [.resolve (.ref 10)] {}
  let s ← construct host 2 [.resolve (.ref 1)] s
  let s := {s with heap := (inherited (.data (.ref 21) true)).heap}
  let s ← turn host s
  let s ← turn host s
  turn host s

example : changedValue.map (fun s => (s.promises 1, s.promises 2, s.jobs)) =
    some (some (.fulfilled (.ref 10)), some (.fulfilled (.big 7)), []) := by rfl'

end ECMA.Promises.Tests
