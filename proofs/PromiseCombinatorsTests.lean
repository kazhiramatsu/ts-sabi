import PromiseCombinatorsLaws

namespace ECMA.Promises.Combinators.Tests
open Objects

def arena : Arena := {
  target := 100
  firstTag := 20
  arrayProto := some 40
  objectProto := some 41
  aggregateProto := some 42
  errorAt := fun _ _ => some 43 }

def failure (n : Int) : Outcome := .error (.thrown (.big n))
def success (n : Int) : Outcome := .ok (.big n)

def status (run : Option Session) : Option Status := run.bind fun r => r.state.promises arena.target

def read (run : Session) (ref : Ref) (key : Key) : Option Val := do
  let found ← (run.state.heap ref).own key
  let .data value _ := found.kind | none
  return value

def entry (run : Option Session) (index : Nat) : Option Val :=
  run.bind fun r => read r arena.array (.index index)

def field (run : Option Session) (index : Nat) (key : Key) : Option Val := do
  let .ref ref ← entry run index | none
  read (← run) ref key

def dispatchOne (host : Host) (run : Session) : Option Session := do
  let (next, none) ← turn host run | none
  return next

def empty (kind : Kind) := start {} kind arena [] {}

example : status (empty .all) = some (.fulfilled (.ref arena.array)) := by rfl'
example : status (empty .allSettled) = some (.fulfilled (.ref arena.array)) := by rfl'
example : status (empty .any) = some (.rejected (.thrown (.ref arena.aggregate))) := by rfl'
example : (empty .any).map (fun r => (r.state.heap arena.aggregate).own errorsKey) =
    some (some {kind := .data (.ref arena.array) true, enumerable := false}) := by rfl'
example : (empty .all).map (fun r => (r.state.heap arena.array).own lengthKey) =
    some (some {kind := .data (.prim (.num (.fromBig 0))) true,
                enumerable := false, configurable := false}) := by rfl'
example : (empty .race).map (fun r => (r.state.promises arena.target, r.state.jobs)) =
    some (some (.pending []), []) := by rfl'

def pair (kind : Kind) : Option Session := do
  let (_, s) ← create 1 {}
  let (_, s) ← create 2 s
  start {} kind arena [.ref 1, .ref 2] s

def secondFirst (kind : Kind) (second : Outcome) : Option Session := do
  let r ← pair kind
  let s ← forward {} ⟨2, 1⟩ second r.state
  dispatchOne {} {r with state := s}

def reversed (kind : Kind) (first second : Outcome) : Option Session := do
  let r ← secondFirst kind second
  let s ← forward {} ⟨1, 0⟩ first r.state
  dispatchOne {} {r with state := s}

example : status (secondFirst .all (success 2)) = some (.pending []) := by rfl'
example : status (secondFirst .all (failure 2)) = some (.rejected (.thrown (.big 2))) := by rfl'
example : status (secondFirst .any (failure 2)) = some (.pending []) := by rfl'
example : status (secondFirst .any (success 2)) = some (.fulfilled (.big 2)) := by rfl'
example : status (secondFirst .allSettled (failure 2)) = some (.pending []) := by rfl'
example : status (reversed .race (failure 1) (success 2)) = some (.fulfilled (.big 2)) := by rfl'
example : status (reversed .race (success 1) (failure 2)) =
    some (.rejected (.thrown (.big 2))) := by rfl'
example : status (reversed .all (failure 1) (failure 2)) =
    some (.rejected (.thrown (.big 2))) := by rfl'
example : status (reversed .any (success 1) (success 2)) = some (.fulfilled (.big 2)) := by rfl'

def ordered := reversed .all (success 1) (success 2)
def snapshots := reversed .allSettled (success 1) (failure 2)
def errors := reversed .any (failure 1) (failure 2)
example : (status ordered, entry ordered 0, entry ordered 1, entry ordered 2) =
    (some (.fulfilled (.ref arena.array)), some (.big 1), some (.big 2), none) := by rfl'
example : (status snapshots, field snapshots 0 statusKey, field snapshots 0 valueKey,
    field snapshots 0 reasonKey) =
    (some (.fulfilled (.ref arena.array)), some fulfilledText, some (.big 1), none) := by rfl'
example : (field snapshots 1 statusKey, field snapshots 1 reasonKey, field snapshots 1 valueKey) =
    (some rejectedText, some (.big 2), none) := by rfl'
example : (status errors, entry errors 0, entry errors 1) =
    (some (.rejected (.thrown (.ref arena.aggregate))), some (.big 1), some (.big 2)) := by rfl'
example : status (start {} .all arena [.undef] {}) = some (.pending []) := by rfl'
example : entry (start {} .all arena [.undef] {} >>= dispatchOne {}) 0 = some .undef := by rfl'

-- Two occurrences of one native promise require two callbacks. A plain
-- middle value queues its reaction before the promise is settled.
def repeated : Option Session := do
  let (p, s) ← create 1 {}
  let r ← start {} .all arena [.ref 1, .big 9, .ref 1] s
  let s ← resolve {} p (.big 4) r.state
  return {r with state := s}

example : repeated.map (fun r => r.state.jobs) = some [
    .reaction (.resume 21) (success 9), .reaction (.resume 20) (success 4),
    .reaction (.resume 22) (success 4)] := by rfl'
def repeatedDone := repeated >>= dispatchOne {} >>= dispatchOne {} >>= dispatchOne {}
example : (entry repeatedDone 0, entry repeatedDone 1, entry repeatedDone 2) =
    (some (.big 4), some (.big 9), some (.big 4)) := by rfl'

-- A hostile thenable invokes both callbacks and throws after resolution.
def thenHost : Host where
  callable := (· == 9)
  thenBody := fun fn receiver _ _ =>
    if fn == 9 && receiver == 8 then
      some [.resolve (.big 7), .resolve (.big 8), .reject (.thrown (.big 9)), .raise (.thrown .undef)]
    else none

def thenState : State := {
  heap := fun
    | 8 => {props := [(thenKey, data (.ref 9))]}
    | _ => {} }

def hostile (kind : Kind) : Option Session :=
  start thenHost kind arena [.ref 8, .big 3] thenState >>=
    dispatchOne thenHost >>= dispatchOne thenHost >>= dispatchOne thenHost

example : (entry (hostile .all) 0, entry (hostile .all) 1) =
    (some (.big 7), some (.big 3)) := by rfl'
example : status (hostile .race) = some (.fulfilled (.big 3)) := by rfl'
example : status (hostile .any) = some (.fulfilled (.big 3)) := by rfl'

-- Exercise element functions directly as well as through native PromiseResolve.
example : (pair .all >>= notify {} 0 (success 1) >>= notify {} 0 (success 2)).map
    (fun r => (r.frame.remaining, r.frame.slots, r.state.promises arena.target)) =
    some (1, [some (success 1), none], some (.pending [])) := by rfl'
example : (pair .allSettled >>= notify {} 0 (failure 1) >>= notify {} 0 (success 2)).map
    (fun r => (r.frame.remaining, r.frame.slots)) =
    some (1, [some (failure 1), none]) := by rfl'
example : (pair .any >>= notify {} 0 (failure 1) >>= notify {} 0 (failure 2)).map
    (fun r => (r.frame.remaining, r.frame.slots)) =
    some (1, [some (failure 1), none]) := by rfl'

def foreignResume : Option (Session × Option Resume) := do
  let s ← construct {} 1 [.resolve (.big 1)] {}
  let s ← subscribe 1 7 s
  let r ← start {} .all arena [.big 5] s
  turn {} r

example : foreignResume.map (fun (r, tag) => (r.state.jobs, tag)) =
    some ([.reaction (.resume 20) (success 5)], some (7, success 1)) := by rfl'

def awaitTarget : Option (Session × Option Resume) := do
  let r ← start {} .all arena [.big 5] {}
  let s ← subscribe arena.target 99 r.state
  let next ← dispatchOne {} {r with state := s}
  turn {} next

example : awaitTarget.map Prod.snd = some (some (99, .ok (.ref arena.array))) := by rfl'
end ECMA.Promises.Combinators.Tests
