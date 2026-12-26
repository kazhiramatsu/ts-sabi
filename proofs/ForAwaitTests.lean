import ForAwaitLaws

namespace ECMA.ForAwait.Tests
open Objects
open GeneratorDelegate (nextKey returnKey valueKey doneKey)

-- Fixed ordinary objects also exercised by differential/for-await.mjs.
-- 10 is the iterable, 11 the iterator, 12/13 its two next results and
-- 14 the result of return. Hooks validate the receiver and arity.
abbrev Flags := List String

def getter (f : Ref) : Descriptor := ⟨.accessor (some f) none, true, true⟩

def heap : Heap
  | 10 => {props := [(.sym 1, getter 20), (.sym 0, getter 21)]}
  | 11 => {props := [(nextKey, getter 23), (returnKey, getter 27)]}
  | 12 | 13 | 14 => {props := [(doneKey, getter 25), (valueKey, getter 26)]}
  | _ => {}

def receiver (f x : Ref) : Bool :=
  match f with
  | 20 | 21 | 22 => x == 10
  | 25 | 26 => x == 12 || x == 13 || x == 14
  | _ => x == 11

def hooks (flags : Flags) (f : Ref) (self : Val) (args : List Val) : Action Val := fun h => do
  let .ref x := self | none
  _root_.guard (receiver f x && args.length == (if f == 29 then 1 else 0))
  let fault := fun (h : Heap) => abrupt (.thrown (.big f)) h
  match f with
  | 20 =>
    if flags.contains "asyncError" then fault h
    else if flags.contains "asyncBad" then ret (.big 3) h
    else if flags.contains "nullAsync" then ret (.prim .null) h
    else if flags.contains "sync" then ret .undef h
    else ret (.ref 22) h
  | 21 => ret (if flags.contains "noSync" then .undef else .ref 22) h
  | 22 =>
    if flags.contains "iterError" then fault h
    else ret (if flags.contains "iterBad" then .undef else .ref 11) h
  | 23 =>
    if flags.contains "nextGetter" then fault h
    else ret (if flags.contains "nextBad" then .undef else .ref 24) h
  | 24 =>
    let first := (h 11).extensible
    let obj : Obj := {h 11 with
      extensible := false
      props := [(nextKey, ⟨.data .undef true, true, true⟩), (returnKey, getter 27)]}
    let t := put h 11 obj
    if flags.contains "nextError" then fault t
    else if flags.contains "nextReject" then ret (.ref 41) t
    else if flags.contains "nextPrimitive" then ret .undef t
    else if first && flags.contains "nextPromise" then ret (.ref 42) t
    else ret (if first then .ref 12 else .ref 13) t
  | 25 =>
    if (x == 14 && flags.contains "closeDone") || flags.contains "doneError" then fault h
    else ret (.bool (x != 12 || flags.contains "empty")) h
  | 26 =>
    if flags.contains "valueError" then fault h
    else if x == 14 then ret (if flags.contains "closeValueReject" then .ref 41 else .undef) h
    else if flags.contains "valueReject" then ret (.ref 41) h
    else if flags.contains "valuePromise" then ret (.ref 40) h
    else ret (.big 7) h
  | 27 =>
    if flags.contains "returnGetter" then fault h
    else if flags.contains "absent" then ret .undef h
    else if flags.contains "nullReturn" then ret (.prim .null) h
    else ret (if flags.contains "returnBad" then .big 0 else .ref 28) h
  | 28 =>
    let t := put h 15 {extensible := false}
    if flags.contains "returnError" then fault t
    else if flags.contains "returnReject" then ret (.ref 41) t
    else if flags.contains "returnPrimitive" then ret (.big 0) t
    else if flags.contains "returnPromise" then ret (.ref 43) t
    else ret (.ref 14) t
  | 29 =>
    let [v] := args | none
    let t := if flags.contains "late" then
      put h 11 {h 11 with props := [(returnKey, getter 30)]} else h
    if flags.contains "binding" then fault t
    else ret (match v with | .ref _ => .big 777 | _ => v) t
  | 30 => fault h
  | _ => none

def config (flags : Flags) : Config :=
  { host := { hooks := hooks flags, callable := fun f => 20 ≤ f && f ≤ 30 }
    wrapper := (50 + ·) }

def initial : AsyncFunctions.State :=
  { world := { heap, promises := fun
      | 40 => some (.fulfilled (.big 9))
      | 41 => some (.rejected (.thrown (.big 41)))
      | 42 => some (.fulfilled (.ref 12))
      | 43 => some (.fulfilled (.ref 14))
      | _ => none }
    fresh := 100 }

def visit (flags : Flags) (sum : Int) (v : Val) : Visit Int :=
  Visit.bindValue (call (hooks flags) 29 (.ref 11) [v]) fun
    | .prim (.big n) =>
      if flags.contains "break" then .leave (sum+n)
      else if flags.contains "throw" then .raised (.thrown (.big (-7)))
      else if flags.contains "return" then .returned (.big (n+1))
      else if flags.contains "await" then .statement (.awaiting (.big n) .ret) fun
        | .returned value => .returned value
        | .raised err => .raised err
        | _ => .more sum
      else .more (sum+n)
    | _ => .raised (.error .typeError)

def body (flags : Flags) (pulls := 2) :=
  forAwait (config flags) 10 pulls 0 (visit flags) fun n => .ret (.big n)

def drain (host : Promises.Host) : Nat → AsyncFunctions.State → Option AsyncFunctions.State
  | 0, s => if s.world.jobs.isEmpty then some s else none
  | n+1, s => do
    if s.world.jobs.isEmpty then return s
    let (s, none) ← AsyncFunctions.step host s | none
    drain host n s

inductive Result where
  | ok (n : Int)
  | thrown (n : Int)
  | typeError
  | unexpected
  deriving Repr, DecidableEq

def outcome : Promises.Status → Result
  | .fulfilled (.prim (.big n)) => .ok n
  | .rejected (.thrown (.prim (.big n))) => .thrown n
  | .rejected (.error .typeError) => .typeError
  | _ => .unexpected

def calls (s : AsyncFunctions.State) := s.world.events.filterMap fun
  | .object (.call f _ _) => some f
  | _ => none

def observe (flags : Flags) (pulls := 2) : Option (Result × List Nat × Bool × Nat) := do
  let host := (config flags).host
  let (p,s) ← AsyncFunctions.start host (body flags pulls) initial
  let t ← drain host 10 s
  let status ← t.world.promises p
  return (outcome status, calls t, !(t.world.heap 15).extensible, t.nextTag)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

-- Mutating next during its first call cannot affect the cached method.
example : observe ["native"] =
    some (.ok 7, [20,22,23,24,25,26,29,24,25], false, 2) := by rfl'
example : observe ["empty","valueError"] = some (.ok 0, [20,22,23,24,25], false, 1) := by rfl'
example : observe ["return"] =
    some (.ok 8, [20,22,23,24,25,26,29,27,28], true, 2) := by rfl'
example : observe ["break","returnReject"] =
    some (.thrown 41, [20,22,23,24,25,26,29,27,28], true, 2) := by rfl'
example : observe ["throw","returnReject"] =
    some (.thrown (-7), [20,22,23,24,25,26,29,27,28], true, 2) := by rfl'
example : observe ["binding","returnError"] =
    some (.thrown 29, [20,22,23,24,25,26,29,27,28], true, 1) := by rfl'
example : observe ["return","returnPrimitive"] =
    some (.typeError, [20,22,23,24,25,26,29,27,28], true, 2) := by rfl'
example : observe ["return","late"] =
    some (.thrown 30, [20,22,23,24,25,26,29,30], false, 1) := by rfl'
example : observe ["return","absent"] =
    some (.ok 8, [20,22,23,24,25,26,29,27], false, 1) := by rfl'
example : observe ["return","valuePromise"] =
    some (.ok 778, [20,22,23,24,25,26,29,27,28], true, 2) := by rfl'
example : observe ["sync","return","valuePromise"] =
    some (.ok 10, [20,21,22,23,24,25,26,29,27,28,25,26], true, 4) := by rfl'
example : observe ["sync","valueReject","returnError"] =
    some (.thrown 41, [20,21,22,23,24,25,26,27,28], true, 2) := by rfl'
example : observe ["sync","valueReject"] =
    some (.thrown 41, [20,21,22,23,24,25,26,27,28], true, 2) := by rfl'
example : observe ["sync","valueReject","returnGetter"] =
    some (.thrown 41, [20,21,22,23,24,25,26,27], false, 2) := by rfl'
example : observe ["sync","valueReject","returnPrimitive"] =
    some (.thrown 41, [20,21,22,23,24,25,26,27,28], true, 2) := by rfl'
example : observe ["sync","valueReject","absent"] =
    some (.thrown 41, [20,21,22,23,24,25,26,27], false, 2) := by rfl'
example : observe ["sync","empty","valueReject"] =
    some (.thrown 41, [20,21,22,23,24,25,26], false, 2) := by rfl'
example : observe ["sync","return","closeValueReject"] =
    some (.thrown 41, [20,21,22,23,24,25,26,29,27,28,25,26], true, 4) := by rfl'

-- ECMA-262 (2025) §§27.1.6.2.1–2 and 27.1.6.4. The differential
-- reports these four rules separately on engines with known deviations.
example : observe ["sync","nextError"] =
    some (.thrown 24, [20,21,22,23,24], false, 1) := by rfl'
example : observe ["sync","nextPrimitive"] =
    some (.typeError, [20,21,22,23,24], false, 1) := by rfl'
example : observe ["sync","empty","valueError"] =
    some (.thrown 26, [20,21,22,23,24,25,26], false, 1) := by rfl'
example : observe ["sync","throw","returnGetter"] =
    some (.thrown (-7), [20,21,22,23,24,25,26,29,27], false, 3) := by rfl'

-- A pull limit does not create a JS exception.
example : observe ["native"] 1 = none := by rfl'
example : observe ["native"] 0 = none := by rfl'

end ECMA.ForAwait.Tests
