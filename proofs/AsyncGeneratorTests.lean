import AsyncGeneratorSafety

namespace ECMA.AsyncGenerators.Tests
open Objects
open Generators (Reply)
open Promises (Host)

def failed : Abrupt := .thrown (.big 9)

def execute (body : Body) (cmds : List Command) (host : Host := {})
    (world : Promises.State := {}) : Option State :=
  run host cmds (start body 100 world)

def replies (result : Option State) : Option (List Reply) :=
  result.map fun s => s.history.map Response.reply

def pending (result : Option State) : Option (List Ref) :=
  result.map fun s => s.phase.queue.map fun e => e.pair.promise

def beforeJobs : List Command :=
  [.request (.next (.big 77)), .request (.next (.big 8)), .request (.throw (.big 9))]

def echo : Body := .yield (.big 10) Body.ret

-- The first argument is ignored. A queued next supplies the result of
-- the yield, and the explicit return awaits a second job.
example : pending (execute echo beforeJobs) = some [100,103,105] := by rfl'
example : (execute echo beforeJobs).map (fun s => (s.phase.tag, s.world.jobs)) =
    some (some 102, [.reaction (.resume 102) (.ok (.big 10))]) := by rfl'
example : (execute echo beforeJobs >>= deliver {} 999 (.ok .undef)) = none := by rfl'
example : pending (execute echo (beforeJobs ++ [.job])) = some [103,105] := by rfl'
example : (execute echo (beforeJobs ++ [.job])).map (fun s =>
    (s.world.promises 100, (s.world.heap 101).own valueKey, (s.world.heap 101).own doneKey)) =
    some (some (.fulfilled (.ref 101)), some {kind := .data (.big 10) true},
      some {kind := .data (.bool false) true}) := by rfl'
example : replies (execute echo (beforeJobs ++ [.job, .job])) =
    some [.ok ⟨.big 10, false⟩, .ok ⟨.big 8, true⟩, .error failed] := by rfl'
example : (execute echo (beforeJobs ++ [.job, .job])).map (fun s =>
    (s.world.promises 103, s.world.promises 105, s.world.cells 3, s.phase.queue)) =
    some (some (.fulfilled (.ref 104)), some (.rejected failed), some (105,true), []) := by rfl'

-- An abrupt initial request never enters the body.
def unsupportedBody : Body := .perform unsupported (fun _ => .done)
example : execute unsupportedBody [.request (.next .undef)] = none := by rfl'
example : replies (execute unsupportedBody
    [.request (.throw (.big 9)), .request (.next .undef), .request (.throw (.big 4))]) =
    some [.error failed, .ok ⟨.undef, true⟩, .error (.thrown (.big 4))] := by rfl'

def thenable : Promises.State :=
  { heap := fun
      | 4 => {props := [(Promises.thenKey, {kind := .data (.ref 8) true})]}
      | _ => {} }

def thenHost (body : List Promises.Command) : Host :=
  { callable := fun f => f == 8
    thenBody := fun f receiver _ _ =>
      if f == 8 && receiver == 4 then some body else none }

def drainQueue : List Command :=
  [.request (.return (.ref 4)), .request (.next .undef), .request (.throw (.big 9))]

def fulfill : Host := thenHost [.resolve (.big 12), .reject failed]
def reject : Host := thenHost [.reject failed, .resolve (.big 12)]

-- AwaitReturn keeps the head until both the thenable job and its
-- reaction have run. A failed return also drains every older waiter.
example : (execute unsupportedBody drainQueue fulfill thenable).map (fun s => s.world.jobs) =
    some [.thenable 102 4 8] := by rfl'
example : pending (execute unsupportedBody (drainQueue ++ [.job]) fulfill thenable) =
    some [100,103,105] := by rfl'
example : replies (execute unsupportedBody (drainQueue ++ [.job, .job]) fulfill thenable) =
    some [.ok ⟨.big 12,true⟩, .ok ⟨.undef,true⟩, .error failed] := by rfl'
example : replies (execute unsupportedBody (drainQueue ++ [.job, .job]) reject thenable) =
    some [.error failed, .ok ⟨.undef,true⟩, .error failed] := by rfl'
example : replies (execute .done
    [.request (.next .undef), .request (.return (.big 2)), .request (.next .undef)]) =
    some [.ok ⟨.undef,true⟩] := by rfl'
example : replies (execute .done
    [.request (.next .undef), .request (.return (.big 2)), .request (.next .undef), .job]) =
    some [.ok ⟨.undef,true⟩, .ok ⟨.big 2,true⟩, .ok ⟨.undef,true⟩] := by rfl'

def native (status : Promises.Status) : Promises.State :=
  { promises := fun p => if p = 4 then some status else none }

def yieldNative : Body := .yield (.ref 4) (fun _ => .done)
def first : Command := .request (.next .undef)

-- Await of a pending native promise installs exactly one waiter. No
-- empty-queue step can manufacture a fulfillment or a rejection.
example : (execute yieldNative [first, first] {} (native (.pending []))).map (fun s =>
    (s.world.promises 4, s.world.promises 102, s.world.jobs)) =
    some (some (.pending [.resume 102]), none, []) := by rfl'
example : execute yieldNative [first, first, .job] {} (native (.pending [])) = none := by rfl'
example : replies (execute yieldNative [first, first, .job] {} (native (.rejected failed))) =
    some [.error failed, .ok ⟨.undef,true⟩] := by rfl'
example : replies (execute yieldNative [first, first, .job] {} (native (.fulfilled (.big 5)))) =
    some [.ok ⟨.big 5,false⟩, .ok ⟨.undef,true⟩] := by rfl'

def one : Body := .yield (.big 1) (fun _ => .done)
def two : Body := .yield (.big 2) (fun _ => .done)

def recover : Body := one.tryCatch fun
  | .thrown (.prim (.big 9)) => two
  | e => .raise e

-- A rejected return at a suspended yield acts as a throw inside try.
-- A queued return in this position follows the same path.
example : replies (execute recover [first, .job, .request (.return (.ref 4)), .job, .job]
    {} (native (.rejected failed))) =
    some [.ok ⟨.big 1,false⟩, .ok ⟨.big 2,false⟩] := by rfl'
example : replies (execute recover [first, .request (.return (.ref 4)), .job, .job, .job]
    {} (native (.rejected failed))) =
    some [.ok ⟨.big 1,false⟩, .ok ⟨.big 2,false⟩] := by rfl'
example : replies (execute recover [first, .request (.throw (.big 9)), .job, .job]) =
    some [.ok ⟨.big 1,false⟩, .ok ⟨.big 2,false⟩] := by rfl'
example : replies (execute (one.tryFinally two)
    [first, .request (.return (.big 9)), first, .job, .job, .job]) =
    some [.ok ⟨.big 1,false⟩, .ok ⟨.big 2,false⟩, .ok ⟨.big 9,true⟩] := by rfl'
example : replies (execute (one.tryFinally (.raise failed))
    [first, .request (.return (.big 9)), first, .job, .job]) =
    some [.ok ⟨.big 1,false⟩, .error failed, .ok ⟨.undef,true⟩] := by rfl'
example : replies (execute ((Body.ret (.ref 4)).tryCatch fun _ => two)
    [first, .job, .job] {} (native (.rejected failed))) = some [.ok ⟨.big 2,false⟩] := by rfl'

def touchAndRaise : Action Val := do
  commit 6 {proto := some 7} (.prototype 6 (some 7))
  abrupt failed

def getterHost : Host := {hooks := fun
  | 8, .ref 4, [] => touchAndRaise
  | _, _, _ => unsupported}

def getterWorld : Promises.State := {heap := fun
  | 4 => {props := [(Promises.thenKey, {kind := .accessor (some 8) none})]}
  | _ => {}}

-- The observable getter runs synchronously during PromiseResolve. The
-- generator gets the rejection in a later job, preserving the mutation.
example : (execute yieldNative [first] getterHost getterWorld).map (fun s =>
    ((s.world.heap 6).proto, s.world.jobs, s.history)) =
    some (some 7, [.reaction (.resume 102) (.error failed)], []) := by rfl'
example : (execute yieldNative [first,.job] getterHost getterWorld).map (fun s =>
    ((s.world.heap 6).proto, s.world.promises 100)) =
    some (some 7, some (.rejected failed)) := by rfl'
example : (execute (.perform touchAndRaise (fun _ => .done)) [first]).map (fun s =>
    ((s.world.heap 6).proto, s.world.promises 100, s.world.jobs)) =
    some (some 7, some (.rejected failed), []) := by rfl'

end ECMA.AsyncGenerators.Tests
