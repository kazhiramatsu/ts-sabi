import PromiseTests

/- Observe the same outcomes and user-visible effects as promises.mjs.
   The scenarios are also kernel checked by PromiseTests. -/
namespace PromiseCases
open ECMA.Objects ECMA.Promises ECMA.Promises.Tests

private def reply : Outcome → String
  | .ok (.prim (.big n)) => "+" ++ toString n
  | .ok (.ref 10) => "object"
  | .error (.thrown (.prim (.big n))) => "-" ++ toString n
  | .error (.error .typeError) => "TypeError"
  | _ => "unexpected"

private def observe (p : Ref) (s : Option State) : String :=
  match status p s with
  | some (.fulfilled value) => reply (.ok value)
  | some (.rejected err) => reply (.error err)
  | some (.pending _) => "pending"
  | none => "missing"

private def effect (s : Option State) : String :=
  match s.bind (fun t => (t.heap 12).proto) with
  | some 13 => "effect"
  | _ => "clean"

private def thenEvents : Option State → String
  | none => "missing"
  | some s => String.intercalate "," (s.events.filterMap (fun
      | .object (.call 20 (.ref 10) []) => some "get"
      | .callThen 10 21 _ => some "call"
      | _ => none))

private def delivery : Option String := do
  let initial ← waiters
  let mut s := initial
  let mut seen := []
  for _ in initial.jobs do
    let some (next, some (tag, result)) := step {} s | none
    seen := seen ++ [toString tag ++ reply result]
    s := next
  _root_.guard s.jobs.isEmpty
  return String.intercalate "," seen

def run : IO Unit := do
  let test := fun name value => IO.println (name ++ " " ++ value)
  test "resolve" (observe 1 (construct {} 1 [.resolve (.big 3), .reject failed, .raise wrong] {}))
  test "reject" (observe 1 (construct {} 1 [.reject failed, .resolve (.big 3), .raise wrong] {}))
  test "executor" (observe 1 (construct {} 1 [.raise failed] {}))
  test "self" (observe 1 (construct {} 1 [.resolve (.ref 1)] {}))
  test "fifo" (delivery.getD "missing")
  test "adoptPending" (observe 2 (following >>= turn {} >>= resolve {} ⟨1,0⟩ (.big 4) >>= turn {}))
  test "adoptRejected" (observe 2 (following >>= reject ⟨1,0⟩ failed >>= turn {} >>= turn {}))
  test "cycle" (observe 1 cycle ++ " " ++ observe 2 cycle)
  test "noncallable" (observe 1 (inspectThen (.data (.ref 42) true)))
  let getterFailed := inspectThen (.accessor (some 22) none)
  test "throwingGetter" (observe 1 getterFailed ++ " " ++ effect getterFailed)
  test "lookup" (thenEvents capture)
  let afterCapture := capture >>= fun s => turn host {s with heap := put s.heap 11 {}}
  test "dispatch" (thenEvents afterCapture ++ " " ++ observe 1 afterCapture)
  test "throwingThen" (observe 1 (inspectThen (.data (.ref 23) true) >>= turn host))
  test "borrowedThen" (observe 1 (inspectThen (.data (.ref host.promiseThen) true) >>= turn host))
  let chainEnded := chained >>= turn host >>= turn host >>= turn host
  test "handlers" (observe 2 chainEnded ++ " " ++ observe 3 chainEnded ++ " " ++
    observe 4 chainEnded ++ " " ++ effect chainEnded)
  test "handlerCycle" (observe 2 handlerCycle)
  test "changedValue" (observe 2 changedValue)

end PromiseCases

def main : IO Unit := PromiseCases.run
