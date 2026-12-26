import AsyncFunctionLaws

namespace ECMA.AsyncFunctions.Tests
open Objects

-- An arbitrary number of awaits with a value-dependent continuation.
-- The fallback error is unreachable at every iteration.
private def sum : List Int → Int → Body
  | [], acc => .ret (.big acc)
  | x :: xs, acc => .awaiting (.big x) fun
    | .prim (.big n) => sum xs (acc + n)
    | _ => .raise (.error .typeError)

private theorem sum_path (xs : List Int) (acc : Int) :
    PureRun (sum xs acc) xs.length (.ok (.big (acc + xs.sum))) := by
  induction xs generalizing acc with
  | nil =>
    simp [sum]
    exact .returned _
  | cons x xs ih =>
    rw [sum, List.length_cons, List.sum_cons]
    apply PureRun.awaiting
    simpa [Int.add_assoc, Val.big] using ih (acc + x)

example (host : Promises.Host) (xs : List Int) (acc : Int) :
    ∃ t, run host (sum xs acc) xs.length {} = some (1, t) ∧
      t.world.promises 1 = some (.fulfilled (.big (acc + xs.sum))) ∧ t.world.jobs = [] :=
  pure_run host (sum_path xs acc)

def failure : Abrupt := .thrown (.big 8)
def lastKey : Key := .str [108,97,115,116]

def record (n : Int) : Action Val := do
  commit 60 {props := [(lastKey, {kind := .data (.big n) true})]} (.define 60 lastKey (.big n))
  ret .undef

def mark (n : Int) (next : Body) : Body := .perform (record n) fun _ => next

def markers (s : State) := s.world.events.filterMap fun
  | .object (.define 60 _ (.prim (.big n))) => some n
  | _ => none

def latest (s : State) : Option Int := do
  let some ⟨.data (.prim (.big n)) _, _, _⟩ := (s.world.heap 60).own lastKey | none
  return n

def host : Promises.Host where
  hooks := fun fn self args => match fn, self, args with
    | 41, .ref 40, [] => do let _ ← record 2; ret (.ref 42)
    | 43, .ref 40, [] => record 3
    | 45, .ref 44, [] => do let _ ← record 2; abrupt failure
    | _, _, _ => unsupported
  callable := (· == 42)
  thenBody := fun fn receiver _ _ =>
    if fn == 42 && receiver == 40 then
      some [.effect 43 (.ref 40) [], .resolve (.big 7), .reject failure]
    else none

def initial : State := {
  fresh := 100
  world := {heap := fun
    | 40 => {props := [(Promises.thenKey, {kind := .accessor (some 41) none})]}
    | 44 => {props := [(Promises.thenKey, {kind := .accessor (some 45) none})]}
    | _ => {}} }

def inspect (body : Body) (jobs : Nat) : Option (Option Promises.Status × List Int × Option Int) :=
  (run host body jobs initial).map fun (p, s) => (s.world.promises p, markers s, latest s)

def synchronous := mark 1 (.ret (.big 2))
def interrupted := mark 1 (.awaiting (.big 7) fun v => mark 2 (.ret v))
def twice := mark 1 (.awaiting (.big 7) fun v =>
  mark 2 (.awaiting v fun w => mark 3 (.ret w)))
def thrown := mark 1 (.raise failure)
def effectThrew : Body := .perform (do let _ ← record 4; abrupt failure) fun _ => mark 5 .done
def rejected : Body := .spawn (.raise failure) fun p => .awaiting p .ret
def recover : Abrupt → Body
  | .thrown value => mark 5 (.ret value)
  | reason => .raise reason
def caught := rejected.tryCatch recover
def cleanup := (Body.ret (.big 5)).tryFinally (mark 1 (.awaiting .undef fun _ => mark 2 .done))
def overrideReturn := (Body.ret (.big 5)).tryFinally (.awaiting .undef fun _ => .raise failure)
def overrideThrow := (Body.raise failure).tryFinally (.awaiting .undef fun _ => .ret (.big 5))

def child := mark 2 (.awaiting .undef fun _ => mark 4 (.ret (.big 6)))
def parent := mark 1 (.spawn child fun p => mark 3 (.awaiting p fun v => mark 5 (.ret v)))
def returnChild : Body := .spawn (.ret (.big 4)) .ret
def awaitChild : Body := .spawn (.ret (.big 4)) fun p => .awaiting p .ret
def thenable := mark 1 (.awaiting (.ref 40) fun v => mark 4 (.ret v))
def getterFails := (mark 1 (.awaiting (.ref 44) .ret)).tryCatch recover

example : inspect .done 0 = some (some (.fulfilled .undef), [], none) := by rfl'
example : inspect synchronous 0 = some (some (.fulfilled (.big 2)), [1], some 1) := by rfl'
example : inspect interrupted 0 = some (some (.pending []), [1], some 1) := by rfl'
example : inspect interrupted 1 = some (some (.fulfilled (.big 7)), [1,2], some 2) := by rfl'
example : inspect interrupted 2 = none := by rfl'
example : inspect twice 1 = some (some (.pending []), [1,2], some 2) := by rfl'
example : inspect twice 2 = some (some (.fulfilled (.big 7)), [1,2,3], some 3) := by rfl'
example : inspect thrown 0 = some (some (.rejected failure), [1], some 1) := by rfl'
example : inspect effectThrew 0 = some (some (.rejected failure), [4], some 4) := by rfl'
example : inspect rejected 0 = some (some (.pending []), [], none) := by rfl'
example : inspect rejected 1 = some (some (.rejected failure), [], none) := by rfl'
example : inspect caught 1 = some (some (.fulfilled (.big 8)), [5], some 5) := by rfl'
example : inspect cleanup 0 = some (some (.pending []), [1], some 1) := by rfl'
example : inspect cleanup 1 = some (some (.fulfilled (.big 5)), [1,2], some 2) := by rfl'
example : inspect overrideReturn 1 = some (some (.rejected failure), [], none) := by rfl'
example : inspect overrideThrow 1 = some (some (.fulfilled (.big 5)), [], none) := by rfl'
example : inspect parent 0 = some (some (.pending []), [1,2,3], some 3) := by rfl'
example : inspect parent 1 = some (some (.pending []), [1,2,3,4], some 4) := by rfl'
example : inspect parent 2 = some (some (.fulfilled (.big 6)), [1,2,3,4,5], some 5) := by rfl'
example : inspect returnChild 1 = some (some (.pending []), [], none) := by rfl'
example : inspect returnChild 2 = some (some (.fulfilled (.big 4)), [], none) := by rfl'
example : inspect awaitChild 1 = some (some (.fulfilled (.big 4)), [], none) := by rfl'
example : inspect thenable 0 = some (some (.pending []), [1,2], some 2) := by rfl'
example : inspect thenable 1 = some (some (.pending []), [1,2,3], some 3) := by rfl'
example : inspect thenable 2 = some (some (.fulfilled (.big 7)), [1,2,3,4], some 4) := by rfl'
example : inspect getterFails 0 = some (some (.pending []), [1,2], some 2) := by rfl'
example : inspect getterFails 1 = some (some (.fulfilled (.big 8)), [1,2,5], some 5) := by rfl'
example : inspect (.perform unsupported .ret) 0 = none := by rfl'

-- A pending external promise inserts no jobs until it is settled.
def waiting : Option State := do
  let (_, world) ← Promises.create 10 initial.world
  let (_, s) ← start host (.awaiting (.ref 10) .ret) {initial with world}
  return s

def awaken (s : State) : Option State := do
  let world ← Promises.resolve host ⟨10, 0⟩ (.big 4) s.world
  advance host 1 {s with world}

example : waiting.map (fun s => (s.world.jobs, s.world.promises 100, s.world.promises 10)) =
    some ([], some (.pending []), some (.pending [.resume 0])) := by rfl'
example : (waiting >>= awaken).map (fun s => (s.world.promises 100, s.suspended 0)) =
    some (some (.fulfilled (.big 4)), none) := by rfl'
example : (waiting >>= awaken >>= deliver host 0 (.error failure)) = none := by rfl'

def unrelated : Option State := do
  let world ← Promises.construct host 10 [.resolve (.big 2)] initial.world
  let world ← Promises.subscribe 10 4 world
  let (_, s) ← start host interrupted {initial with world, nextTag := 5}
  return s

example : (unrelated >>= step host).map (fun (s, msg) => (msg, s.world.jobs, markers s)) =
    some (some (4, .ok (.big 2)), [.reaction (.resume 5) (.ok (.big 7))], [1]) := by rfl'
example : (unrelated >>= advance host 1) = none := by rfl'

end ECMA.AsyncFunctions.Tests
