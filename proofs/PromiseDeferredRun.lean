import PromiseDeferredHistory

/- Inspect the returned promise and its published heap. Both input
   slots are read by their UTF-16 property keys, including the missing
   value or reason field of each PromiseSettledResult. -/
namespace ECMA.Promises.Deferred
open Objects
open Combinators (Session statusKey valueKey reasonKey errorsKey fulfilledText rejectedText)

def field (o : Obj) (key : Key) : Option Val := do
  let some ⟨.data v true,true,true⟩ := o.own key | none
  return v

def pairArray (s : Promises.State) (r : Ref) : Option Obj := do
  _root_.guard (r == arena.array)
  let a := s.heap r
  _root_.guard (a.props.length == 3)
  return a

def lengthOf (s : Promises.State) : Option JSNumber := do
  let some ⟨.data (.prim (.num n)) true,false,false⟩ :=
    (s.heap arena.array).own Dense.lengthKey | none
  return n

def Answer.length : Answer → Option JSNumber
  | .snapshots .. | .aggregate .. | .values .. => some (.fromBig 2)
  | _ => none

def snapshot (s : Promises.State) (a : Obj) (i : Nat) : Option Reply := do
  let .ref p ← field a (.index i) | none
  _root_.guard (p == arena.snapshot i)
  let o := s.heap p
  let status ← field o statusKey
  if status.same fulfilledText then
    _root_.guard (o.own reasonKey).isNone
    let .prim (.big n) ← field o valueKey | none
    return .fulfilled n
  _root_.guard (status.same rejectedText && (o.own valueKey).isNone)
  let .prim (.big n) ← field o reasonKey | none
  return .rejected n

def readValues (s : Promises.State) (p : Ref) : Option (Int × Int) := do
  let a ← pairArray s p
  let .prim (.big x) ← field a (.index 0) | none
  let .prim (.big y) ← field a (.index 1) | none
  return (x,y)

def readErrors (s : Promises.State) (r : Ref) : Option (Int × Int) := do
  _root_.guard (r == arena.aggregate)
  let some ⟨.data (.ref p) true,false,true⟩ := (s.heap r).own errorsKey | none
  readValues s p

def observe (m : Method) (s : Promises.State) : Option Answer := do
  match m,← s.promises arena.target with
  | _,.pending [] => return .pending
  | .allSettled,.fulfilled (.ref r) =>
    let a ← pairArray s r
    return .snapshots (← snapshot s a 0) (← snapshot s a 1)
  | .any,.fulfilled (.prim (.big n)) | .race,.fulfilled (.prim (.big n)) => return .winner n
  | .race,.rejected (.thrown (.prim (.big n)))
  | .all,.rejected (.thrown (.prim (.big n))) => return .rejection n
  | .all,.fulfilled (.ref r) =>
    let (x,y) ← readValues s r
    return .values x y
  | .any,.rejected (.thrown (.ref r)) =>
    let (x,y) ← readErrors s r
    return .aggregate x y
  | _,_ => none

abbrev Report := Answer × Nat × Option JSNumber

def report (m : Method) (run : Session) : Option Report := do
  return (← observe m run.state, run.state.jobs.length, lengthOf run.state)

def checkpoint (m : Method) (cmds : List Signal) (jobs : Nat) : Option Report :=
  execute m cmds jobs >>= report m

def predicted (m : Method) (h : History) (jobs : Nat) : Option Report :=
  let answer := expected m (h.take jobs)
  if jobs ≤ h.count then some (answer,h.count-jobs,answer.length) else none

section
variable {m : Method} {cmds : List Signal} {jobs : Nat}

theorem before (m : Method) (h : History) :
    report m (h.session m) = some (.pending,h.count,none) := by
  obtain ⟨size,_,waiting⟩ := queued h
  simp only [report,History.session,observe,waiting,size]
  cases m <;> cases h <;> rfl'

theorem one_signal (m : Method) (side : Side) (x : Reply) (jobs : Nat) :
    let h := History.first side x
    (Combinators.Source.advance jobs (h.session m) >>= report m) = predicted m h jobs := by
  intro h
  match jobs with
  | 0 => cases m <;> exact before _ h
  | 1 | _+2 => cases side <;> cases x <;> cases m <;> rfl'

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1800000 in
theorem two_signals (m : Method) (side : Side) (x y : Reply) (jobs : Nat) :
    let h := History.both side x y
    (Combinators.Source.advance jobs (h.session m) >>= report m) = predicted m h jobs := by
  intro h
  match jobs with
  | 0 => cases m <;> exact before _ h
  | 1 | 2 | _+3 => cases side <;> cases x <;> cases y <;> cases m <;> rfl'

theorem checkpoints (m : Method) (cmds : List Signal) (jobs : Nat) :
    checkpoint m cmds jobs = predicted m (history cmds) jobs := by
  rw [checkpoint,executes]
  cases history cmds with
  | empty => cases jobs <;> cases m <;> rfl'
  | first side x => exact one_signal _ _ _ _
  | both side x y => exact two_signals _ _ _ _ _

end
end ECMA.Promises.Deferred
