import PromiseDeferred

/- Normalization concerns only settlement requests. Each retained
   request still creates its actual observer reaction, in call order. -/
namespace ECMA.Promises.Deferred
open Objects
open Combinators (Session)

def frame (method : Method) : Combinators.Frame := ⟨method.kind,arena,⟨3,2⟩,[none,none]⟩

def insert (p cell : Nat) (s : Promises.State) :=
  (s.putStatus p (.pending [])).mark ⟨p,cell⟩ false

def initial : Promises.State :=
  let created := insert 3 2 (insert 2 1 (insert 1 0 {}))
  let left := created.putStatus 1 (.pending [.resume 0])
  {left.putStatus 2 (.pending [.resume 1]) with
   heap := put (put (fun _ => {}) Side.left.holder (holderObject .left Side.left.resolver))
      Side.right.holder (holderObject .right Side.right.resolver)
   next := 3}

def commit (s : Promises.State) (side : Side) (reply : Reply) : Promises.State :=
  let entry := side.resolver
  let closed := (s.mark entry true).putStatus entry.promise (.settled reply.outcome)
  {closed.record (.settle entry.promise reply.outcome) with
    jobs := s.jobs ++ [.reaction (.resume side.index) reply.outcome]}

def History.world : History → Promises.State
  | .empty => initial
  | .first side x => commit initial side x
  | .both side x y => commit (commit initial side x) side.other y

def History.session (h : History) (m : Method) : Session := ⟨frame m,h.world⟩

theorem registered_pending (method : Method) :
    start method = some (History.empty.session method) := by
  cases method <;> rfl'

theorem exposed (side : Side) (h : History) :
    holderField h.world side promiseKey = some side.resolver.promise ∧
    holderField h.world side resolveKey = some side.resolveFn ∧
    holderField h.world side rejectKey = some side.rejectFn := by
  cases h <;> cases side <;> exact ⟨rfl,rfl,rfl⟩

theorem notified (cmd : Signal) (h : History) :
    signal cmd h.world = some (h.add cmd).world := by
  obtain ⟨side,reply⟩ := cmd
  cases h with
  | empty => cases side <;> cases reply <;> rfl'
  | first prior _ | both prior _ _ =>
    cases side <;> cases prior <;> cases reply <;> rfl'

theorem submit_normalizes (cmds : List Signal) (h : History) :
    submit cmds h.world = some (cmds.foldl History.add h).world := by
  induction cmds generalizing h with
  | nil => rfl
  | cons cmd tail ih => rw [submit,notified,List.foldl_cons]; exact ih _

theorem registration (method : Method) (cmds : List Signal) :
    registered method cmds = some ((history cmds).session method) := by
  simp [registered,registered_pending,History.session,submit_normalizes,history]

theorem first_wins (side : Side) (x y : Reply) (later : List Signal) :
    submit (⟨side,y⟩ :: later) (History.first side x).world =
      submit later (History.first side x).world := by
  rw [submit,notified]
  simp [History.add]

theorem both_locked (side : Side) (x y : Reply) (later : List Signal) :
    submit later (History.both side x y).world = some (History.both side x y).world := by
  induction later with
  | nil => rfl
  | cons cmd tail ih => rw [submit,notified,History.add]; exact ih

theorem queued (h : History) :
    h.world.jobs.length = h.count ∧ h.world.events.length = h.count ∧
    h.world.promises arena.target = some (.pending []) := by
  cases h with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | first side _ | both side _ _ => cases side <;> exact ⟨rfl,rfl,rfl⟩

theorem fifo (side : Side) (x y : Reply) :
    (History.both side x y).world.jobs =
       [.reaction (.resume side.index) x.outcome,.reaction (.resume side.other.index) y.outcome] ∧
    (History.both side x y).world.events =
       [.settle side.resolver.promise x.outcome,.settle side.other.resolver.promise y.outcome] :=
  ⟨rfl,rfl⟩

theorem executes (method : Method) (cmds : List Signal) (jobs : Nat) :
    execute method cmds jobs =
      Combinators.Source.advance jobs ((history cmds).session method) := by
  rw [execute,registration]
  rfl

end ECMA.Promises.Deferred
