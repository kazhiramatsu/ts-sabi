import PromiseDeferredLaws

/- A resolving call can precede or follow combinator registration.
   Before registration no reactions have been installed. If both
   have already settled, the array order controls the reaction queue.
   Preserve the actual settlement order in the event log. -/
namespace ECMA.Promises.Deferred
open Objects
open Combinators (Session)

def unregistered : Promises.State :=
  {insert 2 1 (insert 1 0 {}) with
   heap := put (put (fun _ => {}) Side.left.holder (holderObject .left Side.left.resolver))
      Side.right.holder (holderObject .right Side.right.resolver)
   next := 2}

def prepare : Option Promises.State := do
  let s ← allocate .left {}
  allocate .right s

def enroll (m : Method) (t : Promises.State) : Option Session := do
  let a ← holderField t .left promiseKey
  let b ← holderField t .right promiseKey
  Combinators.start {} m.kind arena [.ref a,.ref b] t

def mixedRegistration (m : Method) (early late : List Signal) : Option Session := do
  let t ← submit early (← prepare)
  let run ← enroll m t
  return {run with state := ← submit late run.state}

def mixedExecute (m : Method) (early late : List Signal) (jobs : Nat) : Option Session :=
  mixedRegistration m early late >>= Combinators.Source.advance jobs

def earlyCommit (s : Promises.State) (side : Side) (reply : Reply) : Promises.State :=
  {commit s side reply with jobs := []}

def History.early : History → Promises.State
  | .empty => unregistered
  | .first side x => earlyCommit unregistered side x
  | .both side x y => earlyCommit (earlyCommit unregistered side x) side.other y

def History.arrayOrder : History → History
  | .both .right x y => .both .left y x
  | other => other

def History.replay : History → List Signal
  | .empty => []
  | .first side x => [⟨side,x⟩]
  | .both side x y => [⟨side,x⟩,⟨side.other,y⟩]

def reactionOrder (early late : List Signal) := (history early).arrayOrder.replay ++ late

def History.enrolled (h : History) (m : Method) : Session :=
  ⟨frame m,{h.arrayOrder.world with events := h.world.events}⟩

theorem prepared : prepare = some unregistered := by rfl'

theorem early_signal (h : History) (cmd : Signal) :
    signal cmd h.early = some (h.add cmd).early := by
  obtain ⟨side,reply⟩ := cmd
  cases h with
  | empty => cases side <;> cases reply <;> rfl'
  | first prior _ | both prior _ _ =>
    cases side <;> cases prior <;> cases reply <;> rfl'

theorem early_submit (cmds : List Signal) (h : History) :
    submit cmds h.early = some (cmds.foldl History.add h).early := by
  induction cmds generalizing h with
  | nil => rfl
  | cons cmd tail ih => rw [submit,early_signal,List.foldl_cons]; exact ih _

theorem early_log (h : History) : h.early.jobs = [] ∧ h.early.events = h.world.events := by
  cases h <;> exact ⟨rfl,rfl⟩

theorem enrolled_ok (m : Method) (h : History) : (enroll m h.early).isSome = true := by
  cases h with
  | empty => cases m <;> rfl'
  | first side x => cases m <;> cases side <;> cases x <;> rfl'
  | both side x y => cases m <;> cases side <;> cases x <;> cases y <;> rfl'

def enrollment (m : Method) (h : History) := (enroll m h.early).get (enrolled_ok m h)

theorem enrollment_layout (m : Method) (h : History) :
    let a := enrollment m h
    let b := h.enrolled m
    a.frame = b.frame ∧ a.state.heap = b.state.heap ∧ a.state.next = b.state.next ∧
      a.state.jobs = b.state.jobs ∧ a.state.events = b.state.events := by
  cases h with
  | empty => cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | first side x =>
    cases m <;> cases side <;> cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | both side x y =>
    cases m <;> cases side <;> cases x <;> cases y <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem enrollment_tables (m : Method) (h : History) (p : Nat) :
    let a := (enrollment m h).state
    let b := (h.enrolled m).state
    a.promises p = b.promises p ∧ a.cells p = b.cells p := by
  intro a b
  cases h with
  | empty => cases m <;> exact ⟨rfl,rfl⟩
  | first side x =>
    match p with
    | 0 | 1 | 2 | 3 | _+4 =>
      cases m <;> cases side <;> cases x <;> exact ⟨rfl,rfl⟩
  | both side x y =>
    match p with
    | 0 | 1 | 2 | 3 | _+4 =>
      cases m <;> cases side <;> cases x <;> cases y <;> exact ⟨rfl,rfl⟩

private theorem session_ext {a b : Session}
    (same : a.frame = b.frame ∧ a.state.heap = b.state.heap ∧ a.state.next = b.state.next ∧
      a.state.jobs = b.state.jobs ∧ a.state.events = b.state.events)
    (tables : ∀ p, a.state.promises p = b.state.promises p ∧ a.state.cells p = b.state.cells p) :
    a = b := by
  have statuses := funext fun i => (tables i).1
  have cells := funext fun i => (tables i).2
  rcases a with ⟨_,⟨_,_,_,_,_,_⟩⟩
  rcases b with ⟨_,⟨_,_,_,_,_,_⟩⟩
  simp_all

theorem enrollment_eq (m : Method) (h : History) : enroll m h.early = some (h.enrolled m) := by
  have eq : enrollment m h = h.enrolled m :=
    session_ext (enrollment_layout m h) (enrollment_tables m h)
  rw [← eq,enrollment,Option.some_get]

theorem replay_history (h : History) : history h.replay = h := by
  cases h with
  | empty | first _ _ => rfl
  | both side _ _ => cases side <;> rfl

theorem history_order (early late : List Signal) :
    history (reactionOrder early late) = late.foldl History.add (history early).arrayOrder := by
  rw [history,reactionOrder,List.foldl_append]
  exact congrArg (fun h => late.foldl History.add h) (replay_history _)

theorem locked_early (side : Side) (x y : Reply) (m : Method) (late : List Signal) :
    let s := ((History.both side x y).enrolled m).state
    submit late s = some s := by
  intro s
  induction late with
  | nil => rfl
  | cons cmd tail ih =>
    have ignored : signal cmd s = some s := by
      obtain ⟨which,reply⟩ := cmd
      cases side <;> cases which <;> cases reply <;> rfl'
    rw [submit,ignored]
    exact ih

theorem later_submissions (m : Method) (h : History) (late : List Signal) :
    submit late (h.enrolled m).state = some
      {(late.foldl History.add h.arrayOrder).world with events := (late.foldl History.add h).world.events} := by
  cases h with
  | empty => exact submit_normalizes late .empty
  | first side x => exact submit_normalizes late (.first side x)
  | both side x y =>
    rw [locked_early,saturated]
    cases side <;> simp [History.arrayOrder,saturated] <;> rfl

def registeredState (m : Method) (early late : List Signal) : Session :=
  ⟨frame m,{(history (reactionOrder early late)).world with events := (history (early ++ late)).world.events}⟩

theorem mixed_registration (m : Method) (early late : List Signal) :
    mixedRegistration m early late = some (registeredState m early late) := by
  have prior : submit early unregistered = some (history early).early := early_submit early .empty
  have future : history (early ++ late) = late.foldl History.add (history early) :=
    List.foldl_append
  simp only [mixedRegistration,prepared,bind,Option.bind,prior,enrollment_eq,
    later_submissions,registeredState,history_order,future]
  rfl

end ECMA.Promises.Deferred
