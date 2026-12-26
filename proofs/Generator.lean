import ObjectModel

/- Synchronous generator control, ECMAScript 2025 §§27.5.1, 27.5.3,
   14.15.3 and 15.5.5. Iterator results expose value and done. Their
   wrapper identity and property accessors are outside this model.
   Bodies are finite continuation trees, including branches on values
   supplied by callers. Each object operation can change the heap, emit
   events, throw, or be unsupported. -/
namespace ECMA.Generators
open Objects

inductive Request where
  | next (value : Val)
  | «return» (value : Val)
  | throw (reason : Val)

structure IteratorResult where
  value : Val
  done : Bool

abbrev Reply := Except Abrupt IteratorResult
abbrev Self := Request → Action IteratorResult

-- Preserve the distinction between falling off the end of a statement
-- and an explicit return. Both cases can cross a finally block.
inductive Exit where
  | normal
  | returned (value : Val)
  | raised (err : Abrupt)

def Exit.reply : Exit → Reply
  | .normal => .ok ⟨.undef, true⟩
  | .returned v => .ok ⟨v, true⟩
  | .raised err => .error err

inductive Body where
  | finish (exit : Exit)
  | pause (value : Val) (resume : Request → Body)
  | action (operation : Self → Action Val) (resume : Except Abrupt Val → Body)

namespace Body

def done : Body := .finish .normal
def ret (v : Val) : Body := .finish (.returned v)
def raise (e : Abrupt) : Body := .finish (.raised e)

-- The argument of the next call becomes the yield expression's result.
def yield (value : Val) (k : Val → Body) : Body :=
  .pause value fun
    | .next v => k v
    | .return v => ret v
    | .throw v => raise (.thrown v)

def branch (test : Val) (yes no : Body) : Body := if test.truth then yes else no

def callback (op : Self → Action Val) (k : Val → Body) : Body :=
  .action op fun
    | .ok v => k v
    | .error err => raise err

def perform (op : Action Val) (k : Val → Body) : Body := callback (fun _ => op) k

-- Carry the pending handler across yields and object operations.
def bindExit (body : Body) (k : Exit → Body) : Body :=
  match body with
  | .finish x => k x
  | .pause v next => .pause v fun r => (next r).bindExit k
  | .action op next => .action op fun r => (next r).bindExit k

def followedBy (body tail : Body) := body.bindExit fun
  | .normal => tail
  | abrupt => .finish abrupt

def tryCatch (body : Body) (handler : Abrupt → Body) := body.bindExit fun
  | .raised e => handler e
  | other => .finish other

def restore (saved : Exit) : Exit → Body
  | .normal => .finish saved
  | abrupt => .finish abrupt

def tryFinally (body cleanup : Body) :=
  body.bindExit fun saved => cleanup.bindExit (restore saved)

end Body

inductive State where
  | suspendedStart (body : Body)
  | suspendedYield (next : Request → Body)
  | executing
  | completed

structure Step where
  state : State
  heap : Objects.Heap
  result : Reply
  events : List Objects.Event := []

-- Internal segments retain the pending completion until any surrounding
-- try/catch/finally or yield* has had a chance to process it.
inductive Boundary where
  | exited (exit : Exit)
  | yielded (value : Val) (next : Request → Body)

structure Segment where
  boundary : Boundary
  heap : Objects.Heap
  events : List Objects.Event := []

def Segment.step (s : Segment) : Step :=
  match s.boundary with
  | .exited e => ⟨.completed, s.heap, e.reply, s.events⟩
  | .yielded v k => ⟨.suspendedYield k, s.heap, .ok ⟨v, false⟩, s.events⟩

def Segment.prepend (events : List Objects.Event) (s : Segment) : Segment :=
  {s with events := events ++ s.events}

-- An operation in the running generator can call back into the same
-- instance. GeneratorValidate rejects every such request.
def busy : Self := fun _ => typeError

def advance (body : Body) (h : Objects.Heap) : Option Segment :=
  match body with
  | .finish e => some ⟨.exited e, h, []⟩
  | .pause v k => some ⟨.yielded v k, h, []⟩
  | .action op k => do
    let first ← op busy h
    let rest ← advance (k first.result) first.heap
    return rest.prepend first.events

inductive Entry where
  | running (body : Body)
  | respond (state : State) (answer : Reply)

def Entry.state : Entry → State
  | .running _ => .executing
  | .respond s _ => s

def closed : Request → Reply
  | .next _ => .ok ⟨.undef, true⟩
  | .return v => .ok ⟨v, true⟩
  | .throw v => .error (.thrown v)

def enter : State → Request → Entry
  | .executing, _ => .respond .executing (.error (.error .typeError))
  | .completed, req => .respond .completed (closed req)
  | .suspendedStart b, .next _ => .running b
  | .suspendedStart _, req => .respond .completed (closed req)
  | .suspendedYield k, req => .running (k req)

def resume (s : State) (req : Request) (h : Objects.Heap) : Option Step :=
  match enter s req with
  | .running b => (advance b h).map Segment.step
  | .respond state ans => some ⟨state, h, ans, []⟩

-- A derivation ends at the first yield or exit. In particular, an
-- action after a yield cannot already contribute events to this call.
inductive Reaches : Body → Objects.Heap → Segment → Prop where
  | finish : Reaches (.finish e) s ⟨.exited e, s, []⟩
  | pause : Reaches (.pause v k) s ⟨.yielded v k, s, []⟩
  | action (call : op busy s = some first)
      (tail : Reaches (k first.result) first.heap rest) :
      Reaches (.action op k) s (rest.prepend first.events)

inductive Resumes : State → Request → Objects.Heap → Step → Prop where
  | start (ran : Reaches b h seg) :
      Resumes (.suspendedStart b) (.next v) h seg.step
  | startReturn : Resumes (.suspendedStart b) (.return v) h
      ⟨.completed, h, .ok ⟨v, true⟩, []⟩
  | startThrow : Resumes (.suspendedStart b) (.throw v) h
      ⟨.completed, h, .error (.thrown v), []⟩
  | suspended (ran : Reaches (k q) h seg) : Resumes (.suspendedYield k) q h seg.step
  | completed : Resumes .completed q h ⟨.completed, h, closed q, []⟩
  | reentry : Resumes .executing q h ⟨.executing, h, .error (.error .typeError), []⟩

variable {body : Body} {h : Objects.Heap} {segment : Segment} {state : State}
    {req : Request} {step : Step}

theorem advance_iff : advance body h = some segment ↔ Reaches body h segment := by
  constructor
  · induction body generalizing h segment with
    | finish => intro hit; cases hit; exact .finish
    | pause => intro hit; cases hit; exact .pause
    | action op k ih =>
      intro hit
      rw [advance] at hit
      obtain ⟨first, call, hit⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨rest, tail, hit⟩ := Option.bind_eq_some_iff.mp hit
      cases hit
      exact .action call (ih first.result tail)
  · intro ran
    induction ran with
    | finish | pause => rfl
    | action first _ ih =>
      simp only [advance, first, Option.bind_eq_bind, Option.bind_some, ih, pure]

theorem resume_iff : resume state req h = some step ↔ Resumes state req h step := by
  constructor
  · intro hit
    cases state with
    | completed => cases hit; exact .completed
    | executing => cases hit; exact .reentry
    | suspendedStart b =>
      cases req with
      | next v =>
        obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp hit
        exact .start (advance_iff.mp ran)
      | «return» => cases hit; exact .startReturn
      | throw => cases hit; exact .startThrow
    | suspendedYield k =>
      obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact .suspended (advance_iff.mp ran)
  · intro ran
    cases ran with
    | start hit | suspended hit =>
      exact Option.map_eq_some_iff.mpr ⟨_, advance_iff.mpr hit, rfl⟩
    | startReturn | startThrow | completed | reentry => rfl

theorem Resumes.unique {other : Step} (ran : Resumes state req h step)
    (also : Resumes state req h other) : step = other :=
  Option.some.inj ((resume_iff.mpr ran).symm.trans (resume_iff.mpr also))

def Step.Valid (s : Step) : Prop :=
  match s.state, s.result with
  | .completed, .ok r => r.done = true
  | .completed, .error _ => True
  | .suspendedYield _, .ok r => r.done = false
  | _, _ => False

theorem Segment.valid (s : Segment) : s.step.Valid := by
  obtain ⟨b, _, _⟩ := s
  cases b with
  | exited e => cases e <;> trivial
  | yielded => rfl

theorem Resumes.valid (ran : Resumes state req h step) (idle : state ≠ .executing) :
    step.Valid := by
  cases ran with
  | start | suspended => exact Segment.valid _
  | completed => cases req <;> trivial
  | startReturn | startThrow => trivial
  | reentry => exact False.elim (idle rfl)

theorem first_input_ignored (b : Body) (x y : Val) (h : Objects.Heap) :
    resume (.suspendedStart b) (.next x) h = resume (.suspendedStart b) (.next y) h := rfl

theorem completed (q : Request) (h : Objects.Heap) :
    resume .completed q h = some ⟨.completed, h, closed q, []⟩ := rfl

theorem reentry (q : Request) (h : Objects.Heap) :
    resume .executing q h = some ⟨.executing, h, .error (.error .typeError), []⟩ := rfl

-- Re-entrant calls receive exactly the observable result of invoking
-- the executing state. The suspended continuation remains private.
def Step.observation (s : Step) : Finish IteratorResult := ⟨s.heap, s.result, s.events⟩

theorem busy_iff_running (active : enter state req = .running body)
    (nested : Request) (h : Objects.Heap) :
    (resume (enter state req).state nested h).map Step.observation = busy nested h := by
  rw [active]
  rfl

def Segment.follow (s : Segment) (k : Exit → Body) : Option Segment :=
  match s.boundary with
  | .exited e => (advance (k e) s.heap).map (Segment.prepend s.events)
  | .yielded v next => some ⟨.yielded v (fun q => (next q).bindExit k), s.heap, s.events⟩

private theorem Segment.follow_prepend (s : Segment) (k : Exit → Body) (xs : List Objects.Event) :
    (s.prepend xs).follow k = (s.follow k).map (Segment.prepend xs) := by
  obtain ⟨b, h, ys⟩ := s
  cases b with
  | yielded => rfl
  | exited e =>
    simp only [Segment.prepend, Segment.follow]
    cases advance (k e) h <;> simp [Segment.prepend]

theorem advance_action (op : Self → Action Val) (k : Except Abrupt Val → Body) (h : Objects.Heap) :
    advance (.action op k) h =
      (op busy h).bind fun f => (advance (k f.result) f.heap).map (Segment.prepend f.events) := by
  rw [advance]
  cases op busy h with
  | none => rfl
  | some f =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases advance (k f.result) f.heap <;> rfl

-- Composing code after a completion can never run that code at a yield.
-- Earlier heap effects and events are shared by both forms of composition.
theorem advance_bind (b : Body) (k : Exit → Body) (h : Objects.Heap) :
    advance (b.bindExit k) h = (advance b h).bind fun s => s.follow k := by
  induction b generalizing h with
  | finish e =>
    simp only [Body.bindExit, advance, Option.bind_some, Segment.follow]
    cases advance (k e) h <;> rfl
  | pause => rfl
  | action op next ih =>
    rw [Body.bindExit, advance_action, advance_action]
    cases op busy h with
    | none => rfl
    | some f =>
      simp only [Option.bind_some, ih]
      cases advance (next f.result) f.heap with
      | none => rfl
      | some s => exact (s.follow_prepend k _).symm

variable {value : Val} {next : Request → Body} {saved : Exit}
    {h₁ h₂ : Objects.Heap} {xs ys : List Objects.Event} {cleanup : Body}

theorem finally_waits (paused : advance body h = some ⟨.yielded value next, h₁, xs⟩)
    (cleanup : Body) :
    advance (body.tryFinally cleanup) h =
      some ⟨.yielded value (fun q => (next q).tryFinally cleanup), h₁, xs⟩ := by
  rw [Body.tryFinally, advance_bind, paused]
  rfl

theorem finally_suspends (ended : advance body h = some ⟨.exited saved, h₁, xs⟩)
    (paused : advance cleanup h₁ = some ⟨.yielded value next, h₂, ys⟩) :
    advance (body.tryFinally cleanup) h =
      some ⟨.yielded value (fun q => (next q).bindExit (Body.restore saved)), h₂, xs ++ ys⟩ := by
  simp only [Body.tryFinally, advance_bind, ended, Option.bind_some, Segment.follow, paused,
    Option.map_some, Segment.prepend]

def combine (saved : Exit) : Exit → Exit
  | .normal => saved
  | other => other

theorem finally_exits {outcome : Exit}
    (ended : advance body h = some ⟨.exited saved, h₁, xs⟩)
    (cleaned : advance cleanup h₁ = some ⟨.exited outcome, h₂, ys⟩) :
    advance (body.tryFinally cleanup) h =
      some ⟨.exited (combine saved outcome), h₂, xs ++ ys⟩ := by
  rw [Body.tryFinally, advance_bind, ended]
  simp only [Option.bind_some, Segment.follow, advance_bind, cleaned]
  cases outcome <;> simp [Body.restore, combine, advance, Segment.prepend]

theorem catch_raised {err : Abrupt}
    (thrown : advance body h = some ⟨.exited (.raised err), h₁, xs⟩)
    (handler : Abrupt → Body) :
    advance (body.tryCatch handler) h = (advance (handler err) h₁).map (Segment.prepend xs) := by
  rw [Body.tryCatch, advance_bind, thrown]
  rfl

/- Synchronous yield* with a private generator delegate whose three
   built-in methods are intact. All requests are forwarded, beginning
   with next(undefined). A delegate that yields during return hands the
   choice of the next method back to the caller. -/
def Request.returning : Request → Bool
  | .return _ => true
  | _ => false

def finishDelegate (closing : Bool) (k : Val → Body) (v : Val) : Body :=
  if closing then .ret v else k v

def Body.forward (b : Body) (closing : Bool) (k : Val → Body) : Body :=
  match b with
  | .finish .normal => finishDelegate closing k .undef
  | .finish (.returned v) => finishDelegate closing k v
  | .finish (.raised e) => .raise e
  | .pause v next => .pause v fun q => (next q).forward q.returning k
  | .action op next => .action op fun res => (next res).forward closing k

def delegate (inner : State) (q : Request) (k : Val → Body) : Body :=
  match enter inner q with
  | .running b => b.forward q.returning k
  | .respond _ (.error e) => .raise e
  | .respond _ (.ok r) => finishDelegate q.returning k r.value

def Body.yieldStar (inner : State) (k : Val → Body) := delegate inner (.next .undef) k

-- Interpret one response to a forwarded method. Only an unfinished
-- response suspends the outer generator. A completed throw-method call
-- may have caught the original exception and supplied a normal value.
def Step.forward (s : Step) (closing : Bool) (k : Val → Body) : Option Segment :=
  match s.result with
  | .error e => some ⟨.exited (.raised e), s.heap, s.events⟩
  | .ok r =>
    if r.done then
      (advance (finishDelegate closing k r.value) s.heap).map (Segment.prepend s.events)
    else some ⟨.yielded r.value (fun q => delegate s.state q k), s.heap, s.events⟩

private theorem map_nil (a : Option Segment) : a.map (Segment.prepend []) = a := by
  cases a <;> rfl

private theorem forward_prepend (s : Segment) (k : Val → Body)
    (closing : Bool) (xs : List Objects.Event) :
    (s.prepend xs).step.forward closing k =
      (s.step.forward closing k).map (Segment.prepend xs) := by
  obtain ⟨b, h, ys⟩ := s
  cases b with
  | yielded => rfl
  | exited e =>
    cases e with
    | raised => rfl
    | normal | returned =>
      simp only [Segment.prepend, Segment.step, Exit.reply, Step.forward, ↓reduceIte]
      cases advance _ h <;> simp [Segment.prepend]

private theorem advance_forward (b : Body) (closing : Bool) (k : Val → Body) (h : Objects.Heap) :
    advance (b.forward closing k) h = (advance b h).bind fun s => s.step.forward closing k := by
  induction b generalizing h with
  | finish e =>
    cases e <;> simp only [Body.forward, advance, Option.bind_some, Segment.step,
      Exit.reply, Step.forward, ↓reduceIte, map_nil, Body.raise]
  | pause => rfl
  | action op next ih =>
    rw [Body.forward, advance_action, advance_action]
    cases op busy h with
    | none => rfl
    | some f =>
      simp only [Option.bind_some, ih]
      cases advance (next f.result) f.heap with
      | none => rfl
      | some s => exact (forward_prepend s k _ _).symm

theorem delegate_eq (inner : State) (q : Request) (k : Val → Body) (h : Objects.Heap) :
    advance (delegate inner q k) h =
      (resume inner q h).bind fun s => s.forward q.returning k := by
  unfold resume delegate
  cases inner with
  | suspendedYield next =>
    simp only [enter, advance_forward, Option.bind_map, Function.comp_def]
  | suspendedStart b =>
    cases q with
    | next => simp only [enter, advance_forward, Option.bind_map, Function.comp_def]
    | «return» | throw => rfl
  | completed =>
    cases q with
    | next => exact (map_nil _).symm
    | «return» | throw => rfl
  | executing => rfl

theorem yieldStar_eq (inner : State) (k : Val → Body) (h : Objects.Heap) :
    advance (.yieldStar inner k) h =
      (resume inner (.next .undef) h).bind fun s => s.forward false k :=
  delegate_eq ..

-- A client may continue to call next, return or throw even after a
-- previous method raised an exception. Keep all replies in call order.
structure Batch where
  state : State
  heap : Objects.Heap
  replies : List Reply
  events : List Objects.Event

def Batch.push (first : Step) (rest : Batch) : Batch :=
  { rest with replies := first.result :: rest.replies, events := first.events ++ rest.events }

def Batch.join (first rest : Batch) : Batch :=
  { rest with replies := first.replies ++ rest.replies, events := first.events ++ rest.events }

def drive (s : State) (h : Objects.Heap) : List Request → Option Batch
  | [] => some ⟨s, h, [], []⟩
  | q :: qs => do
    let first ← resume s q h
    let rest ← drive first.state first.heap qs
    return rest.push first

theorem drive_length {batch : Batch} {requests : List Request}
    (ran : drive state h requests = some batch) : batch.replies.length = requests.length := by
  induction requests generalizing state h batch with
  | nil => cases ran; rfl
  | cons q qs ih =>
    rw [drive] at ran
    obtain ⟨first, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨rest, tail, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact congrArg Nat.succ (ih tail)

theorem drive_completed (h : Objects.Heap) (qs : List Request) :
    drive .completed h qs = some ⟨.completed, h, qs.map closed, []⟩ := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [drive, completed, Option.bind_eq_bind, Option.bind_some, ih, List.map_cons]
    rfl

theorem drive_append (s : State) (h : Objects.Heap) (xs ys : List Request) :
    drive s h (xs ++ ys) =
      (drive s h xs).bind fun early => (drive early.state early.heap ys).map early.join := by
  induction xs generalizing s h with
  | nil =>
    rw [List.nil_append, drive, Option.bind_some]
    cases drive s h ys <;> rfl
  | cons q qs ih =>
    rw [List.cons_append, drive, drive]
    cases resume s q h with
    | none => rfl
    | some first =>
      simp only [Option.bind_eq_bind, Option.bind_some, ih]
      cases drive first.state first.heap qs with
      | none => rfl
      | some a =>
        simp only [pure, Option.bind_some, Batch.push]
        cases drive a.state a.heap ys <;> simp [Batch.join]

theorem terminal_suffix {prefixResult : Batch} {earlier : List Request}
    (ran : drive state h earlier = some prefixResult) (ended : prefixResult.state = .completed)
    (later : List Request) :
    drive state h (earlier ++ later) =
      some ⟨.completed, prefixResult.heap, prefixResult.replies ++ later.map closed,
        prefixResult.events⟩ := by
  rw [drive_append, ran, Option.bind_some, ended, drive_completed]
  simp only [Option.map_some, Batch.join, List.append_nil]

end ECMA.Generators
