import GeneratorDelegateRules
import GeneratorRead

/- ECMA-262 (2025) §15.5.5. Allow arbitrary heaps, callable hooks,
   accessors, thrown completions and request values. A protocol invariant
   states which heaps and captured iterator records admit a transition.
   No hypothesis requires a successful method result or eventual done.
   In particular an iterator may yield forever. Each finite request list
   has a unique history whenever the protocol preserves the invariant. -/
namespace ECMA.GeneratorDelegate
open Objects
open Generators (Request Exit PureBody)

structure Domain where
  heap : Objects.Heap → Prop
  cursor : Cursor → Prop

def Domain.accepts (d : Domain) : Except Abrupt Branch → Prop
  | .ok (.suspended c _) => d.cursor c
  | _ => True

structure Protocol (d : Domain) (host : Host) (source : Ref) : Prop where
  enter : ∀ h, d.heap h → ∃ out, beginStar host source h = some out ∧
    d.heap out.heap ∧ d.accepts out.result
  send : ∀ c, d.cursor c → ∀ q h, d.heap h → ∃ out, forward host c q h = some out ∧
    d.heap out.heap ∧ d.accepts out.result

-- Delegate to the named input only. Plain generator statements are pure
-- and cannot invoke an arbitrary hook outside the delegation protocol.
inductive Scoped (source : Ref) : Body → Prop where
  | finish : Scoped source (.finish e)
  | plain (first : PureBody b) (all : ∀ e, Scoped source (k e)) : Scoped source (.plain b k)
  | delegate (all : ∀ r, Scoped source (k r)) : Scoped source (.delegate source k)

inductive Ready (d : Domain) (source : Ref) : State → Prop where
  | start (body : Scoped source b) : Ready d source (.suspendedStart b)
  | ordinary (all : ∀ q, Scoped source (k q)) : Ready d source (.suspendedYield k)
  | shared (known : d.cursor c) (all : ∀ r, Scoped source (k r)) : Ready d source (.delegating c k)
  | completed : Ready d source .completed

section
variable {d : Domain} {source : Ref} {host : Host} {b : Body} {s : State} {h : Objects.Heap}
    {step : Step} {ks : List Request} {batch : Batch}

theorem Scoped.bindExit (body : Scoped source b) {k : Exit → Body}
    (all : ∀ exit, Scoped source (k exit)) : Scoped source (b.bindExit k) := by
  induction body with
  | finish => exact all _
  | plain first _ ih => exact .plain first ih
  | delegate _ ih => exact .delegate ih

theorem Scoped.yieldStar {k : Val → Body} (all : ∀ v, Scoped source (k v)) :
    Scoped source (.yieldStar source k) := by
  refine .delegate ?_
  intro r
  cases r with
  | normal => exact all _
  | returned | raised => exact .finish

theorem Scoped.tryCatch (body : Scoped source b) {k : Abrupt → Body}
    (all : ∀ err, Scoped source (k err)) : Scoped source (b.tryCatch k) := by
  refine body.bindExit ?_
  intro e
  cases e with
  | raised => exact all _
  | normal | returned => exact .finish

theorem Scoped.tryFinally (body : Scoped source b) {cleanup : Body}
    (safe : Scoped source cleanup) : Scoped source (b.tryFinally cleanup) := by
  refine body.bindExit fun _ => safe.bindExit ?_
  intro e
  exact .finish

theorem Ready.idle (ok : Ready d source s) : s ≠ .executing := by cases ok <;> nofun

theorem Step.Valid.idle (ok : step.Valid) : step.state ≠ .executing := by
  obtain ⟨s,h,r,events⟩ := step
  cases s with
  | executing => exact False.elim ok
  | _ => nofun

theorem Segment.prepend_state (seg : Segment) (xs : List Objects.Event) :
    (seg.prepend xs).step.state = seg.step.state := by
  obtain ⟨signal, h, events⟩ := seg
  cases signal <;> rfl

theorem Segment.step_heap (seg : Segment) : seg.step.heap = seg.heap := by
  obtain ⟨signal, h, events⟩ := seg
  cases signal <;> rfl

theorem Scoped.segment (body : Scoped source b) (protocol : Protocol d host source)
    (valid : d.heap h) :
    ∃ seg, Reaches host b h seg ∧ d.heap seg.heap ∧ Ready d source seg.step.state := by
  induction body generalizing h with
  | finish => exact ⟨_, .finish, valid, .completed⟩
  | @plain b k first all ih =>
    cases first with
    | @finish e =>
      obtain ⟨seg, ran, ok, ready⟩ := ih e valid
      exact ⟨_, .ordinary .finish ran, ok, by rw [Segment.prepend_state]; exact ready⟩
    | pause safe => exact ⟨_, .pause .pause, valid, .ordinary (fun q => .plain (safe q) all)⟩
  | @delegate k all ih =>
    obtain ⟨⟨h₁,out,xs⟩, began, ok, accept⟩ := protocol.enter _ valid
    have done (result : Completion) (endStar : completion out = some result) :
        ∃ seg, Reaches host (.delegate source k) h seg ∧ d.heap seg.heap ∧
          Ready d source seg.step.state := by
      obtain ⟨seg, ran, kept, ready⟩ := ih result ok
      exact ⟨_, .continueStar began endStar ran, kept, by rw [Segment.prepend_state]; exact ready⟩
    cases out with
    | error err => exact done (.raised err) rfl
    | ok branch =>
      cases branch with
      | suspended => exact ⟨_, .share began, ok, .shared accept all⟩
      | value v => exact done (.normal v) rfl
      | returned v => exact done (.returned v) rfl

theorem Ready.resume (ready : Ready d source s) (protocol : Protocol d host source)
    (valid : d.heap h) (q : Request) :
    ∃ t, Resumes host s q h t ∧ d.heap t.heap ∧ Ready d source t.state := by
  cases ready with
  | completed => exact ⟨_, .completed, valid, .completed⟩
  | start body =>
    cases q with
    | «return» => exact ⟨_, .initialReturn, valid, .completed⟩
    | throw => exact ⟨_, .initialThrow, valid, .completed⟩
    | next =>
      obtain ⟨seg, ran, ok, after⟩ := body.segment protocol valid
      exact ⟨_, .initial ran, seg.step_heap.symm ▸ ok, after⟩
  | ordinary all =>
    obtain ⟨seg, ran, ok, after⟩ := (all q).segment protocol valid
    exact ⟨_, .ordinary ran, seg.step_heap.symm ▸ ok, after⟩
  | @shared c k known all =>
    obtain ⟨⟨h₁,out,xs⟩, sent, ok, accept⟩ := protocol.send c known q h valid
    have done (result : Completion) (endStar : completion out = some result) :
        ∃ t, Resumes host (.delegating c k) q h t ∧ d.heap t.heap ∧ Ready d source t.state := by
      obtain ⟨seg, ran, kept, after⟩ := (all result).segment protocol ok
      exact ⟨_, .continueStar sent endStar ran, by rw [Segment.step_heap]; exact kept,
        by rw [Segment.prepend_state]; exact after⟩
    cases out with
    | error err => exact done (.raised err) rfl
    | ok branch =>
      cases branch with
      | suspended =>
        have eq := forward_cursor host c q sent
        subst_vars
        exact ⟨_, .shared sent, ok, .shared known all⟩
      | value v => exact done (.normal v) rfl
      | returned v => exact done (.returned v) rfl

def Step.prepend (first : Step) (rest : Batch) : Batch :=
  ⟨rest.state,rest.heap,first.result :: rest.replies,first.events ++ rest.events⟩

inductive History (host : Host) : State → Objects.Heap → List Request → Batch → Prop where
  | stop (idle : phase ≠ .executing) : History host phase heap [] ⟨phase,heap,[],[]⟩
  | ask (head : Resumes host phase q heap first) (valid : first.Valid)
      (rest : History host first.state first.heap qs tail) :
      History host phase heap (q :: qs) (first.prepend tail)

theorem History.drive (history : History host s h ks batch) :
    GeneratorDelegate.drive host s h ks = some batch := by
  induction history with
  | stop => rfl
  | ask first _ _ ih =>
    rw [GeneratorDelegate.drive, resume_iff.mpr first]
    simp only [Option.bind_eq_bind, Option.bind_some, ih]
    rfl

theorem History.unique {other : Batch} (a : History host s h ks batch)
    (b : History host s h ks other) : batch = other :=
  Option.some.inj (a.drive.symm.trans b.drive)

theorem History.length (history : History host s h ks batch) :
    batch.replies.length = ks.length := drive_length history.drive

theorem drive_iff (idle : s ≠ .executing) :
    drive host s h ks = some batch ↔ History host s h ks batch := by
  refine ⟨?_, History.drive⟩
  induction ks generalizing s h batch with
  | nil => intro hit; cases hit; exact .stop idle
  | cons q qs ih =>
    intro hit
    rw [drive] at hit
    obtain ⟨first, head, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tail, rest, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    have ran := resume_iff.mp head
    have ok := ran.valid idle
    exact .ask ran ok (ih ok.idle rest)

theorem Ready.total (ready : Ready d source s) (protocol : Protocol d host source)
    (valid : d.heap h) (qs : List Request) :
    ∃ batch, History host s h qs batch ∧ d.heap batch.heap ∧ Ready d source batch.state := by
  induction qs generalizing s h with
  | nil => exact ⟨_, .stop ready.idle, valid, ready⟩
  | cons q qs ih =>
    obtain ⟨step, ran, ok, after⟩ := ready.resume protocol valid q
    obtain ⟨tail, history, kept, last⟩ := ih after ok
    exact ⟨_, .ask ran (ran.valid ready.idle) history, kept, last⟩

end

-- A concrete protocol for every observable value, including references.
-- next(undefined) keeps the delegation alive and returns the original
-- object at 3. A different next argument, return or throw completes it.
namespace Relay

def cursor : Cursor := ⟨2, .ref 21⟩

def data (v : Val) : Descriptor := ⟨.data v true, true, true⟩

def heap (value : Val) : Objects.Heap
  | 1 => {props := [(.sym 0, data (.ref 20))]}
  | 2 => {props := [(nextKey, data (.ref 21)), (returnKey, data (.ref 22)), (throwKey, data (.ref 23))]}
  | 3 => {props := [(doneKey, data (.bool false)), (valueKey, data value)]}
  | 4 => {props := [(doneKey, data (.bool true)), (valueKey, data value)]}
  | _ => {}

def hooks : Hooks
  | 20, .ref 1, [] => ret (.ref 2)
  | 21, .ref 2, [.prim .undef] => ret (.ref 3)
  | 21, .ref 2, [_] | 22, .ref 2, [_] | 23, .ref 2, [_] => ret (.ref 4)
  | _, _, _ => unsupported

def host : Host := {hooks, callable := fun f => 20 ≤ f && f ≤ 23}
def domain (value : Val) : Domain := ⟨(· = heap value), (· = cursor)⟩

theorem enter (v : Val) :
    beginStar host 1 (heap v) = some ⟨heap v,.ok (.suspended cursor 3),
      [.call 20 (.ref 1) [], .call 21 (.ref 2) [.undef]]⟩ := by rfl'

theorem next (v arg : Val) :
    forward host cursor (.next arg) (heap v) = some ⟨heap v,
      .ok (if arg.same .undef then .suspended cursor 3 else .value v),
      [.call 21 (.ref 2) [arg]]⟩ := by
  cases arg with
  | ref => rfl'
  | prim p => cases p <;> rfl'

theorem returned (v arg : Val) :
    forward host cursor (.return arg) (heap v) =
      some ⟨heap v, .ok (.returned v), [.call 22 (.ref 2) [arg]]⟩ := by rfl'

theorem recovered (v arg : Val) :
    forward host cursor (.throw arg) (heap v) =
      some ⟨heap v, .ok (.value v), [.call 23 (.ref 2) [arg]]⟩ := by rfl'

theorem protocol (v : Val) : Protocol (domain v) host 1 := by
  constructor
  · intro h valid
    change h = heap v at valid
    subst h
    exact ⟨_, enter v, rfl, rfl⟩
  · intro c known q h valid
    change h = heap v at valid
    change c = cursor at known
    subst h c
    cases q with
    | next arg =>
      refine ⟨_, next v arg, rfl, ?_⟩
      simp only
      split <;> trivial
    | «return» arg => exact ⟨_, returned v arg, rfl, trivial⟩
    | throw arg => exact ⟨_, recovered v arg, rfl, trivial⟩

end Relay

end ECMA.GeneratorDelegate
