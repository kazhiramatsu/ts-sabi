import AsyncGeneratorSession
import ForAwait

/- A sequential consumer resumes only after the current request has
   settled. The physical job count is unique. Controls for break and
   return share a pure integer fallback, whose evaluation has no
   effects, so it can be moved across AsyncIteratorClose. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects
open Generators (Request Reply Exit)
open Promises (Outcome)

def checkReady (input : Option AsyncGenerators.State) : Option (AsyncGenerators.State × Outcome) := do
  let s ← input
  _root_.guard s.phase.queue.isEmpty
  wake s

def ask (s : AsyncGenerators.State) (req : Request) (n : Nat) :=
  checkReady (advanceJobs n (beginRequest s req))

private theorem consume_once {input : Option AsyncGenerators.State}
    {t : AsyncGenerators.State} {out : Outcome} (hit : checkReady input = some (t,out)) :
    (input >>= step {}) = none := by
  obtain ⟨s,rfl,ok⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,empty,woke⟩ := Option.bind_eq_some_iff.mp ok
  have idle : s.phase.queue = [] := by simpa [_root_.guard] using empty
  obtain ⟨⟨w,msg⟩,job,known⟩ := Option.bind_eq_some_iff.mp woke
  cases msg with
  | none => contradiction
  | some message =>
    obtain ⟨tag,value⟩ := message
    rw [Option.bind_eq_bind,Option.bind_some,step,job]
    cases phase : s.phase <;> simp [phase,Phase.queue,deliver] at idle ⊢

private theorem count_unique {input : Option AsyncGenerators.State}
    {s t : AsyncGenerators.State} {a b : Outcome} {n m : Nat}
    (first : checkReady (advanceJobs n input) = some (s,a))
    (second : checkReady (advanceJobs m input) = some (t,b)) : n = m := by
  induction n generalizing input m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      have early : checkReady input = some (s,a) := by cases input <;> exact first
      rw [advanceJobs_succ,consume_once early] at second
      contradiction
  | succ n ih =>
    cases m with
    | zero =>
      have early : checkReady input = some (t,b) := by cases input <;> exact second
      rw [advanceJobs_succ,consume_once early] at first
      contradiction
    | succ m =>
      rw [advanceJobs_succ] at first second
      exact congrArg Nat.succ (ih first second)

theorem ask_unique {s t u : AsyncGenerators.State} {req : Request} {n m : Nat} {a b : Outcome}
    (left : ask s req n = some (t,a)) (right : ask s req m = some (u,b)) :
    n = m ∧ t = u ∧ a = b := by
  have same := count_unique left right
  subst m
  cases Option.some.inj (left.symm.trans right)
  exact ⟨rfl,rfl,rfl⟩

theorem Answer.ask_eq {s t : AsyncGenerators.State} {q : List Entry} {sync : Generators.State}
    {req : Request} {n : Nat} {out : Outcome} {reply : Reply} (active : Session q t sync)
    (answer : Answer s t req n out reply) : ask s req n = some (t,out) := by
  have empty : t.phase.queue = [] := by
    have aligned := active.aligned
    generalize t.phase = phase at aligned ⊢
    cases aligned with
    | start => rfl
    | @later after _ => cases after <;> rfl
  obtain ⟨mid,done,woke⟩ := Option.bind_eq_some_iff.mp answer.ran
  have unchanged : mid.phase = t.phase := by
    obtain ⟨⟨_,msg⟩,_,hit⟩ := Option.bind_eq_some_iff.mp woke
    cases msg with
    | none => contradiction
    | some pair =>
      obtain ⟨tag,_⟩ := pair
      cases tag <;> cases hit
      rfl
  change checkReady (advanceJobs n (beginRequest s req)) = _
  rw [show advanceJobs n (beginRequest s req) = some mid from done]
  simp [checkReady,unchanged,empty,_root_.guard,woke]

-- ForIn/OfBodyEvaluation reads done first and skips value on completion.
-- A rejection from next is returned immediately, without another close.
def inspect (h : Heap) : Outcome → Option (Except Abrupt (Option Val))
  | .error err => some (.error err)
  | .ok (.prim _) => some (.error (.error .typeError))
  | .ok (.ref p) => do
    let hooks := ({} : Promises.Host).hooks
    let done ← ordinaryGet hooks 1 p doneKey (.ref p) h
    let .ok flag := done.result | none
    if flag.truth then return .ok none
    let value ← ordinaryGet hooks 1 p valueKey (.ref p) done.heap
    let .ok v := value.result | none
    return .ok (some v)

def classify : Reply → Except Abrupt (Option Val)
  | .error reason => .error reason
  | .ok ⟨_,true⟩ => .ok none
  | .ok ⟨v,false⟩ => .ok (some v)

theorem Describes.inspect_eq {h : Heap} {out : Outcome} {reply : Reply}
    (shape : Describes h out reply) : inspect h out = some (classify reply) := by
  match out,reply with
  | .error _,.error _ => cases shape; rfl
  | .ok (.ref p),.ok it =>
    obtain ⟨_,_,_,done,value⟩ := inspect_iterator (h := h) (p := p) (it := it)
      ({} : Promises.Host).hooks shape
    simp only [inspect,done,Option.bind_eq_bind,Option.bind_some,value]
    cases it with
    | mk _ flag => cases flag <;> rfl
  | .ok (.prim _),_ | .error _,.ok _ | .ok (.ref _),.error _ => contradiction

inductive Result where
  | ok (value : Int)
  | error (reason : Abrupt)

def Result.outcome : Result → Outcome
  | .ok n => .ok (.big n)
  | .error e => .error e

def Result.exit : Result → Exit
  | .ok n => .returned (.big n)
  | .error e => .raised e

def Result.failed : Result → Abrupt → Result
  | .ok _,err => .error err
  | .error original,_ => .error original

-- AsyncIteratorClose requires an object but ignores both properties
-- of that object. In particular a finalizer can itself yield.
def afterClose (saved : Result) : Outcome → Result
  | .ok (.ref _) => saved
  | .ok (.prim _) => saved.failed (.error .typeError)
  | .error reason => saved.failed reason

theorem close_agrees (saved : Result) (out : Outcome) :
    ForAwait.afterClose saved.exit out = .finish (afterClose saved out).exit := by
  cases saved <;> cases out with
  | ok value => cases value <;> rfl
  | error => rfl

theorem break_agrees (fallback : Int) (out : Outcome) :
    (ForAwait.afterClose .normal out).followedBy (.ret (.big fallback)) =
      .finish (afterClose (.ok fallback) out).exit := by
  cases out with
  | ok value => cases value <;> rfl
  | error => rfl

def closedResult (saved : Result) : Reply → Result
  | .ok _ => saved
  | .error reason => saved.failed reason

theorem Describes.close_eq {h : Heap} {out : Outcome} {reply : Reply}
    (shape : Describes h out reply) (saved : Result) :
    afterClose saved out = closedResult saved reply := by
  match out,reply with
  | .error _,.error _ => cases shape; rfl
  | .ok (.ref _),.ok _ => rfl
  | .ok (.prim _),_ | .error _,.ok _ | .ok (.ref _),.error _ => contradiction

end ECMA.AsyncGenerators.Consumer
