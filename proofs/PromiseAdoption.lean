import PromiseRead

/- Returned native promises. The outer chain is installed before jobs
   run. A pure handler can immediately return/throw a bigint, return a
   fresh settled promise, or return the child of a settled promise with
   one nested then/catch handler. Nested callbacks capture the argument
   of the outer callback. Only the selected branch allocates anything. -/
namespace ECMA.PromiseAdoption
open Objects
open Promises (Host Job Outcome)
open PromiseChains (World Seed ActionCode Callback Link)

abbrev Result := PromiseChains.Result

structure Future where
  seed : Result
  inner : Option Result
  deriving DecidableEq

def Future.output (f : Future) := f.inner.getD f.seed
def Future.turns (f : Future) : Nat := if f.inner.isSome then 4 else 3

inductive Code where
  | plain (action : ActionCode)
  | adopted (seed : Seed) (inner : Option Callback)
  deriving DecidableEq

structure Handler where
  param : Ident
  code : Code
  deriving DecidableEq

-- A promise-returning callback still installs one callable handler.
-- Its result is dispatched by the native branch, never this placeholder.
def Handler.registration (h : Handler) : Callback :=
  let code := match h.code with
    | .plain action => action
    | .adopted (.resolve e) _ => ActionCode.ret e
    | .adopted (.reject e) _ => ActionCode.raise e
  ⟨h.param,code⟩

def Handler.future (env : Effect.Store) (n : Int) (f : Handler) : Option Future :=
  match f.code with
  | .plain _ => none
  | .adopted seed inner =>
    let scope := Effect.put env f.param n
    let out := seed.eval scope
    some ⟨out,inner.map (fun callback => callback.apply scope out.argument)⟩

structure Stage where
  catchOnly : Bool
  ok : Option Handler
  err : Option Handler
  deriving DecidableEq

-- catch(h) invokes then(undefined,h). Retain the syntactic distinction
-- in Stage, and use the same reaction record for execution.
def Stage.link (stage : Stage) : Link :=
  .thenCall (stage.ok.map Handler.registration) (stage.err.map Handler.registration)

def Stage.future (env : Effect.Store) (input : Result) (stage : Stage) : Option Future :=
  let callback := match input with
    | .success _ => stage.ok
    | .failure _ => stage.err
  callback.bind (Handler.future env input.argument)

def Stage.eval (env : Effect.Store) (input : Result) (stage : Stage) :=
  match stage.future env input with
  | none => stage.link.eval env input
  | some f => f.output

def Stage.turns (env : Effect.Store) (input : Result) (stage : Stage) : Nat :=
  match stage.future env input with
  | none => 1
  | some f => f.turns

def evaluate (env : Effect.Store) : Result → List Stage → Result
  | input,[] => input
  | input,stage :: tail => evaluate env (stage.eval env input) tail

def count (env : Effect.Store) : Result → List Stage → Nat
  | _,[] => 0
  | input,stage :: tail => stage.turns env input + count env (stage.eval env input) tail

theorem count_bounds (env : Effect.Store) (input : Result) (stages : List Stage) :
    stages.length ≤ count env input stages ∧ count env input stages ≤ 4*stages.length := by
  induction stages generalizing input with
  | nil => simp [count]
  | cons stage tail ih =>
    have bounds : 1 ≤ stage.turns env input ∧ stage.turns env input ≤ 4 := by
      unfold Stage.turns
      split
      · decide
      · unfold Future.turns
        split <;> decide
    have rest := ih (stage.eval env input)
    rw [count,List.length_cons]
    omega

-- The carried host for each job names the pure callback result at that
-- site. QueueTrace verifies each dispatch, even when the next function
-- closes over a different environment. History composes these traces.
inductive History : World → List Job → World → Prop where
  | stop (s) : History s [] s
  | sync {s t : World} (change : Promises.Appends s t) : History s [] t
  | turn {s t : World} {job : Job} {host : Host}
      (step : Promises.QueueTrace host s [job] t) : History s [job] t
  | append {s t u : World} {a b : List Job}
      (first : History s a t) (last : History t b u) : History s (a ++ b) u

theorem History.fifo {s t : World} {seen : List Job} (h : History s seen t) :
    ∃ more, seen ++ t.jobs = s.jobs ++ more := by
  induction h with
  | stop => exact ⟨[],by simp⟩
  | sync change => exact change.2
  | turn step => exact step.fifo
  | append _ _ ih₁ ih₂ =>
    obtain ⟨left,a⟩ := ih₁
    obtain ⟨right,b⟩ := ih₂
    exact ⟨left ++ right,by rw [List.append_assoc,b,← List.append_assoc,a,List.append_assoc]⟩

theorem History.retains {s t : World} {seen : List Job} (h : History s seen t) :
    Promises.Retains s t := by
  induction h with
  | stop => exact (Promises.Appends.refl _).1
  | sync change => exact change.1
  | turn step =>
    have keep {s t : World} {xs : List Job} {host : Host}
        (trace : Promises.QueueTrace host s xs t) : Promises.Retains s t := by
      induction trace with
      | stop => exact (Promises.Appends.refl _).1
      | sync change _ ih => exact change.1.trans ih
      | turn _ ran _ ih => exact (Promises.step_retains ran).trans ih
    exact keep step
  | append _ _ ih₁ ih₂ => exact ih₁.trans ih₂

structure Report where
  seen : List Job
  last : World

def dispatch : List Host → World → Option Report
  | [],s => some ⟨[],s⟩
  | h :: tail,s => do
    let first :: _ := s.jobs | none
    let t ← PromiseChains.one h s
    let rest ← dispatch tail t
    return ⟨first :: rest.seen,rest.last⟩

theorem dispatched {hosts : List Host} {s : World} {report : Report}
    (ok : dispatch hosts s = some report) :
    report.seen.length = hosts.length ∧ History s report.seen report.last := by
  induction hosts generalizing s report with
  | nil => cases ok; exact ⟨rfl,.stop _⟩
  | cons h tail ih =>
    cases head : s.jobs with
    | nil => simp [dispatch,head] at ok
    | cons job jobs =>
      cases step : Promises.step h s with
      | none => simp [dispatch,head,PromiseChains.one,step] at ok
      | some pair =>
        obtain ⟨t,resumed⟩ := pair
        cases resumed with
        | some => simp [dispatch,head,PromiseChains.one,step] at ok
        | none =>
          cases rest : dispatch tail t with
          | none => simp [dispatch,head,PromiseChains.one,step,rest] at ok
          | some later =>
            simp [dispatch,head,PromiseChains.one,step,rest] at ok
            subst report
            obtain ⟨size,trace⟩ := ih rest
            have first : History s [job] t := .turn (.turn head step (.stop _))
            exact ⟨by simp [size],first.append trace⟩

end ECMA.PromiseAdoption
