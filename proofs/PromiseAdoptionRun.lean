import PromiseAdoptionExecution

/- Each next stage reads the argument from the actual queued reaction.
   The induction carries registered handlers and fresh slot bounds for
   every remaining link. Execution has no externally supplied fuel. -/
namespace ECMA.PromiseAdoption
open Objects
open Promises (Outcome Job)
open PromiseChains (World Ready Link promise resolver one onFulfilled onRejected)

def argument : Outcome → Option Result
  | .ok (.prim (.big n)) => some (.success n)
  | .error (.thrown (.prim (.big n))) => some (.failure n)
  | _ => none

theorem argument_of (input : Result) : argument input.outcome = some input := by
  cases input <;> rfl

def runStage (env : Effect.Store) (links : List Link) (stage : Stage) (s : World) :
    Option Report := do
  let [.reaction (.handlers _ _ _) out] := s.jobs | none
  let input ← argument out
  match stage.future env input with
  | none => dispatch [PromiseChains.host env links] s
  | some future => future.run s

def advance (env : Effect.Store) (links : List Link) : List Stage → World → Option Report
  | [],s => some ⟨[],s⟩
  | stage :: tail,s => do
    let r ← runStage env links stage s
    let t ← advance env links tail r.last
    return ⟨r.seen ++ t.seen,t.last⟩

def start (env : Effect.Store) (input : Result) (stages : List Stage) :=
  PromiseChains.start env input (stages.map Stage.link)

def run (env : Effect.Store) (input : Result) (stages : List Stage) : Option Report :=
  start env input stages >>= advance env (stages.map Stage.link) stages

def Stage.good (i : Nat) (stage : Stage) :=
  if stage.link.ok.isSome then some (onFulfilled i) else none

def Stage.bad (i : Nat) (stage : Stage) :=
  if stage.link.err.isSome then some (onRejected i) else none

theorem Stage.selected {stage : Stage} {env : Effect.Store} {input : Result} {f : Future}
    (active : stage.future env input = some f) (i : Nat) :
    ∃ fn, PromiseChains.Finally.chosen (stage.good i) (stage.bad i) input.outcome = some fn := by
  cases input with
  | success =>
    cases h : stage.ok with
    | none => simp [future,h] at active
    | some => simp [PromiseChains.Finally.chosen,good,link,Link.ok,h,PromiseChains.Result.outcome]
  | failure =>
    cases h : stage.err with
    | none => simp [future,h] at active
    | some => simp [PromiseChains.Finally.chosen,bad,link,Link.err,h,PromiseChains.Result.outcome]

theorem stage_complete (env : Effect.Store) {i : Nat} {links tail : List Link}
    {stage : Stage} {input : Result} {s : World}
    (found : links[i]? = some stage.link) (ready : Ready i input (stage.link :: tail) s) :
    ∃ t, runStage env links stage s = some t ∧
      t.seen.length = stage.turns env input ∧ History s t.seen t.last ∧
      Ready (i+1) (stage.eval env input) tail t.last := by
  have head : s.jobs = [.reaction (.handlers (resolver (i+1)) (stage.good i)
      (stage.bad i)) input.outcome] := ready.queue
  cases future : stage.future env input with
  | none =>
    obtain ⟨t,turned,after⟩ := PromiseChains.step_ready env found ready
    let job := Job.reaction (PromiseChains.reaction i stage.link) input.outcome
    refine ⟨⟨[job],t⟩,?_,?_,.turn (.turn head turned (.stop _)),?_⟩
    · simp [runStage,head,argument_of,future,dispatch,one,turned,job,
        PromiseChains.reaction,Stage.good,Stage.bad]
    · simp [Stage.turns,future]
    · simpa [Stage.eval,future] using after
  | some f =>
    obtain ⟨fn,selected⟩ := Stage.selected future i
    have free : PromiseChains.Space (i+1+tail.length) s := by
      rw [show i+1+tail.length = i+(tail.length+1) by omega]
      exact ready.space
    obtain ⟨unused,target,pending⟩ := ready.pending
    have before : Open (i+1) tail s := ⟨⟨free,pending,target⟩,unused⟩
    obtain ⟨t,done,after⟩ := Future.completed before head selected f
    obtain ⟨size,trace⟩ := Future.ran done
    refine ⟨t,?_,?_,trace,?_⟩
    · simp [runStage,head,argument_of,future,done]
    · simp [Stage.turns,future,size]
    · simpa [Stage.eval,future] using after

theorem advance_complete (env : Effect.Store) {i : Nat} {links : List Link}
    {stages : List Stage} {input : Result} {s : World}
    (indexed : ∀ j, (stages.map Stage.link)[j]? = links[i+j]?)
    (ready : Ready i input (stages.map Stage.link) s) :
    ∃ t, advance env links stages s = some t ∧ t.seen.length = count env input stages ∧
      History s t.seen t.last ∧
      t.last.promises (promise (i+stages.length)) = some (.settled (evaluate env input stages).outcome) ∧
      t.last.jobs = [] := by
  induction stages generalizing i input s with
  | nil => exact ⟨⟨[],s⟩,rfl,rfl,.stop _,ready.current,ready.queue⟩
  | cons stage tail ih =>
    have found : links[i]? = some stage.link := by simpa using (indexed 0).symm
    obtain ⟨first,ran,steps,trace,later⟩ := stage_complete env found
      (tail := tail.map Stage.link) ready
    have aligned : ∀ j, (tail.map Stage.link)[j]? = links[i+1+j]? := by
      intro j
      rw [show i+1+j = i+(j+1) by omega]
      simpa using indexed (j+1)
    obtain ⟨last,done,more,rest,settled,quiet⟩ := ih aligned later
    refine ⟨⟨first.seen ++ last.seen,last.last⟩,?_,?_,trace.append rest,?_,quiet⟩
    · simp [advance,ran,done]
    · simp [count,steps,more]
    · rw [List.length_cons,show i+(tail.length+1) = i+1+tail.length by omega,evaluate]
      exact settled

theorem total (env : Effect.Store) (input : Result) (stages : List Stage) :
    ∃ s t, start env input stages = some s ∧ run env input stages = some t ∧
      t.seen.length = count env input stages ∧ History s t.seen t.last ∧
      t.last.promises (promise stages.length) = some (.settled (evaluate env input stages).outcome) ∧
      t.last.jobs = [] := by
  obtain ⟨s,registered,ready⟩ := PromiseChains.installed env input (stages.map Stage.link)
  obtain ⟨t,done,size,trace,settled,quiet⟩ :=
    advance_complete env (links := stages.map Stage.link) (by simp) ready
  exact ⟨s,t,registered,by simp [run,start,registered,done],size,trace,by simpa using settled,quiet⟩

end ECMA.PromiseAdoption
