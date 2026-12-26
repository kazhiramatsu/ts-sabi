import PromiseRaceRun

namespace ECMA.PromiseRace
open Promises (QueueTrace)
open Promises.Combinators (Session)
open Promises.Combinators.Source (advance)
open Promises.Deferred (Answer History Signal history reactionOrder)
open PromiseChains (World Stage promise)

def answer : PromiseChains.Result → Answer
  | .success x => .winner x
  | .failure e => .rejection e

def expected (env : Effect.Store) (h : History) (stages : List Stage) : Answer :=
  match chosen h with
  | none => .pending
  | some x => answer (PromiseChains.Sequence.eval env (result x) stages)

-- The continuation depends only on the first queued reaction. Keep a
-- conditional input symbolic until the selected handler is known.
def predicted (env : Effect.Store) : List Signal → List Stage → Answer
  | [],_ => .pending
  | x :: _,stages => answer (PromiseChains.Sequence.eval env (result x.reply) stages)

theorem projected (c : Prop) [Decidable c] (a b : Signal) :
    result (if c then a else b).reply = if c then result a.reply else result b.reply := by
  split <;> rfl

theorem fulfilled (x : Int) : result (.fulfilled x) = .success x := rfl
theorem rejected (e : Int) : result (.rejected e) = .failure e := rfl

theorem first_signal (x : Signal) (tail : List Signal) :
    chosen (history (x :: tail)) = some x.reply := by
  rw [history,List.foldl_cons]
  change chosen (tail.foldl History.add (.first x.side x.reply)) = _
  induction tail with
  | nil => rfl
  | cons cmd later ih =>
    rw [List.foldl_cons,History.add]
    split
    · exact ih
    · rw [Promises.Deferred.saturated]
      rfl

theorem predicted_eq (env : Effect.Store) (cmds : List Signal) (stages : List Stage) :
    predicted env cmds stages = expected env (history cmds) stages := by
  cases cmds with
  | nil => rfl
  | cons x tail => simp [predicted,expected,first_signal]

def cost (env : Effect.Store) (h : History) (stages : List Stage) : Nat :=
  h.count + if (chosen h).isSome then AsyncChains.cost env stages else 0

structure Report where
  initial : Session
  dispatched : Session
  final : AsyncChains.Segment

def Report.jobs (r : Report) := r.initial.state.jobs.length + r.final.depths.length

-- No symbolically predicted answer controls the interpreter. Run exactly
-- the jobs already queued, inspect the target's actual internal state,
-- and only advance the callbacks when the target settled.
def run (env : Effect.Store) (early late : List Signal) (stages : List Stage) :
    Option Report := do
  let r ← start env early late stages
  let t ← advance r.state.jobs.length r
  let status ← t.state.promises (promise base)
  match status with
  | .pending _ => return ⟨r,t,⟨[],t.state⟩⟩
  | _ => return ⟨r,t,← AsyncChains.stages env (callbacks stages) stages t.state⟩

def observe (stages : List Stage) (s : World) : Option Answer := do
  match ← s.promises (target stages) with
  | .pending [] => return .pending
  | .fulfilled (.prim (.big x)) => return .winner x
  | .rejected (.thrown (.prim (.big e))) => return .rejection e
  | _ => none

structure Observed (env : Effect.Store) (h : History) (stages : List Stage)
    (out : Answer) (r : Report) : Prop where
  registered : Armed h (stages.map Stage.link) r.initial.state
  ordered : QueueTrace {} r.initial.state r.initial.state.jobs r.dispatched.state
  measured : r.jobs = cost env h stages
  terminal : observe stages r.final.world = some out
  idle : r.final.world.jobs = []
  pending : out = .pending → r.final.world.promises (target stages) = some (.pending []) ∧
    ∀ host, Promises.step host r.final.world = none

def Execution (env : Effect.Store) (early late : List Signal) (stages : List Stage)
    (out : Answer) : Prop :=
  ∃ r, run env early late stages = some r ∧
    Observed env (history (reactionOrder early late)) stages out r

private theorem processed {env : Effect.Store} {early late : List Signal} {stages : List Stage}
    {h : History} {s : World}
    (started : start env early late stages = some ⟨frame,s⟩)
    (armed : Armed h (stages.map Stage.link) s) :
    ∃ r, run env early late stages = some r ∧ Observed env h stages (expected env h stages) r := by
  have count : s.jobs.length = h.count := by rw [armed.queue,(Promises.Deferred.queued _).1]
  cases pick : chosen h with
  | none =>
    have empty : h = .empty := by cases h <;> simp_all only [chosen,reduceCtorEq]
    subst h
    obtain ⟨idle,waiting,stopped⟩ := stalled armed
    refine ⟨⟨⟨frame,s⟩,⟨frame,s⟩,⟨[],s⟩⟩,?_,armed,?_,?_,?_,idle,fun _ => ⟨waiting,stopped⟩⟩
    · simp [run,started,idle,advance,armed.current]
    · change QueueTrace {} s s.jobs s
      rw [idle]
      exact .stop _
    · simp [Report.jobs,idle,cost,chosen,History.count]
    · change observe stages s = _
      simp [observe,waiting,expected,chosen]
  | some x =>
    let t := win s x (stages.map Stage.link)
    have ran := drain armed pick
    have ready := win_ready x armed
    obtain ⟨final,advanced,size,status,idle⟩ := finish_links env (aligned stages) ready
    refine ⟨⟨⟨frame,s⟩,⟨frame,t⟩,final⟩,?_,armed,fifo armed pick,?_,?_,idle,?_⟩
    · simp only [run,started,bind,Option.bind,count,ran,ready.current]
      rw [advanced]
      cases x <;> rfl
    · simp [Report.jobs,count,cost,pick,size]
    · change observe stages final.world = _
      unfold observe target
      rw [status]
      simp only [expected,pick]
      cases PromiseChains.Sequence.eval env (result x) stages <;> rfl
    · intro pending
      simp only [expected,pick] at pending
      cases eq : PromiseChains.Sequence.eval env (result x) stages <;> simp [eq,answer] at pending

theorem total (env : Effect.Store) (early late : List Signal) (stages : List Stage) :
    Execution env early late stages (expected env (history (reactionOrder early late)) stages) := by
  obtain ⟨s,started,armed⟩ := installed env early late stages
  exact processed started armed

theorem execution_iff {env : Effect.Store} {early late : List Signal} {stages : List Stage}
    {out : Answer} : Execution env early late stages out ↔
      out = expected env (history (reactionOrder early late)) stages := by
  constructor
  · rintro ⟨r,ran,seen⟩
    obtain ⟨t,other,actual⟩ := total env early late stages
    rw [ran] at other
    cases other
    exact Option.some.inj (seen.terminal.symm.trans actual.terminal)
  · rintro rfl
    exact total env early late stages

theorem pending_iff (env : Effect.Store) (early late : List Signal) (stages : List Stage) :
    Execution env early late stages .pending ↔ early = [] ∧ late = [] := by
  rw [execution_iff,← Promises.Deferred.race_mixed_pending,Promises.Deferred.mixed_execution_iff]
  cases history (reactionOrder early late) with
  | empty => rfl
  | first _ x | both _ x _ =>
    have completed : answer (PromiseChains.Sequence.eval env (result x) stages) ≠ .pending := by
      cases PromiseChains.Sequence.eval env (result x) stages <;> simp [answer]
    cases x <;> simp [expected,chosen,Promises.Deferred.expected] at completed ⊢ <;> exact Ne.symm completed

end ECMA.PromiseRace
