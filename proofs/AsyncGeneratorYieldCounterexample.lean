import AsyncGeneratorObservation
import AsyncGeneratorYieldRead
import GeneratorYieldCounterexample

/- The caller can recover a violating yield from the fulfilled promise
   and its iterator object. If there is no yield, even a prefix with
   arbitrary primitive interruptions cannot expose one. -/
namespace ECMA.AsyncGenerators.Yields
open Objects Projection
open Generators.Yields (Defect defect defect_iff defect_cases observed_iff)

def Exposes (w : Promises.State) (p : Ref) (v : Val) : Prop :=
  ∃ ref, w.promises p = some (.fulfilled (.ref ref)) ∧
    w.heap ref = iteratorObject ⟨v,false⟩

def File.Violated (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool false))

def diagnose (ts js : List Nat) (x : Int) : Option Defect := do
  let f ← readPair ts js
  defect (f.output x) fun y => f.post.eval (f.args x y)

structure Counterexample (ts js : List Nat) (x : Int) (d : Defect)
    (f : File) (t : AsyncGenerators.State) : Prop where
  pair : Corresponds ts js f
  drained : Drained ts js f x (probes (f.output x)) t
  completed : t.phase = .completed
  reason : match d with
    | .empty => ∀ cmds s, Closed.Basic cmds → runFile (readTS ts) f.name x cmds = some s →
        runFile (readJS js) f.name x cmds = some s ∧ ∀ p ∈ s.refs, ∀ v, ¬ Exposes s.world p v
    | .invalid y => (∃ p ∈ t.refs, Exposes t.world p (.big y)) ∧ f.Violated x y

variable {ts js : List Nat} {f : File} {x : Int} {d : Defect}
    {t : AsyncGenerators.State} {cmds : List Command} {p : Ref} {v : Val}
    {startState : Generators.State}

theorem Exposes.observe {w : Promises.State} (hit : Exposes w p v) (hooks : Hooks) :
    AsyncGenerators.observe hooks w p = some (.settled (.ok ⟨v,false⟩)) := by
  obtain ⟨_,ok,shape⟩ := hit
  simp [AsyncGenerators.observe,ok,readIterator_exact hooks shape]

theorem exposes_iff (checked : Prefix startState cmds t) (hooks : Hooks) (mem : p ∈ t.refs) :
    Exposes t.world p v ↔ observe hooks t.world p = some (.settled (.ok ⟨v,false⟩)) := by
  refine ⟨fun hit => hit.observe hooks,?_⟩
  intro ok
  obtain ⟨e,entry,rfl⟩ := List.mem_map.mp mem
  rcases List.mem_append.mp entry with old | queued
  · obtain ⟨r,hit,rfl⟩ := List.mem_map.mp old
    obtain ⟨done,seen⟩ := checked.delivered r hit
    rw [observed_delivery hooks done seen] at ok
    simp only [Option.some.injEq,Observation.settled.injEq] at ok
    exact ⟨_,delivered_result done seen ok⟩
  · simp [observe,(checked.pending e queued).1] at ok

theorem values_iff (checked : Prefix startState cmds t) :
    v ∈ values t ↔ ∃ p ∈ t.refs, Exposes t.world p v := by
  let hooks : Hooks := fun _ _ _ => unsupported
  rw [values,observed_iff,← checked.settled_iff hooks]
  exact exists_congr fun p => and_congr_right fun mem => (exposes_iff checked hooks mem).symm

theorem ProgramCorrect.observable (correct : ProgramCorrect ts js) (pair : Corresponds ts js f)
    (basic : Closed.Basic cmds) (ran : runFile (readJS js) f.name x cmds = some t)
    (mem : p ∈ t.refs) (hooks : Hooks)
    (ok : observe hooks t.world p = some (.settled (.ok ⟨v,false⟩))) :
    Exposes t.world p v ∧ ∃ y, v = Val.big y ∧ f.Meets x y := by
  rw [← pair.run_eq] at ran
  have checked := (pair.prefixRun basic ran).2
  have hit := (exposes_iff checked hooks mem).mpr ok
  exact ⟨hit,pair.holds (pair.correct.mp correct x) checked v
    ((values_iff checked).mpr ⟨p,mem,hit⟩)⟩

theorem failed_iff_diagnosed :
    check ts js x = some false ↔ ∃ d, diagnose ts js x = some d := by
  unfold check diagnose
  cases readPair ts js with
  | none => simp
  | some f =>
    simp only [Option.map_some,Option.some.injEq,Option.bind_eq_bind,Option.bind_some]
    exact defect_iff (f.output x) fun y => f.post.eval (f.args x y)

theorem refute (found : diagnose ts js x = some d) :
    ¬ ProgramCorrect ts js ∧ ∃ f t, Counterexample ts js x d f t := by
  refine ⟨failed_at x (failed_iff_diagnosed.mpr ⟨d,found⟩),?_⟩
  obtain ⟨f,parsed,hit⟩ := Option.bind_eq_some_iff.mp found
  have pair := readPair_iff.mp parsed
  obtain ⟨t,drained,completed,full⟩ := pair.realized x
  refine ⟨f,t,pair,drained,completed,?_⟩
  have why := defect_cases hit
  cases d with
  | empty =>
    have empty : f.output x = [] := why
    intro schedule s basic ran
    obtain ⟨same,checked⟩ := pair.prefixRun basic ran
    refine ⟨same,?_⟩
    intro p mem v shown
    have sub : (values s).Sublist ((f.output x).map Val.big) :=
      projected_values (Reader.closed pair.1).1 checked.projection
    have member := sub.subset ((values_iff checked).mpr ⟨p,mem,shown⟩)
    simp [empty] at member
  | invalid y =>
    have wrong : y ∈ f.output x ∧ f.post.eval (f.args x y) = false := why
    have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1).2)
    rw [wrong.2] at actual
    refine ⟨(values_iff drained.checked).mp ?_,actual⟩
    rw [full]
    exact List.mem_map.mpr ⟨y,wrong.1,rfl⟩

end ECMA.AsyncGenerators.Yields
