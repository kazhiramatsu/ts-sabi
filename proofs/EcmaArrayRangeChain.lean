import EcmaArrayRangeSelection

/- Model the two observable references of a chained call. original
   tracks the initial array even after a copying method, active tracks
   the last receiver (also retained on abrupt completion). A successful
   toReversed permanently separates the two references. -/
namespace ECMA.Arrays.Sparse.RangeOps
open Primitive Splice

structure Result where
  original : State
  active : State
  aliases : Bool
  error : Option Error

def chain (s : State) : List Method → Result
  | [] => ⟨s,s,true,none⟩
  | m :: rest =>
    let out := m.run s
    match out.error with
    | some e => ⟨out.state,out.state,true,some e⟩
    | none =>
      let answer := chain out.state rest
      if m.fresh then { answer with original := s, aliases := false } else answer

def mutating : List Method → List Method
  | [] => []
  | m :: ms => if m.fresh then [] else m :: mutating ms

variable {s t : State} {m : Method} {e : Error}

theorem on_error (step : m.run s = failed t e) (rest : List Method) :
    chain s (m :: rest) = ⟨t,t,true,some e⟩ := by
  rw [chain, step]; rfl

theorem on_success (step : m.run s = done t) (rest : List Method) :
    chain s (m :: rest) =
      if m.fresh then { chain t rest with original := s, aliases := false } else chain t rest := by
  rw [chain, step]; rfl

theorem after_copy (s : State) (rest : List Method) :
    chain s (.toReversed :: rest) =
      { chain (reversed s) rest with original := s, aliases := false } := by rfl

theorem original_state (s : State) (methods : List Method) :
    (chain s methods).original = (chain s (mutating methods)).active := by
  induction methods generalizing s with
  | nil => rfl
  | cons m rest ih =>
    by_cases fresh : m.fresh = true
    · cases m <;> first | rfl | cases fresh
    · rw [mutating, ite_eq_right fresh, chain, chain]
      simp only [ite_eq_right fresh]
      split
      · rfl
      · exact ih _

theorem aliases_same (s : State) (methods : List Method) (alias : (chain s methods).aliases = true) :
    (chain s methods).original = (chain s methods).active := by
  induction methods generalizing s with
  | nil => rfl
  | cons m rest ih =>
    cases step : m.run s with
    | mk t err =>
      cases err with
      | some e => rw [on_error (t := t) (e := e) step]
      | none =>
        rw [on_success (t := t) step] at alias ⊢
        cases h : m.fresh <;> rw [h] at alias
        · exact ih _ alias
        · contradiction

theorem chain_safe (ok : Valid s) (methods : List Method) :
    Valid (chain s methods).active ∧ (chain s methods).active.length = s.length := by
  induction methods generalizing s with
  | nil => exact ⟨ok,rfl⟩
  | cons m rest ih =>
    have step := m.safe ok
    cases out : m.run s with
    | mk t err =>
      rw [out] at step
      have more := ih step.valid
      cases err with
      | some e =>
        rw [on_error (t := t) (e := e) out]
        exact ⟨step.valid,step.length⟩
      | none =>
        rw [on_success (t := t) out]
        split <;> exact ⟨more.1,more.2.trans step.length⟩

theorem source_safe (ok : Valid s) (methods : List Method) :
    Valid (chain s methods).original ∧ (chain s methods).original.length = s.length := by
  rw [original_state]
  exact chain_safe ok _

theorem effect (ok : Ordinary s) (methods : List Method) :
    (chain s methods).error = none ∧
    (chain s methods).aliases = methods.all (fun m => !m.fresh) ∧
    Describes s (chain s methods).active (select s.length methods) := by
  induction methods generalizing s with
  | nil => exact ⟨rfl,rfl,ok,rfl,fun _ _ => rfl⟩
  | cons m rest ih =>
    obtain ⟨t,step,h⟩ := m.effect ok
    obtain ⟨total,alias,more⟩ := ih h.ok
    rw [h.length] at more
    have stacked : Describes s (chain t rest).active (select s.length (m::rest)) :=
      h.trans more (fun _ bound => select_inside rest bound)
    rw [on_success step, List.all_cons]
    cases m.fresh
    · exact ⟨total,alias,stacked⟩
    · exact ⟨total,rfl,stacked⟩

theorem source_effect (ok : Ordinary s) (methods : List Method) :
    Describes s (chain s methods).original (select s.length (mutating methods)) := by
  rw [original_state]
  exact (effect ok _).2.2

theorem observes (ok : Ordinary s) (methods : List Method) (i : Nat) (inside : i < s.length) :
    present (chain s methods).active i = (select s.length methods i).read s ∧
    present (chain s methods).original i = (select s.length (mutating methods) i).read s :=
  ⟨(effect ok methods).2.2.read i inside,(source_effect ok methods).read i inside⟩

end ECMA.Arrays.Sparse.RangeOps
