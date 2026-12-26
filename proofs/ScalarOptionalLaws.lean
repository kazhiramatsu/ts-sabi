import ScalarSequence
import Effects
import EcmaStringLaws

/- Optional string access in the typed interpreter. The receiver may
   fail or be nullish before any arguments become observable. A missing
   numeric property agrees with the independent primitive interpreter. -/
namespace Source.Scalar
open Primitive JSText

theorem execute_optionalText (input : Term Value) (next : Units → Term Value) :
    (optionalText input next).execute = input.execute.bind fun v =>
      match v with
      | .null | .undef => .ok .undef
      | .str s => (next s).execute
      | _ => .error .projection := by
  rw [optionalText, Term.execute_bind]
  congr 1
  funext v
  cases v <;> rfl

theorem optionalText_fault (input : Term Value) (next : Units → Term Value)
    (f : Fault) (failed : input.execute = .error f) :
    (optionalText input next).execute = .error f := by
  rw [execute_optionalText, failed]
  rfl

theorem optionalText_nullish (input : Term Value) (next : Units → Term Value)
    {v : Value} (ok : input.execute = .ok v) (stop : v.nullish = true) :
    (optionalText input next).execute = .ok .undef := by
  rw [execute_optionalText, ok]
  cases v <;> first | rfl | contradiction

theorem optionalText_string (input : Term Value) (next : Units → Term Value)
    (text : Units) (ok : input.execute = .ok (.str text)) :
    (optionalText input next).execute = (next text).execute := by
  rw [execute_optionalText, ok]
  rfl

theorem optionalText_scope {ρ : Type} (env : Env ρ) (key : List Nat) (nonempty : key ≠ []) :
    (push env [] (.str (fun p : ρ × Units => Term.ret p.2))) key =
      (env key).map (Typed.reindex Prod.fst) := by
  simp [push, nonempty]

theorem unitAtIndex_some (s : Units) (x : JSNumber) (u : UInt16) :
    unitAtIndex? s x = some [u] ↔ ∃ k, x.Position k ∧ s[k]? = some u := by
  rw [← Outcome.lookup_success, Outcome.run_lookup]
  unfold unitAtIndex?
  cases x.index?.bind (fun i => s[i]?) <;> simp [JSText.unit]

theorem unitAtIndex_none (s : Units) (x : JSNumber) :
    unitAtIndex? s x = none ↔ ¬ ∃ k, x.Position k ∧ k < s.length := by
  rw [← x.bounds_iff]
  unfold unitAtIndex?
  rw [← Outcome.run_lookup]
  simp only [Outcome.lookup, Outcome.run]
  by_cases hit : x.inBounds s.length = true <;> simp [-JSNumber.inBounds, hit]

theorem unitAtIndex_native (s : Units) (x : JSNumber) :
    ECMA.native .textIndex [.str s, .num x] =
      some (.ok (match unitAtIndex? s x with | some v => .str v | none => .undef)) := by
  cases found : unitAtIndex? s x with
  | none => exact (ECMA.TextMethods.indexed_missing s x).mpr ((unitAtIndex_none s x).mp found)
  | some value =>
    obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact (ECMA.TextMethods.indexed_number s x u).mpr ((unitAtIndex_some s x u).mp found)

theorem unitAtIndex_negZero (s : Units) :
    unitAtIndex? s .negZero = unitAtIndex? s (.ord 0) := by rfl

end Source.Scalar
