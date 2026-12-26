import ScalarSequence
import TextCapacity

/- The arguments of String.prototype.concat are evaluated from left to
   right before its capacity check. Each substitution of an untagged
   template completes its own concatenation before the next hole. -/
namespace Source.Scalar
open JSText

-- Accumulate the arguments without imposing a capacity check on an
-- unfinished prefix. The accumulator is an internal list of code units.
def collectText (a : Except Fault Units) : List (Term Units) → Except Fault Units
  | [] => a
  | x :: xs => collectText (a.bind fun s => x.execute.map (List.append s)) xs

theorem collectText_error (f : Fault) (xs : List (Term Units)) :
    collectText (.error f) xs = .error f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem execute_concatTextArgs (first : Term Units) (xs : List (Term Units)) :
    (concatTextArgs first xs).execute =
      if xs.isEmpty then first.execute else
        (collectText first.execute xs).bind fun s =>
          if Valid s then .ok s else .error .textCapacity := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      change (Term.concatText first x).execute =
        (first.execute.bind fun s => x.execute.map (List.append s)).bind fun s =>
          if Valid s then .ok s else .error .textCapacity
      rw [Term.execute_concatText]
      cases first.execute <;> cases x.execute <;> simp [Except.bind, Except.map, List.append_eq]
    | cons y ys =>
      rw [concatTextArgs, ite_eq_right (by simp), ih, Term.append, Term.execute_binary]
      rfl

theorem concatTextArgs_argument_fault (first : Term Units)
    (before after : List (Term Units)) (x : Term Units) (s : Units) (f : Fault)
    (ready : collectText first.execute before = .ok s) (failed : x.execute = .error f) :
    (concatTextArgs first (before ++ x :: after)).execute = .error f := by
  have split (result : Except Fault Units) (a b : List (Term Units)) :
      collectText result (a ++ b) = collectText (collectText result a) b := by
    induction a generalizing result with
    | nil => rfl
    | cons _ _ ih => exact ih _
  rw [execute_concatTextArgs, ite_eq_right (by simp), split, ready, collectText, failed]
  rw [show (Except.bind (.ok s) fun t => (Except.error f).map (List.append t)) =
    .error f from rfl, collectText_error]
  rfl

theorem template_hole (first value : Term Units) (tail : Units) :
    (concatTextArgs first [value, .ret tail]).execute =
      first.execute.bind fun s => value.execute.bind fun t =>
        if Valid (s ++ t ++ tail) then .ok (s ++ t ++ tail) else .error .textCapacity := by
  rw [execute_concatTextArgs, collectText]
  cases first.execute <;> cases value.execute <;> rfl

theorem template_stops (first value : Term Units) (tail : Units)
    (rest : List (Term Units)) (f : Fault)
    (failed : (concatTextArgs first [value, .ret tail]).execute = .error f) :
    (concatTextArgs (concatTextArgs first [value, .ret tail]) rest).execute = .error f := by
  rw [execute_concatTextArgs, failed, collectText_error]
  split <;> rfl

end Source.Scalar
