import ScalarTemplateLaws
import Effects

/- With string substitutions the intrinsic tag receives all evaluated
   arguments. Accessing the frozen raw parts is total, and ToString on a
   string is the identity. A capacity check happens on the final value. -/
namespace Source.Scalar.Raw
open JSText

abbrev Hole := Term Units × Units

def arguments : List Hole → List (Term Units)
  | [] => []
  | (v,tail) :: more => v :: .ret tail :: arguments more

def evaluate : List Hole → Except Fault (List (Units × Units))
  | [] => .ok []
  | (v,tail) :: more => do
    let t ← v.execute
    return (t,tail) :: (← evaluate more)

def assemble (head : Units) (values : List (Units × Units)) : Units :=
  head ++ values.flatMap fun (v,tail) => v ++ tail

theorem collect (head : Units) (xs : List Hole) :
    collectText (.ok head) (arguments xs) = (evaluate xs).map (assemble head) := by
  induction xs generalizing head with
  | nil => simp [arguments,collectText,evaluate,Except.map,assemble]
  | cons x xs ih =>
    obtain ⟨v,tail⟩ := x
    rw [arguments,collectText,collectText,Term.execute_ret,evaluate]
    cases v.execute with
    | error f => exact collectText_error _ _
    | ok t =>
      change collectText (.ok (head ++ t ++ tail)) (arguments xs) = _
      rw [ih]
      cases evaluate xs <;> simp [Except.map,Except.bind,Bind.bind,Pure.pure,Except.pure,
        assemble,List.append_assoc]

theorem execution (head : Units) (xs : List Hole) (legal : Valid head) :
    (concatTextArgs (.ret head) (arguments xs)).execute =
      (evaluate xs).bind fun values =>
        let text := assemble head values
        if Valid text then .ok text else .error .textCapacity := by
  rw [execute_concatTextArgs,Term.execute_ret,collect]
  cases xs with
  | nil => simp [-JSText.Valid,arguments,evaluate,Except.bind,assemble,legal]
  | cons x xs =>
    rw [ite_eq_right (by cases x; simp [arguments])]
    cases evaluate (x :: xs) <;> rfl

theorem argument_failure (head : Units) (xs : List Hole) (f : Fault) (legal : Valid head)
    (failed : evaluate xs = .error f) :
    (concatTextArgs (.ret head) (arguments xs)).execute = .error f := by
  rw [execution head xs legal,failed]
  rfl

end Source.Scalar.Raw
