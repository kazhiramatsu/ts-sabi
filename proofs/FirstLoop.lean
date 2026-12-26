import IndexLoop
import EarlyReturn

/- Unlike a fold, a return inside the loop exits before the increment.
   The bound counts the final failed test only on the no-match path. -/
namespace FirstLoop
open IndexLoop
variable {α β ι : Type} (counter : Counter ι)

def run (xs : List α) (p : α → Term Bool) (hit : ι → α → Term β) (miss : Term β) :
    Nat → ι → Option (Except Fault β)
  | 0, _ => none
  | fuel + 1, i =>
    if counter.test i xs.length then
      match read counter xs i with
      | .error f => some (.error f)
      | .ok x =>
        match (p x).execute with
        | .error f => some (.error f)
        | .ok true => some (hit i x).execute
        | .ok false => run xs p hit miss fuel (counter.increment i)
    else some miss.execute

theorem suffix (p : α → Term Bool) (hit : ι → α → Term β) (miss : Term β)
    (seen tail : List α) (valid : (seen ++ tail).length < NativeArray.limit)
    (fuel : Nat) (enough : tail.length < fuel) :
    run counter (seen ++ tail) p hit miss fuel (counter.encode seen.length) =
      some (Term.firstFrom p (hit ∘ counter.encode) miss seen.length tail).execute := by
  induction tail generalizing seen fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [List.append_nil] at valid ⊢
      rw [run, counter.compare _ _ valid valid, decide_eq_false (Nat.lt_irrefl _), Term.first_nil]
      rfl
  | cons x tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have live : seen.length < (seen ++ x :: tail).length := by simp
      have safe := Nat.lt_trans live valid
      simp only [run, counter.compare _ _ safe valid, decide_eq_true live, ↓reduceIte,
        read_current counter seen x tail valid, Term.first_cons]
      cases (p x).execute with
      | error => rfl
      | ok test =>
        cases test with
        | true => rfl
        | false =>
          rw [counter.advance _ safe]
          have step := ih (seen ++ [x]) (by simpa using valid) fuel (by simpa using enough)
          rw [List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append] at step
          exact step

theorem equivalent (xs : List α) (p : α → Term Bool)
    (hit : JSNumber → α → Term β) (miss : Term β) (valid : xs.length < NativeArray.limit) :
    run number xs p hit miss (xs.length + 1) (number.encode 0) =
      some (Term.firstReturn p hit miss xs).execute :=
  suffix number p hit miss [] xs valid _ (Nat.lt_succ_self _)

end FirstLoop
