import EarlyReturn

/- Project the first successful return to the query used by a contract.
   A failed predicate or a failed selected result must still prevent a
   normal return. Only the payload projection can ignore that status. -/
namespace Locate
variable {α β : Type}

def answer (p : α → Bool) (xs : List α) (yes : JSNumber → α → β) (no : β) :=
  match first p xs with
  | none => no
  | some (i, x) => yes (JSNumber.fromBig i) x

@[simp] theorem answer_constant (p : α → Bool) (xs : List α) (c : β) :
    answer p xs (fun _ _ => c) c = c := by
  unfold answer
  cases first p xs <;> rfl

@[simp] theorem answer_found (p : α → Bool) (xs : List α) :
    answer p xs (fun _ _ => true) false = xs.any p := by
  rw [← List.isSome_find?, ← first_value, answer]
  cases first p xs <;> rfl

@[simp] theorem answer_absent (p : α → Bool) (xs : List α) :
    answer p xs (fun _ _ => false) true = xs.all (fun x => !p x) := by
  rw [← List.not_any_eq_all_not, ← answer_found, answer, answer]
  cases first p xs <;> rfl

@[simp] theorem answer_position (p : α → Bool) (xs : List α) :
    answer p xs (fun i _ => i) (.ord (-0x3ff0000000000000)) =
      indexNumber (xs.findIdx? p) := by
  rw [← first_position, answer]
  cases first p xs <;> rfl

-- The TypeScript literal -1 is read as a positive token and a unary minus.
@[simp] theorem answer_negative_one (p : α → Bool) (xs : List α) :
    answer p xs (fun i _ => i) (JSNumber.ord 0x3ff0000000000000).neg =
      indexNumber (xs.findIdx? p) :=
  answer_position p xs

@[simp low] theorem answer_value (p : α → Bool) (xs : List α) (f : α → β) (miss : β) :
    answer p xs (fun _ x => f x) miss =
      match xs.find? p with
      | some x => f x
      | none => miss := by
  rw [← first_value, answer]
  cases first p xs <;> rfl

end Locate

namespace Term
variable {α β : Type}

@[simp] theorem firstReturn_ok (p : α → Term Bool) (hit : JSNumber → α → Term β)
    (miss : Term β) (xs : List α) :
    (firstReturn p hit miss xs).out.ok =
      ((Outcome.someIn (fun x => (p x).out) xs).ok &&
        Locate.answer (fun x => (p x).out.value) xs (fun i x => (hit i x).out.ok) miss.out.ok) := by
  simp only [firstReturn, firstFrom, bind_out, Outcome.bind, locate, Outcome.locate, Locate.answer]
  cases Locate.first (fun x => (p x).out.value) xs <;> simp

@[simp] theorem firstReturn_value (p : α → Term Bool) (hit : JSNumber → α → Term β)
    (miss : Term β) (xs : List α) :
    (firstReturn p hit miss xs).out.value =
      Locate.answer (fun x => (p x).out.value) xs (fun i x => (hit i x).out.value) miss.out.value := by
  simp only [firstReturn, firstFrom, bind_out, Outcome.bind, locate, Outcome.locate, Locate.answer]
  cases Locate.first (fun x => (p x).out.value) xs <;> simp

end Term
