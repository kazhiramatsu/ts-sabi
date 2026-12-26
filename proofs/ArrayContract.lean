import Indexed

/- A length equality and one condition per in-bounds position suffice
   for extensional equality. The filler outside the bounds is immaterial. -/
namespace Outcome
variable {α : Type} {xs ys : List α}

theorem checked_ext [Inhabited α] (len : xs.length = ys.length)
    (same : ∀ i, i < xs.length → xs[i]?.getD default = ys[i]?.getD default) : xs = ys := by
  apply List.ext_getElem len
  intro i hi hj
  have h := same i hi
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using h

theorem everyIndexed_if {b : Bool} {p : α → Nat → Outcome Bool}
    (safe : b = true → ∀ i (hi : i < xs.length), (p xs[i] i).ok = true) :
    b = false ∨ (everyIndexed p xs).ok = true := by
  cases b with
  | false => exact .inl rfl
  | true => exact .inr (everyIndexed_ok p xs (safe rfl))

end Outcome
