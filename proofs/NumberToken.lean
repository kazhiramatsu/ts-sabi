import SourceTemplate
import Numeral

/- Keep the spelling and the rounded magnitude at each occurrence. The
   compiler's decimal rendering is only a suggestion for the latter. -/
namespace Source

def numberTokens (text : List Nat) : Option (List (List Nat)) :=
  (programLex text).map (List.filterMap fun t =>
    match t with
    | .word w => if numberHead w && w.getLast? != some 110 then some w else none
    | _ => none)

def numerals (text : List Nat) : Option (List (List Nat × Nat)) :=
  (numberTokens text).bind (List.mapM fun raw => (Numeral.read raw).map (raw, ·))

@[simp] def numberLiteral {text : List Nat} {values : List (List Nat × Nat)}
    (_ : numerals text = some values) (i : Nat) (raw : List Nat) (code : Nat)
    (_ : values[i]? = some (raw, code)) : JSNumber := .ord code

theorem number_source {text : List Nat} {values : List (List Nat × Nat)}
    (checked : numerals text = some values) (i : Nat) (raw : List Nat) (code : Nat)
    (occurs : values[i]? = some (raw, code)) :
    (numberTokens text).bind (·[i]?) = some raw ∧
      (numberLiteral checked i raw code occurs).Valid ∧
      ∃ x, Numeral.parse raw = some x ∧ Rounding.Nearest x.numerator x.denominator code := by
  obtain ⟨rs, hr, hv⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨token, ht, decode⟩ := (mapM_at _ hv i _).mp occurs
  obtain ⟨n, h, hpair⟩ := Option.map_eq_some_iff.mp decode
  cases hpair
  exact ⟨by rw [hr]; exact ht, Numeral.valid _ _ h, (Numeral.read_iff _ _).mp h⟩

end Source
