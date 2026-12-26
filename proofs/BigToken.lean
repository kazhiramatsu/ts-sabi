import SourceTemplate
import Numeral

/- Bigint tokens have no rounding step. Read the digits from the original
   source even if the compiler's token already uses a different base. -/
namespace Source

def radix (token : List Nat) : Nat × List Nat :=
  match token.filter (· != 95) with
  | 48 :: 120 :: cs | 48 :: 88 :: cs => (16, cs)
  | 48 :: 111 :: cs | 48 :: 79 :: cs => (8, cs)
  | 48 :: 98 :: cs | 48 :: 66 :: cs => (2, cs)
  | cs => (10, cs)

def bigint (raw : List Nat) : Option Nat :=
  let (base, cs) := radix raw.dropLast
  if raw.getLast? == some 110 then Numeral.digits base cs else none

theorem bigint_iff (raw : List Nat) (n : Nat) :
    bigint raw = some n ↔
    let (base, cs) := radix raw.dropLast
    raw.getLast? = some 110 ∧ cs ≠ [] ∧
    (∀ c ∈ cs, Numeral.digit c < base) ∧ n = Numeral.positional base cs := by
  simp only [bigint]
  cases radix raw.dropLast with
  | mk base cs =>
    by_cases suffix : raw.getLast? = some 110
    · cases cs <;> simp [suffix, Numeral.digits, Numeral.scan_iff]
    · simp [suffix]

def bigTokens (text : List Nat) : Option (List (List Nat)) :=
  (programLex text).map (List.filterMap fun t =>
    match t with
    | .word w =>
      if w.head?.any (fun n => 48 ≤ n && n ≤ 57) && w.getLast? == some 110
      then some w else none
    | _ => none)

def integers (text : List Nat) : Option (List Nat) :=
  (bigTokens text).bind (List.mapM bigint)

@[simp] def bigLiteral {text : List Nat} {values : List Nat}
    (_ : integers text = some values) (i n : Nat) (_ : values[i]? = some n) : Int :=
  Int.ofNat n

theorem integer_source {text : List Nat} {values : List Nat}
    (checked : integers text = some values) (i n : Nat)
    (occurs : values[i]? = some n) :
    ∃ raw, (bigTokens text).bind (·[i]?) = some raw ∧
      bigint raw = some (bigLiteral checked i n occurs).toNat := by
  obtain ⟨rs, hr, hv⟩ := Option.bind_eq_some_iff.mp checked
  rw [hr]
  exact (mapM_at bigint hv i n).mp occurs

end Source
