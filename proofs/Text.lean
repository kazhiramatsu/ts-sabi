import Position

/- A string is a sequence of unsigned 16-bit units. No step decodes Unicode
   scalar values, normalizes text, or uses a locale-dependent collation. -/
namespace JSText
open List
abbrev Units := List UInt16

-- A proper prefix comes first. Otherwise the first unequal code units,
-- after a common prefix, determine the order.
def Before (x y : Units) : Prop :=
  (∃ a rest, y = x ++ a :: rest) ∨
  (∃ p a b left right, x = p ++ a :: left ∧ y = p ++ b :: right ∧
    UInt16.toNat a < UInt16.toNat b)

@[simp] theorem cancel_lt (p x y : Units) : p ++ x < p ++ y ↔ x < y := by
  induction p with
  | nil => simp
  | cons c p ih =>
    simp only [cons_append, ← lex_lt] at *
    constructor
    · intro h
      cases h with
      | rel h => exact (Nat.lt_irrefl _ (UInt16.lt_iff_toNat_lt.mp h)).elim
      | cons h => exact ih.mp h
    · intro h
      exact .cons (ih.mpr h)

@[simp] theorem cancel_le (p x y : Units) : p ++ x ≤ p ++ y ↔ x ≤ y := by
  simp [Std.le_iff_lt_or_eq]

theorem lt_iff (x y : Units) : x < y ↔ Before x y := by
  constructor
  · intro h
    rw [← List.lex_lt] at h
    induction h with
    | nil => exact Or.inl ⟨_, _, rfl⟩
    | @rel a l b r hab =>
      exact Or.inr ⟨[], a, b, l, r, rfl, rfl, UInt16.lt_iff_toNat_lt.mp hab⟩
    | @cons c l r _ ih =>
      rcases ih with ⟨a, rest, he⟩ | ⟨p, a, b, left, right, e₁, e₂, lt⟩
      · exact Or.inl ⟨a, rest, by rw [he]; rfl⟩
      · exact Or.inr ⟨c :: p, a, b, left, right, by rw [e₁]; rfl, by rw [e₂]; rfl, lt⟩
  · rintro (⟨a, rest, rfl⟩ | ⟨p, a, b, left, right, rfl, rfl, lt⟩)
    · simpa using (cancel_lt x [] (a :: rest)).mpr (nil_lt_cons a rest)
    · exact (cancel_lt ..).mpr (lex_lt.mp (.rel (UInt16.lt_iff_toNat_lt.mpr lt)))

theorem le_iff (x y : Units) : x ≤ y ↔ Before x y ∨ x = y := by
  rw [Std.le_iff_lt_or_eq, lt_iff]

def startsWith (x p : Units) := p.isPrefixOf x
def endsWith (x p : Units) := p.isSuffixOf x
def includes (x p : Units) := decide (p <:+: x)

theorem starts_iff (x p : Units) : startsWith x p = true ↔ ∃ r, p ++ r = x :=
  isPrefixOf_iff_prefix

theorem ends_iff (x p : Units) : endsWith x p = true ↔ ∃ l, l ++ p = x :=
  isSuffixOf_iff_suffix

theorem includes_iff (x p : Units) : includes x p = true ↔ ∃ l r, l ++ p ++ r = x :=
  decide_eq_true_iff

theorem includes_cons (c : UInt16) (x p : Units) :
    includes (c :: x) p = (startsWith (c :: x) p || includes x p) := by
  apply Bool.eq_iff_iff.mpr
  simp [includes, startsWith, infix_cons_iff, isPrefixOf_iff_prefix]

@[simp] theorem starts_append (x y : Units) : startsWith (x ++ y) x = true :=
  (starts_iff ..).mpr ⟨y, rfl⟩

@[simp] theorem ends_append (x y : Units) : endsWith (x ++ y) y = true :=
  (ends_iff ..).mpr ⟨x, rfl⟩

@[simp] theorem ends_nested (x y z : Units) : endsWith (x ++ (y ++ z)) z = true :=
  (ends_iff ..).mpr ⟨x ++ y, append_assoc ..⟩

@[simp] theorem includes_append (x y z : Units) : includes (x ++ (y ++ z)) y = true :=
  (includes_iff ..).mpr ⟨x, z, append_assoc ..⟩

@[simp] theorem starts_self (x : Units) : startsWith x x = true :=
  (starts_iff ..).mpr ⟨[], append_nil _⟩

@[simp] theorem ends_self (x : Units) : endsWith x x = true :=
  (ends_iff ..).mpr ⟨[], rfl⟩

@[simp] theorem includes_self (x : Units) : includes x x = true :=
  (includes_iff ..).mpr ⟨[], [], by simp⟩

@[grind →] theorem starts_includes {x p : Units} (h : startsWith x p = true) :
    includes x p = true := decide_eq_true (isPrefixOf_iff_prefix.mp h).isInfix

@[grind →] theorem ends_includes {x p : Units} (h : endsWith x p = true) :
    includes x p = true := decide_eq_true (isSuffixOf_iff_suffix.mp h).isInfix

@[grind →] theorem included_length {x p : Units} (h : includes x p = true) :
    p.length ≤ x.length := (of_decide_eq_true h : p <:+: x).length_le

theorem includes_trans {x y z : Units} (h : includes x y = true)
    (k : includes y z = true) : includes x z = true :=
  decide_eq_true ((of_decide_eq_true k : z <:+: y).trans (of_decide_eq_true h))

@[simp] def unit (c : UInt16) : Units := [c]

theorem index_iff (x : Units) (i : JSNumber) (result : Units) :
    (Term.unary (Term.byNumber (Term.ret x) (Term.ret i)) unit).eval = some result ↔
      ∃ k c, i.Position k ∧ x[k]? = some c ∧ result = [c] := by
  change (i.index?.bind (fun k => x[k]?)).map unit = some result ↔ _
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, ← JSNumber.position_iff, unit]
  grind

end JSText

@[simp] theorem JSText.map_index_unit (xs : Units) (i : Nat) :
    xs[i]?.map unit = if i < xs.length then some [xs[i]?.getD default] else none := by
  by_cases hi : i < xs.length <;> simp [hi, unit]
