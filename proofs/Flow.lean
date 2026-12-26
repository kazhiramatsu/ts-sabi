import Truth

/- A condition describes what a branch can reveal about one local value.
   An observation of anything else is unknown, permitting either branch.
   Each refinement suggested by the frontend is checked against these
   rules, and each use also checks the actual runtime tag. -/
namespace Flow
open Primitive

inductive Condition where
  | unknown
  | lit (b : Bool)
  | test (g : Guard)
  | null
  | undef
  | truth
  | guard (t : Ty)
  | negate (c : Condition)
  | both (l r : Condition)
  | either (l r : Condition)

def may (a : Atom) (answer : Bool) : Condition → Bool
  | .unknown => true
  | .lit b => b == answer
  | .test g => decide (typeOf a = g) == answer
  | .null => (a == .null) == answer
  | .undef => (a == .undef) == answer
  | .truth => canTest a answer
  | .guard t => (members t).contains a == answer
  | .negate c => may a (!answer) c
  | .both l r =>
    if answer then may a true l && may a true r else may a false l || may a false r
  | .either l r =>
    if answer then may a true l || may a true r else may a false l && may a false r

theorem test_may (v : Value) (g : Guard) :
    may v.tag (decide (typeOf v.tag = g)) (.test g) = true := by simp [may]

theorem null_may (v : Value) : may v.tag (v.same .null) .null = true := by
  cases v <;> rfl

theorem undef_may (v : Value) : may v.tag (v.same .undef) .undef = true := by
  cases v <;> rfl

theorem missing_value (t : NullTest) (v : Value) :
    eval v.tag (.missing t) =
    match t with
    | .null => v.same .null
    | .undef => v.same .undef
    | .either => v.nullish := by
  cases t <;> cases v <;> rfl

theorem either_may (v : Value) : may v.tag v.nullish (.either .null .undef) = true := by
  cases v <;> rfl

-- For predicates built entirely from observable tags, the refinement
-- loses no information in either branch.
def ofExpr : Expr → Condition
  | .lit b => .lit b
  | .test g => .test g
  | .missing .null => .null
  | .missing .undef => .undef
  | .missing .either => .either .null .undef
  | .neg e => .negate (ofExpr e)
  | .both l r => .both (ofExpr l) (ofExpr r)
  | .either l r => .either (ofExpr l) (ofExpr r)

theorem ofExpr_iff (e : Expr) (a : Atom) (b : Bool) :
    may a b (ofExpr e) = true ↔ eval a e = b := by
  induction e generalizing b with
  | test g => simp [ofExpr, may, eval]
  | lit c => simp [ofExpr, may, eval]
  | missing t => cases t <;> cases a <;> cases b <;> decide
  | neg e ih => cases b <;> simp [ofExpr, may, eval, ih]
  | both l r hl hr | either l r hl hr =>
    cases b <;> simp [ofExpr, may, eval, hl, hr] <;> grind

theorem truth_may (v : Value) : may v.tag v.truthy .truth = true :=
  Primitive.truth_may v

theorem guard_may (p : Predicate) (valid : ValidGuard p) (v : Value)
    (h : accepts p.domain v.tag) :
    may v.tag (eval v.tag p.body) (.guard p.target) = true := by
  rw [may, beq_iff_eq, Bool.eq_iff_iff, List.contains_iff_mem, members_spec]
  exact (valid v h).symm

variable {a : Atom} {x y : Bool} {l r : Condition}

theorem not_may (h : may a x l = true) : may a (!x) (.negate l) = true := by
  simp [may, h]

theorem and_may (left : may a x l = true) (right : x = true → may a y r = true) :
    may a (x && y) (.both l r) = true := by
  cases x <;> cases y <;> simp_all [may]

theorem or_may (left : may a x l = true) (right : x = false → may a y r = true) :
    may a (x || y) (.either l r) = true := by
  cases x <;> cases y <;> simp_all [may]

def covers (input output : List Atom) (c : Condition) (b : Bool) : Bool :=
  input.all fun a => !(may a b c) || output.contains a

theorem covers_iff (input output : List Atom) (c : Condition) (b : Bool) :
    covers input output c b = true ↔ ∀ a ∈ input, may a b c = true → a ∈ output := by
  simp [covers] <;> grind

@[simp] def restrict (input output : List Atom) (c : Condition) (b : Bool)
    (_ : covers input output c b = true) (t : Term Value) : Term Value :=
  Term.restrictValue output t

theorem retains {input output : List Atom} {c : Condition} {b : Bool}
    (hc : covers input output c b = true) (t : Term Value) (v : Value)
    (hv : t.eval = some v) (inDomain : v.tag ∈ input) (branch : may v.tag b c = true) :
    (restrict input output c b hc t).eval = some v :=
  (Term.allowed_iff ..).mpr ⟨hv, (covers_iff ..).mp hc _ inDomain branch⟩

theorem projections (v : Value) :
    (v.tag = .str ↔ ∃ x, (Term.asText v).eval = some x ∧ v = .str x) ∧
    (v.tag = .big ↔ ∃ x, (Term.asBig v).eval = some x ∧ v = .big x) ∧
    (v.tag = .bool ↔ ∃ x, (Term.asBool v).eval = some x ∧ v = .bool x) ∧
    (v.tag = .num ↔ ∃ x, (Term.asNumber v).eval = some x ∧ v = .num x) := by
  cases v <;> simp

end Flow
