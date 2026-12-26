import EcmaOperators
import Division
import Truth

/- Connect the dynamic rules to independently stated properties of
   primitive values. No program, input bounds, or TS signature is fixed. -/
namespace ECMA
open Primitive Source.Scalar

theorem truthy_eq (v : Value) : truthy v = v.truthy := by
  cases v <;> try rfl
  rename_i n
  cases n <;> simp [truthy, bne]

theorem falsy_iff (v : Value) : truthy v = false ↔
    v = .null ∨ v = .undef ∨ v = .bool false ∨ v = .str [] ∨ v = .big 0 ∨
    v = .num .nan ∨ v = .num .negZero ∨ v = .num (.ord 0) := by
  rw [truthy_eq, Primitive.falsy_iff]

theorem short_left (op : Binary) (v : Value) : short op v = some true ↔
    (op = .andOp ∧ v.truthy = false) ∨ (op = .orOp ∧ v.truthy = true) ∨
    (op = .coalesce ∧ v ≠ .null ∧ v ≠ .undef) := by
  cases op <;> simp [short, truthy_eq]
  cases v <;> simp

theorem short_right (op : Binary) (v : Value) : short op v = some false ↔
    (op = .andOp ∧ v.truthy = true) ∨ (op = .orOp ∧ v.truthy = false) ∨
    (op = .coalesce ∧ (v = .null ∨ v = .undef)) := by
  cases op <;> simp [short, truthy_eq]
  cases v <;> simp

theorem short_eager (op : Binary) (v : Value) : short op v = none ↔
    op ≠ .andOp ∧ op ≠ .orOp ∧ op ≠ .coalesce := by
  cases op <;> simp [short]

theorem short_exclusive {op : Binary} {v : Value} {b : Bool}
    (h : short op v = some b) (w : Value) : binary op v w = none := by
  cases op <;> first | rfl | contradiction

-- The UTF-16 string computed at run time identifies the same primitive
-- as the predicate reader, including the "object" spelling for null.
theorem typeName_spec (v : Value) :
    Source.nameTag ((typeName v).map UInt16.toNat) = some (Primitive.typeOf v.tag) := by
  cases v <;> rfl

theorem strict_eq (v w : Value) : strict v w = v.same w := by
  cases v <;> cases w <;> rfl

theorem strict_iff (v w : Value) :
    binary .eq v w = some (.ok (.bool true)) ↔
      collapseZero v = collapseZero w ∧ v ≠ .num .nan := by
  change some (Except.ok (ε := Error) (Value.bool (strict v w))) = _ ↔ _
  rw [strict_eq, ← Primitive.same_iff]
  simp

theorem strict_bits (x y : Binary64) :
    binary .eq (.num x.value) (.num y.value) = some (.ok (.bool true)) ↔ x.Equal y := by
  rw [← Binary64.value_eq]
  simp only [binary, strict, Option.some.injEq, Except.ok.injEq, Value.bool.injEq]

theorem loose_nullish (v : Value) :
    binary .looseEq v .null = some (.ok (.bool v.nullish)) ∧
    binary .looseEq .null v = some (.ok (.bool v.nullish)) ∧
    binary .looseEq v .undef = some (.ok (.bool v.nullish)) ∧
    binary .looseEq .undef v = some (.ok (.bool v.nullish)) := by
  cases v <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem zero_divisor (x : Int) :
    binary .div (.big x) (.big 0) = some (.error .rangeError) ∧
    binary .rem (.big x) (.big 0) = some (.error .rangeError) := ⟨rfl, rfl⟩

-- The sign and magnitude constraints uniquely specify both results,
-- independently of the evaluator's use of Lean's tdiv and tmod.
theorem divide_iff (x y q r : Int) :
    (binary .div (.big x) (.big y) = some (.ok (.big q)) ∧
     binary .rem (.big x) (.big y) = some (.ok (.big r))) ↔
    BigDivision.Truncated x y q r := by
  by_cases h : y = 0
  · subst y
    rw [(zero_divisor x).1]
    simp [BigDivision.Truncated]
  simp only [binary, bigOp, ite_eq_right h, Option.some.injEq, Except.ok.injEq, Value.big.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact BigDivision.truncated x y h
  · exact BigDivision.unique (BigDivision.truncated x y h)

theorem mixed_arithmetic (x : Int) (y : JSNumber) (op : Binary)
    (arith : op ∈ [Binary.add, .sub, .mul, .div, .rem]) :
    binary op (.big x) (.num y) = some (.error .typeError) ∧
    binary op (.num y) (.big x) = some (.error .typeError) := by
  simp at arith
  rcases arith with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem concat_iff (x y z : JSText.Units) :
    binary .add (.str x) (.str y) = some (.ok (.str z)) ↔
    z = x ++ y ∧ JSText.Valid z := by
  simp only [binary, textOp]
  split <;> simp_all [eq_comm]

theorem text_lt_iff (x y : JSText.Units) :
    binary .lt (.str x) (.str y) = some (.ok (.bool true)) ↔ JSText.Before x y := by
  simp only [binary, textOp, Option.some.injEq, Except.ok.injEq, Value.bool.injEq,
    decide_eq_true_eq, JSText.lt_iff]

-- In particular, a successful operation cannot manufacture an invalid
-- binary64 rank or a string outside the ECMAScript value domain.
private def admissible : Option (Except Error Value) → Prop
  | some (.ok v) => v.Valid
  | _ => True

private theorem big_valid (op : Binary) (x y : Int) : admissible (bigOp op x y) := by
  cases op <;> simp only [bigOp] <;> first | trivial | split <;> trivial

private theorem number_valid (op : Binary) (x y : JSNumber) (h : x.Valid) :
    admissible (numberOp op x y) := by
  cases op <;> simp only [numberOp, admissible, Value.Valid, JSNumber.valid_add,
    JSNumber.valid_sub, JSNumber.valid_mul, JSNumber.valid_div, JSNumber.valid_rem _ _ h,
    JSNumber.bitAnd, JSNumber.bitOr, JSNumber.bitXor, JSNumber.shl, JSNumber.shr,
    JSNumber.ushr, JSNumber.signedWord, JSNumber.unsignedWord, JSNumber.valid_fromBig]

private theorem text_valid (op : Binary) (x y : JSText.Units) :
    admissible (textOp op x y) := by
  cases op <;> simp only [textOp] <;> try trivial
  split
  · exact (JSText.joined ..).mpr ‹_›
  · trivial

private theorem converted_valid {x : Value} {n : JSNumber} (hx : x.Valid)
    (h : number? x = some n) : n.Valid := by
  cases x
  case' bool b => cases b
  all_goals simp [number?] at h <;> subst n <;> first | exact hx | simp [Rounding.infinity]

private theorem numeric_valid (op : Binary) (x y : Value) (hx : x.Valid) :
    admissible (do numberOp op (← number? x) (← number? y)) := by
  change admissible ((number? x).bind fun a => (number? y).bind fun b => numberOp op a b)
  cases h : number? x <;> try trivial
  rw [Option.bind_some]
  cases number? y <;> try trivial
  rw [Option.bind_some]
  exact number_valid _ _ _ (converted_valid hx h)

theorem unary_valid {op : Unary} {x v : Value} (hx : x.Valid)
    (h : unary op x = some (.ok v)) : v.Valid := by
  cases op with
  | not =>
    simp [unary] at h
    subst v
    trivial
  | typeOf =>
    simp [unary] at h
    subst v
    cases x <;> simp [typeName, JSText.limit]
  | pos =>
    simp only [unary] at h
    split at h
    · cases h
    · cases h
    · obtain ⟨n, found, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact converted_valid hx found
  | numeric =>
    simp only [unary] at h
    split at h
    · cases h
      trivial
    · cases h
    · obtain ⟨n, found, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact converted_valid hx found
  | inc | dec =>
    simp only [unary] at h
    split at h
    · cases h
      trivial
    · cases h
    · obtain ⟨n, _, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      first | exact JSNumber.valid_add _ _ | exact JSNumber.valid_sub _ _
  | bitNot =>
    simp only [unary] at h
    split at h
    · cases h
      trivial
    · cases h
    · obtain ⟨n, _, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact JSNumber.valid_fromBig _
  | neg =>
    simp only [unary] at h
    split at h
    · cases h
      trivial
    · cases h
    · obtain ⟨n, found, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact (JSNumber.valid_neg _).mpr (converted_valid hx found)

theorem binary_valid {op : Binary} {x y v : Value} (hx : x.Valid)
    (h : binary op x y = some (.ok v)) : v.Valid := by
  suffices admissible (binary op x y) by rwa [h] at this
  unfold binary
  split <;> try trivial
  · cases loose x y <;> trivial
  · cases loose x y <;> trivial
  split
  · exact big_valid ..
  · exact text_valid ..
  all_goals first | trivial | exact numeric_valid _ _ _ hx | split <;> trivial

theorem unary_throw_iff (op : Unary) (x : Value) (e : Error) :
    unary op x = some (.error e) ↔
    (op = .neg ∨ op = .bitNot ∨ op = .pos ∨ op = .inc ∨ op = .dec ∨ op = .numeric) ∧
      ((∃ id, x = .sym id) ∨ (op = .pos ∧ ∃ n, x = .big n)) ∧ e = .typeError := by
  cases op <;> cases x <;> simp [unary] <;> exact eq_comm

-- With non-escaping locals, the final write of a postfix return cannot
-- affect its value or introduce an exception after a successful ToNumeric.
theorem postfix_value (x old : Value) (up : Bool)
    (h : unary .numeric x = some (.ok old)) :
    ∃ updated, unary (if up then .inc else .dec) x = some (.ok updated) ∧
      unary (if up then .inc else .dec) old = some (.ok updated) := by
  cases x
  case bool b =>
    cases b <;> cases up <;> simp [unary, number?] at h <;> subst old <;> exact ⟨_, rfl, rfl⟩
  all_goals cases up <;> simp [unary, number?] at h <;> subst old <;> exact ⟨_, rfl, rfl⟩

def RangeCase (op : Binary) (x y : Value) : Prop :=
  (∃ n, x = .big n) ∧ (((op = .div ∨ op = .rem) ∧ y = .big 0) ∨
    (op = .power ∧ ∃ m, y = .big m ∧ m < 0))

private theorem big_throw {op : Binary} {x y : Int} {e : Error}
    (h : bigOp op x y = some (.error e)) :
    e = .typeError ∨ (e = .rangeError ∧ RangeCase op (.big x) (.big y)) := by
  cases op <;> simp [bigOp] at h <;> try (split at h <;> cases h <;> simp [RangeCase, *])
  exact Or.inl h.symm

private theorem numeric_normal (op : Binary) (x y : Value) (e : Error) :
    (do numberOp op (← number? x) (← number? y)) ≠ some (.error e) := by
  change ((number? x).bind fun a => (number? y).bind fun b => numberOp op a b) ≠ _
  cases number? x <;> simp only [Option.bind_none, Option.bind_some] <;> try simp
  cases number? y <;> simp only [Option.bind_none, Option.bind_some] <;> try simp
  cases op <;> simp [numberOp]

-- Dynamic lookup can throw a ReferenceError, but applying an operator
-- to already evaluated primitive values cannot do so.
theorem binary_throw {op : Binary} {x y : Value} {e : Error}
    (h : binary op x y = some (.error e)) :
    e = .typeError ∨ (e = .rangeError ∧ RangeCase op x y) := by
  unfold binary at h
  split at h <;> try cases h
  · simp at h
  · simp at h
  split at h
  · exact big_throw h
  · cases op <;> simp [textOp] at h
  all_goals
    first
    | exact False.elim (numeric_normal _ _ _ _ h)
    | cases h <;> exact Or.inl rfl
    | split at h <;> cases h <;> exact Or.inl rfl

theorem range_iff (op : Binary) (x y : Value) :
    binary op x y = some (.error .rangeError) ↔
    RangeCase op x y := by
  constructor
  · intro h
    exact ((binary_throw h).resolve_left (by decide)).2
  · rintro ⟨⟨n, rfl⟩, ⟨(rfl | rfl), rfl⟩ | ⟨rfl, m, rfl, hm⟩⟩
    · rfl
    · rfl
    · simp [binary, bigOp, hm]

end ECMA
