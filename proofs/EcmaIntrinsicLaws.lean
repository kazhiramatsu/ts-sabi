import EcmaIntrinsics

/- A built-in call receives evaluated values. It cannot raise a reference
   error, even if it encounters an unsupported conversion. On admissible
   arguments every successful result is again a JS primitive. -/
namespace ECMA
open Primitive

variable {args : List Value} {op : Intrinsic} {v : Value}

private def clean : Option (Except Error Value) → Prop
  | some (.ok x) => x.Valid
  | _ => True

private theorem number_good (x : Value) (h : x.Valid) {n : JSNumber}
    (w : number? x = some n) : n.Valid := by
  cases x
  case' bool b => cases b
  all_goals simp [number?] at w <;> subst n <;> first | exact h | decide

private theorem number_call (a : Value) (valid : a.Valid)
    (f : JSNumber → JSNumber) (closed : ∀ n, n.Valid → (f n).Valid) :
    clean (Intrinsic.math f a) := by
  unfold Intrinsic.math
  split <;> try trivial
  cases h : number? a with
  | none => trivial
  | some n => exact closed n (number_good a valid h)

private theorem extremes_valid (high : Bool) (acc : Option JSNumber)
    (ha : ∀ n ∈ acc, n.Valid) (valid : ∀ v ∈ args, v.Valid) :
    clean (Intrinsic.extremes high acc args) := by
  induction args generalizing acc with
  | nil =>
    cases acc with
    | none => exact JSNumber.bound_valid high
    | some n => exact ha n rfl
  | cons x xs ih =>
    unfold Intrinsic.extremes
    split <;> try trivial
    rename_i acc _ _ _ _ _ _ eq
    cases eq
    cases conv : number? x with
    | none => trivial
    | some n =>
      have hn := number_good x (valid x List.mem_cons_self) conv
      simp only
      refine ih _ ?_ (fun y hy => valid y (List.mem_cons_of_mem x hy))
      cases acc with
      | none => exact fun _ h => Option.some.inj h ▸ hn
      | some a =>
        intro b eq
        cases Option.some.inj eq
        exact JSNumber.extreme_valid high _ _ (ha a rfl) hn

private theorem signum_valid (x : JSNumber) : x.signum.Valid := by
  cases x with
  | nan | negZero => decide
  | ord r => rw [JSNumber.signum_ord]; split <;> first | decide | split <;> decide

-- The only error raised by the string operations themselves is TypeError.
-- Value validity is conditional on admissible input. Error exclusion
-- holds even for arbitrary machine states outside that domain.
private def textSafe (admissible : Prop) : Intrinsic.TextAnswer → Prop
  | some (.ok x) => admissible → x.Valid
  | some (.error e) => e = .typeError
  | none => True

private theorem position_safe {p : Prop} (v : Value) (k : JSNumber → Intrinsic.TextAnswer)
    (ok : ∀ n, textSafe p (k n)) : textSafe p (Intrinsic.withPosition v k) := by
  unfold Intrinsic.withPosition
  split <;> try rfl
  cases number? v with
  | none => trivial
  | some n => exact ok n

private theorem end_safe {p : Prop} (v : Value) (k : Offset → Intrinsic.TextAnswer)
    (ok : ∀ n, textSafe p (k n)) : textSafe p (Intrinsic.withEnd v k) := by
  unfold Intrinsic.withEnd
  split
  · exact ok _
  · exact position_safe _ _ (fun _ => ok _)

private theorem conversion_safe {p : Prop} (v : Value)
    (k : JSText.Units → Intrinsic.TextAnswer)
    (ok : ∀ s, textSafe p (k s)) : textSafe p (Intrinsic.withText v k) := by
  unfold Intrinsic.withText
  split
  · rfl
  · cases Intrinsic.textUnits v with
    | none => trivial
    | some s => exact ok s

private theorem concat_safe (s : JSText.Units) (vs : List Value) :
    textSafe (JSText.Valid s) (Intrinsic.concatenate s vs) := by
  induction vs generalizing s with
  | nil => exact fun h => h
  | cons v vs ih =>
    rw [Intrinsic.concatenate]
    apply conversion_safe
    intro t
    split
    · rename_i limit
      have safe := ih (s ++ t)
      cases eq : Intrinsic.concatenate (s ++ t) vs <;> rw [eq] at safe
      case none => trivial
      case some result =>
        cases result with
        | error => exact safe
        | ok => exact fun _ => safe limit
    · trivial

private theorem body_safe (op : Intrinsic) (s : JSText.Units) (vs : List Value) :
    textSafe (JSText.Valid s) (Intrinsic.textBody op s vs) := by
  cases op <;> simp only [Intrinsic.textBody] <;> try trivial
  case concat => exact concat_safe s vs
  case charAt => exact position_safe _ _ (fun n _ => JSText.charAt_valid s n)
  case charCodeAt => exact position_safe _ _ (fun n _ => JSText.charCodeAt_valid s n)
  case textAt =>
    apply position_safe
    intro n _
    cases Offset.at? s n.offset <;> simp [JSText.limit]
  case codePointAt =>
    apply position_safe
    intro n _
    cases eq : JSText.codePointAt s n with
    | none => trivial
    | some x => exact JSText.codePointAt_valid eq
  case slice =>
    apply position_safe
    intro n
    apply end_safe
    intro k valid
    exact Nat.lt_of_le_of_lt (Offset.slice_sublist s n.offset k).length_le valid
  case substring =>
    apply position_safe
    intro n
    apply end_safe
    intro k valid
    change (Offset.substring s n.offset k).length < JSText.limit
    rw [Offset.substring_length]
    exact Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.lt_of_le_of_lt
      (Nat.max_le.mpr ⟨Offset.absolute_le .., Offset.absolute_le ..⟩) valid)
  case endsWith => exact conversion_safe _ _ (fun _ => end_safe _ _ (fun _ _ => trivial))
  all_goals
    apply conversion_safe
    intro t
    apply position_safe
    intro n _
    first | trivial | exact Locate.index_valid _

private theorem check_safe (args : List Value) :
    textSafe (∀ x ∈ args, x.Valid) (Intrinsic.checkReceiver args) := by
  cases args with
  | nil => trivial
  | cons x xs =>
    cases xs with
    | cons => cases x <;> trivial
    | nil => cases x <;> first | rfl | exact fun h => h _ List.mem_cons_self

private theorem index_safe (args : List Value) :
    textSafe (∀ x ∈ args, x.Valid) (Intrinsic.indexed args) := by
  unfold Intrinsic.indexed
  split <;> first | rfl | trivial | exact fun _ => trivial | intro; split <;> simp [JSText.limit]

private theorem call_safe (op : Intrinsic) (args : List Value) :
    textSafe (∀ x ∈ args, x.Valid) (Intrinsic.textCall op args) := by
  cases args with
  | nil => trivial
  | cons x xs =>
    cases x <;> try rfl
    rename_i s
    have safe := body_safe op s xs
    rw [Intrinsic.textCall]
    cases eq : Intrinsic.textBody op s xs <;> rw [eq] at safe
    case none => trivial
    case some result =>
      cases result with
      | error => exact safe
      | ok => exact fun h => safe (h _ List.mem_cons_self)

private theorem text_clean {p : Prop} {a : Intrinsic.TextAnswer}
    (h : textSafe p a) (valid : p) : clean a := by
  cases a with
  | none => trivial
  | some c => cases c <;> first | trivial | exact h valid

private theorem text_normal {p : Prop} {a : Intrinsic.TextAnswer}
    (h : textSafe p a) (e : Error) (ne : Error.typeError ≠ e) : a ≠ some (.error e) := by
  intro eq
  rw [eq] at h
  exact ne (Eq.symm h)

private theorem good (op : Intrinsic) (valid : ∀ x ∈ args, x.Valid) :
    clean (native op args) := by
  have head : (args.headD .undef).Valid := by
    cases args with
    | nil => trivial
    | cons x xs => exact valid x List.mem_cons_self
  cases op <;> simp only [native] <;> try trivial
  case abs => exact number_call _ head _ (fun _ => (JSNumber.valid_absolute _).mpr)
  case sign => exact number_call _ head _ (fun _ _ => signum_valid _)
  case max | min => exact extremes_valid _ _ (by simp) valid
  case number =>
    cases args with
    | nil => exact (by decide : (JSNumber.ord 0).Valid)
    | cons a as =>
      cases a with
      | big => exact JSNumber.valid_fromBig _
      | num => exact head
      | bool b => cases b <;> simp [number?, clean, Rounding.infinity]
      | _ => simp [number?, clean, Rounding.infinity]
  case bigInt =>
    unfold Intrinsic.convertBig
    split <;> first | trivial | split <;> trivial
  case length =>
    unfold Intrinsic.stringLength
    split <;> first | trivial | exact JSNumber.valid_fromBig _
  case sequence =>
    cases h : args.getLast? with
    | none => trivial
    | some x => exact valid _ (List.mem_of_getLast? h)
  case textIndex => exact text_clean (index_safe args) valid
  case textReceiver => exact text_clean (check_safe args) valid
  all_goals first
    | exact text_clean (call_safe _ args) valid
    | exact number_call _ head _ (fun _ => (JSNumber.integral_valid _ _).mpr)

theorem native_valid (valid : ∀ x ∈ args, x.Valid) (h : native op args = some (.ok v)) :
    v.Valid := by
  have ok := good op valid
  rwa [h] at ok

private theorem math_normal (e : Error) (ne : Error.typeError ≠ e)
    (f : JSNumber → JSNumber) (a : Value) :
    Intrinsic.math f a ≠ some (.error e) := by
  unfold Intrinsic.math
  split <;> simp [ne]

private theorem extremes_normal (e : Error) (ne : Error.typeError ≠ e)
    (high : Bool) (acc : Option JSNumber) (xs : List Value) :
    Intrinsic.extremes high acc xs ≠ some (.error e) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    cases x
    case' bool b => cases b
    all_goals simp [number?, ih, ne]

private theorem sequence_normal (args : List Value) (e : Error) :
    args.getLast?.map Except.ok ≠ some (.error e) := by
  cases args.getLast? <;> simp

theorem native_no_reference (op : Intrinsic) (args : List Value) :
    native op args ≠ some (.error .referenceError) := by
  cases op <;> simp only [native] <;> first
    | exact sequence_normal args _
    | exact text_normal (index_safe args) _ (by decide)
    | exact text_normal (check_safe args) _ (by decide)
    | exact text_normal (call_safe _ args) _ (by decide)
    | exact math_normal _ (by decide) _ _
    | exact extremes_normal _ (by decide) _ _ _
    | simp only [ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true]
  all_goals
    first
    | unfold Intrinsic.convertNumber; split <;> simp
    | unfold Intrinsic.convertBig; split <;> simp <;> split <;> simp
    | unfold Intrinsic.stringLength; split <;> simp

theorem native_range_iff (op : Intrinsic) (args : List Value) :
    native op args = some (.error .rangeError) ↔
      op = .bigInt ∧ ∃ x, args.headD .undef = .num x ∧ x.isInteger = false := by
  cases op <;> simp only [native, reduceCtorEq, false_and, iff_false,
    Option.some.injEq, true_and]
  all_goals first
    | exact sequence_normal args _
    | exact text_normal (index_safe args) _ (by decide)
    | exact text_normal (check_safe args) _ (by decide)
    | exact text_normal (call_safe _ args) _ (by decide)
    | exact math_normal .rangeError (by decide) _ _
    | exact extremes_normal .rangeError (by decide) _ _ _
    | unfold Intrinsic.convertNumber; split <;> simp
    | unfold Intrinsic.stringLength; split <;> simp
    | cases args.headD .undef <;> simp <;> split <;> simp [*]

theorem object_is (x y : Value) :
    native .objectIs [x, y] = some (.ok (.bool true)) ↔ x = y := by
  have eq : Intrinsic.same x y = x.identical y := by cases x <;> cases y <;> rfl
  rw [← identical_iff]
  simp only [native, List.headD_cons, List.tail_cons, eq, Option.some.injEq, Except.ok.injEq,
    Value.bool.injEq]

theorem boolean_iff (x : Value) :
    native .boolean [x] = some (.ok (.bool true)) ↔ x.truthy = true := by
  simp [truthy_eq]

theorem native_nan_iff (x : Value) :
    native .isNaN [x] = some (.ok (.bool true)) ↔ x = .num .nan := by
  cases x <;> try simp
  rename_i n
  cases n <;> simp

theorem native_finite_iff (x : Value) :
    native .isFinite [x] = some (.ok (.bool true)) ↔
      ∃ n, x = .num n ∧ n.isFinite = true := by
  cases x <;> simp

theorem native_integer_iff (x : Value) :
    native .isInteger [x] = some (.ok (.bool true)) ↔
      ∃ n z, x = .num n ∧ n.ExactInteger z := by
  cases x <;> simp only [native, List.headD_cons, Intrinsic.test, Option.some.injEq,
    Except.ok.injEq, Value.bool.injEq, Value.num.injEq, reduceCtorEq, false_and,
    exists_false]
  rename_i n
  constructor
  · exact fun h => ⟨n, n.asInt, rfl, JSNumber.integer_exact n h⟩
  · rintro ⟨_, _, rfl, exactValue⟩; exact JSNumber.exact_integer exactValue

theorem native_safe_iff (x : Value) :
    native .isSafeInteger [x] = some (.ok (.bool true)) ↔
      ∃ n z, x = .num n ∧ n.ExactInteger z ∧ z.natAbs < 2 ^ 53 := by
  cases x <;> simp [-JSNumber.safe_bounds, JSNumber.safe_spec]

theorem convert_number_iff (n : Int) (x : JSNumber) :
    native .number [.big n] = some (.ok (.num x)) ↔
      ∃ m : Nat, Rounding.Nearest (n.natAbs * JSNum.scale) 1 m ∧
        x = .ord (JSNum.signed (decide (n < 0)) m) := by
  rw [← JSNumber.fromBig_spec]
  simp

theorem convert_big_iff (x : JSNumber) (z : Int) :
    native .bigInt [.num x] = some (.ok (.big z)) ↔ x.ExactInteger z := by
  rw [← JSNumber.toBig_spec]
  cases h : x.isInteger <;> simp [JSNumber.toBig?, h]

theorem convert_range_iff (x : JSNumber) :
    native .bigInt [.num x] = some (.error .rangeError) ↔ x.isInteger = false := by
  cases h : x.isInteger <;> simp [h]

theorem native_roundtrip {n : Int} (bound : n.natAbs ≤ 2 ^ 53) :
    ∃ x, native .number [.big n] = some (.ok (.num x)) ∧
      native .bigInt [.num x] = some (.ok (.big n)) :=
  ⟨JSNumber.fromBig n, rfl, (convert_big_iff ..).mpr (JSNumber.fromBig_exact _ bound)⟩

-- The return value counts code units, including unpaired surrogates.
theorem native_length (s : JSText.Units) (valid : JSText.Valid s) :
    ∃ n, native .length [.str s] = some (.ok (.num n)) ∧
      native .bigInt [.num n] = some (.ok (.big s.length)) := by
  exact ⟨.fromBig s.length, rfl, (convert_big_iff ..).mpr
    ((JSNumber.toBig_spec ..).mp (JSText.length_exact _ valid))⟩

def rounding : Integral.Mode → Intrinsic
  | .floor => .floor
  | .ceil => .ceil
  | .trunc => .trunc
  | .nearest => .round

theorem native_rounding (m : Integral.Mode) (x : JSNumber) :
    native (rounding m) [.num x] = some (.ok (.num (x.toIntegral m))) := by
  cases m <;> rfl

theorem native_rounding_iff (m : Integral.Mode) {x : JSNumber} {r : Int}
    (hr : x.raw = .ord r) (finite : r.natAbs < Rounding.infinity) (z : Int) :
    (∃ n, native (rounding m) [.num x] = some (.ok (.num n)) ∧
      native .bigInt [.num n] = some (.ok (.big z))) ↔
        Integral.Within m (JSNum.unscale r) (z * JSNum.scale) JSNum.scale := by
  rw [← JSNumber.integral_iff m hr finite z, native_rounding]
  simp only [Option.some.injEq, Except.ok.injEq, Value.num.injEq, exists_eq_left',
    convert_big_iff, JSNumber.toBig_spec]

theorem native_rounding_zero (m : Integral.Mode) (x y : JSNumber)
    (call : native (rounding m) [.num x] = some (.ok (.num y))) :
    y.isNegZero = (y.eq (.ord 0) && x.negative) := by
  rw [native_rounding] at call
  cases call
  exact JSNumber.integral_zero _ _

theorem native_abs (x : JSNumber) :
    native .abs [.num x] = some (.ok (.num (JSNumber.extreme true x x.neg))) := by
  rw [← JSNumber.abs_spec]; rfl

theorem native_sign (x : JSNumber) :
    native .sign [.num x] = some (.ok (.num
      (if x.lt (.ord 0) then .ord (-0x3ff0000000000000)
       else if (JSNumber.ord 0).lt x then .ord 0x3ff0000000000000 else x))) := by
  rw [← JSNumber.signum_spec]; rfl

-- A separate reading of the two-pass specification. First perform all
-- conversions, in order, then choose the extremum among the converted
-- numbers. A preceding NaN does not bypass a later TypeError.
def collectNumbers : List Value → Option (Except Error (List JSNumber))
  | [] => some (.ok [])
  | .sym _ :: _ | .big _ :: _ => some (.error .typeError)
  | v :: vs => do
    let n ← number? v
    let rest ← collectNumbers vs
    return rest.map (n :: ·)

def chooseExtreme (high : Bool) : Option JSNumber → List JSNumber → JSNumber
  | some x, xs => xs.foldl (JSNumber.extreme high) x
  | none, [] => JSNumber.bound high
  | none, x :: xs => xs.foldl (JSNumber.extreme high) x

private theorem extremes_collect (high : Bool) (acc : Option JSNumber) (vs : List Value) :
    Intrinsic.extremes high acc vs =
      (collectNumbers vs).map (Except.map fun xs => Value.num (chooseExtreme high acc xs)) := by
  induction vs generalizing acc with
  | nil => cases acc <;> rfl
  | cons x xs ih =>
    cases x
    case' bool b => cases b
    all_goals
      simp only [Intrinsic.extremes, collectNumbers, number?, ih]
      try rfl
    all_goals
      cases collectNumbers xs with
      | none => rfl
      | some converted => cases converted <;> cases acc <;> rfl

theorem native_extreme (high : Bool) (vs : List Value) :
    native (if high then .max else .min) vs =
      (collectNumbers vs).map (Except.map fun xs => Value.num (chooseExtreme high none xs)) := by
  rw [← extremes_collect]
  cases high <;> rfl

theorem collect_numeric (xs : List JSNumber) :
    collectNumbers (xs.map Value.num) = some (.ok xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, collectNumbers, number?, ih]; rfl

theorem native_numeric_extreme (high : Bool) (xs : List JSNumber) :
    native (if high then .max else .min) (xs.map Value.num) =
      some (.ok (.num (chooseExtreme high none xs))) := by
  rw [native_extreme, collect_numeric]; rfl

private theorem fold_nan (high : Bool) (x : JSNumber) (xs : List JSNumber) :
    (xs.foldl (JSNumber.extreme high) x).isNaN = (x.isNaN || xs.any JSNumber.isNaN) := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih => simp only [List.foldl_cons, List.any_cons, ih, JSNumber.extreme_nan, Bool.or_assoc]

theorem native_extreme_nan (high : Bool) (xs : List JSNumber) :
    native (if high then .max else .min) (xs.map Value.num) = some (.ok (.num .nan)) ↔
    JSNumber.nan ∈ xs := by
  rw [native_numeric_extreme]
  simp only [Option.some.injEq, Except.ok.injEq, Value.num.injEq, ← JSNumber.nan_iff]
  cases xs with
  | nil => cases high <;> simp [chooseExtreme, JSNumber.bound]
  | cons x xs =>
    rw [chooseExtreme, fold_nan, Bool.or_eq_true, JSNumber.nan_iff, List.any_eq_true]
    simp only [JSNumber.nan_iff, exists_eq_right, List.mem_cons, eq_comm (a := x)]

private theorem fold_choice (high : Bool) (x : JSNumber) (xs : List JSNumber)
    (ok : ∀ n ∈ x :: xs, n.isNaN = false) :
    let z := xs.foldl (JSNumber.extreme high) x
    z ∈ x :: xs ∧ ∀ n ∈ x :: xs, z.priority high ≤ n.priority high := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    let w := JSNumber.extreme high x y
    have hx := ok x (by simp)
    have hy := ok y (by simp)
    have hw : w = x ∨ w = y := JSNumber.extreme_choice high hx hy
    have inside : ∀ n ∈ w :: ys, n ∈ x :: y :: ys := by
      intro n hit
      rcases List.mem_cons.mp hit with rfl | mem
      · exact List.mem_cons.mpr (hw.imp_right fun he => List.mem_cons.mpr (.inl he))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
    obtain ⟨mem, best⟩ := ih w (fun n hn => ok n (inside n hn))
    refine ⟨inside _ mem, ?_⟩
    intro n hn
    have leading := best w List.mem_cons_self
    rw [show w.priority high = min (x.priority high) (y.priority high) from
      JSNumber.priority_extreme high hx hy] at leading
    simp only [List.mem_cons] at hn
    rcases hn with rfl | rfl | tail
    · exact Int.le_trans leading (Int.min_le_left _ _)
    · exact Int.le_trans leading (Int.min_le_right _ _)
    · exact best n (List.mem_cons_of_mem _ tail)

-- Preferred compares the mathematical values, with -0 before +0 in a
-- minimum and +0 before -0 in a maximum.
theorem native_extreme_choice (high : Bool) (x : JSNumber) (xs : List JSNumber)
    (ok : ∀ n ∈ x :: xs, n.isNaN = false) :
    ∃ z ∈ x :: xs, native (if high then .max else .min) ((x :: xs).map Value.num) =
      some (.ok (.num z)) ∧ ∀ n ∈ x :: xs, JSNumber.Preferred high z n := by
  obtain ⟨mem, best⟩ := fold_choice high x xs ok
  exact ⟨_, mem, native_numeric_extreme high (x :: xs),
    fun n hn => (JSNumber.priority_iff high (ok _ mem) (ok n hn)).mp (best n hn)⟩

end ECMA
