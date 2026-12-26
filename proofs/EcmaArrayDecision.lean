import EcmaArrayQuery

/- A complete checker for equality contracts in the bounded read grammar.
   No array length or numeric key is enumerated by the positive proof.
   If the symbolic results disagree, one short array exposes a differing
   return value, or a bracket bounds failure on the first failing side. -/
namespace ECMA.Arrays
open Primitive

structure File where
  name : Ident
  array : Ident
  index : Option Ident
  postArray : Ident
  postIndex : Option Ident
  postResult : Ident
  body : Query
  spec : Query
  deriving DecidableEq

inductive Reason where
  | implementation | specification | mismatch
  deriving DecidableEq

structure Witness where
  values : List Int
  index : Int
  returned : Value
  reason : Reason

def Selection.reject (body spec : Selection) : Option Reason :=
  if body = .unsafeIndex then some .implementation
  else if spec = .unsafeIndex then some .specification
  else if body = spec then none else some .mismatch

def File.reject (f : File) (r : Region) : Option Reason :=
  (f.body.select r).reject (f.spec.select r)

def File.certified (f : File) : Bool :=
  (f.reject .empty).isNone && (f.reject .hit).isNone && (f.reject .miss).isNone

def Region.values : Region → List Int
  | .empty => []
  | _ => [0, 1, 2]

def Region.index : Region → Int
  | .empty => 0
  | .hit => 1
  | .miss => -2

def Region.number (r : Region) := JSNumber.fromBig r.index

def File.returned (f : File) (xs : List Int) (i : JSNumber) :=
  f.body.eval (xs.map Value.big) i

def File.expected (f : File) (xs : List Int) (i : JSNumber) :=
  f.spec.eval (xs.map Value.big) i

def File.exampleAt (f : File) (r : Region) : Option Witness :=
  (f.reject r).map fun reason =>
    ⟨r.values, r.index, f.returned r.values r.number, reason⟩

def File.witness (f : File) : Option Witness :=
  f.exampleAt .empty <|> f.exampleAt .hit <|> f.exampleAt .miss

def judge (body spec : Except Fault Value) (actual expected : Value) : Option Reason :=
  match body, spec with
  | .error _, _ => some .implementation
  | _, .error _ => some .specification
  | .ok _, .ok _ => if strict actual expected then none else some .mismatch

def File.failure (f : File) (xs : List Int) (i : JSNumber) : Option Reason :=
  judge (f.body.term xs i).execute (f.spec.term xs i).execute
    (f.returned xs i) (f.expected xs i)

def File.Meets (f : File) (xs : List Int) (i : JSNumber) : Prop :=
  (f.body.term xs i).execute = .ok (f.returned xs i) ∧
  (f.spec.term xs i).execute = .ok (f.expected xs i) ∧
  strict (f.returned xs i) (f.expected xs i) = true

def File.Correct (f : File) : Prop :=
  ∀ xs : List Int, xs.length < NativeArray.limit → ∀ i : JSNumber, i.Valid → f.Meets xs i

def File.Counterexample (f : File) (w : Witness) : Prop :=
  w.values.length < NativeArray.limit ∧ (JSNumber.fromBig w.index).Valid ∧
    f.returned w.values (.fromBig w.index) = w.returned ∧
    f.failure w.values (.fromBig w.index) = some w.reason


private theorem big_test (x : Option Int) :
    strict ((x.map Value.big).getD .undef) ((x.map Value.big).getD .undef) = true := by
  cases x <;> simp [strict]

private theorem ord_test (n : Int) :
    strict (.num (.ord n)) (.num (.ord n)) = true := by
  simp only [strict, JSNumber.eq, JSNumber.raw_ord, JSNum.eq_ord, beq_self_eq_true]

private theorem len_test (n : Nat) :
    strict (.num (.fromBig n)) (.num (.fromBig n)) = true := by
  rw [JSNumber.rounded_fromBig]
  exact ord_test _

theorem Selection.self (s : Selection) (xs : List Int) (i : JSNumber) :
    strict (s.value xs i) (s.value xs i) = true := by
  cases s with
  | unsafeIndex | absent => rfl
  | length => exact len_test _
  | item k => exact big_test _

theorem File.meets_iff {xs : List Int} (f : File) (limit : xs.length < NativeArray.limit)
    (i : JSNumber) : f.failure xs i = none ↔ f.Meets xs i := by
  obtain ⟨retBody, typedBody⟩ := f.body.model limit i
  obtain ⟨retSpec, typedSpec⟩ := f.spec.model limit i
  unfold failure Meets returned expected
  rw [typedBody, typedSpec, retBody, retSpec, Selection.check, Selection.check]
  split <;> split <;> simp [judge]

theorem File.sound {f : File} (proved : f.certified = true) : f.Correct := by
  have passing : ∀ r, f.reject r = none := by
    simp only [certified, Bool.and_eq_true, Option.isNone_iff_eq_none] at proved
    intro r
    cases r
    · exact proved.1.1
    · exact proved.1.2
    · exact proved.2
  intro xs limit i _
  have yes := passing (classify xs.length i)
  obtain ⟨retBody, typedBody⟩ := f.body.model limit i
  obtain ⟨retSpec, typedSpec⟩ := f.spec.model limit i
  unfold Meets returned expected
  rw [retBody, retSpec, typedBody, typedSpec]
  unfold reject Selection.reject at yes
  split at yes
  · contradiction
  rename_i safeBody
  split at yes
  · contradiction
  rename_i safeSpec
  split at yes
  · rename_i same
    exact ⟨ite_eq_right safeBody, ite_eq_right safeSpec, by rw [same]; exact Selection.self ..⟩
  · contradiction

-- An empty array has neither endpoint. Eliminate inaccessible selectors
-- when checking a separating observation on a canonical sample.
private def Selection.available (r : Region) (s : Selection) :=
  match r, s with
  | .empty, .item _ => Selection.absent
  | _, _ => s

private theorem Query.available (q : Query) (r : Region) :
    (q.select r).available r = q.select r := by
  induction q with
  | length | absent => cases r <;> rfl
  | index k | relative k => cases r <;> cases k <;> rfl
  | branch t x y hx hy => rw [select]; split <;> assumption

theorem Region.classifies (r : Region) :
    classify r.values.length r.number = r := by
  cases r with
  | empty => rfl
  | hit =>
    have good : Region.hit.number.inBounds 3 = true :=
      (JSNumber.bounds_iff _ _).mpr
        ⟨1, (JSNumber.position_iff _ _).mp (JSNumber.length_index 1 (by decide)), by decide⟩
    change classify 3 _ = _
    rw [classify, ite_eq_right (by decide), good, ite_eq_left rfl]
  | miss =>
    have bad : Region.miss.number.inBounds 3 = false := by
      rw [← Bool.not_eq_true, JSNumber.bounds_iff]
      have no : Region.miss.number.index? = none :=
        JSNumber.negative_index (by decide : (-2 : Int) < 0) (by decide)
      simp only [← JSNumber.position_iff, no, reduceCtorEq, false_and, exists_false, not_false_eq_true]
    change classify 3 _ = _
    rw [classify, ite_eq_right (by decide), bad, ite_eq_right (by decide)]

-- The hit uses +1, the miss uses -2. Both designate the middle element
-- via at, between two different endpoint values. A strict bracket read
-- of -2 still fails the bounds check.
private def Selection.image (r : Region) (n : JSNumber) : Selection → Value
  | .length => .num n
  | .absent | .unsafeIndex => .undef
  | .item k =>
    if r = .empty then .undef else
    match k with
    | .first => .big 0
    | .argument => .big 1
    | .last => .big 2

private theorem Selection.image_eq (r : Region) (s : Selection) :
    s.value r.values r.number = s.image r (.fromBig r.values.length) := by
  cases s with
  | length | absent | unsafeIndex => rfl
  | item k =>
    have numeric : (k.offset r.number).offset = .integer (match k with
        | .first => 0 | .last => -1 | .argument => r.index) := by
      cases k <;> cases r <;> exact JSNumber.offset_integer _ (JSNumber.fromBig_exact _ (by decide))
    rw [value, numeric]
    cases r <;> cases k <;> rfl

private theorem separate_values (r : Region) (a b : Selection) (n : JSNumber)
    (reflNum : strict (.num n) (.num n) = true) :
    judge (if a = .unsafeIndex then .error .bounds else .ok (a.image r n))
      (if b = .unsafeIndex then .error .bounds else .ok (b.image r n))
      (a.image r n) (b.image r n) = (a.available r).reject (b.available r) := by
  cases r <;> cases a <;> cases b
  all_goals try cases ‹Key›
  all_goals try cases ‹Key›
  all_goals try rfl
  all_goals
    change (if strict (.num n) (.num n) then none else some Reason.mismatch) = none
    rw [ite_eq_left reflNum]

private theorem separate (r : Region) (a b : Selection) :
    judge (a.check r.values r.number) (b.check r.values r.number)
        (a.value r.values r.number) (b.value r.values r.number) =
      (a.available r).reject (b.available r) := by
  rw [Selection.check, Selection.check, Selection.image_eq, Selection.image_eq]
  exact separate_values r a b _ (len_test _)

theorem File.distinguishes (f : File) (r : Region) :
    f.failure r.values r.number = f.reject r := by
  have length : r.values.length < NativeArray.limit := by cases r <;> decide
  obtain ⟨left, x⟩ := f.body.model length r.number
  obtain ⟨right, y⟩ := f.spec.model length r.number
  unfold failure returned expected
  rw [x, y, left, right, r.classifies, separate, Query.available, Query.available]
  rfl

theorem File.complete {f : File} (proof : f.Correct) : f.certified = true := by
  have all : ∀ r, f.reject r = none := by
    intro r
    have length : r.values.length < NativeArray.limit := by cases r <;> decide
    rw [← distinguishes, f.meets_iff length]
    exact proof _ length _ (JSNumber.valid_fromBig _)
  simp [certified, all]

theorem File.certified_iff (f : File) : f.certified = true ↔ f.Correct :=
  ⟨File.sound, File.complete⟩

private theorem File.example_sound {f : File} {r : Region} {w : Witness}
    (chosen : f.exampleAt r = some w) : f.Counterexample w := by
  obtain ⟨reason, failed, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have length : r.values.length < NativeArray.limit := by cases r <;> decide
  exact ⟨length, JSNumber.valid_fromBig _, rfl, (f.distinguishes r).trans failed⟩

theorem File.witness_sound {f : File} {w : Witness} (chosen : f.witness = some w) :
    f.Counterexample w := by
  unfold witness at chosen
  cases first : f.exampleAt .empty with
  | some u =>
    rw [first] at chosen
    exact example_sound (first.trans chosen)
  | none =>
    rw [first] at chosen
    cases second : f.exampleAt .hit with
    | some v =>
      rw [second] at chosen
      exact example_sound (second.trans chosen)
    | none =>
      rw [second] at chosen
      exact example_sound (r := .miss) chosen

theorem File.witness_iff (f : File) : f.witness = none ↔ f.Correct := by
  rw [← f.certified_iff]
  unfold witness exampleAt certified
  cases f.reject .empty <;> cases f.reject .hit <;> cases f.reject .miss <;> simp

theorem File.refuted {f : File} {w : Witness} (chosen : f.witness = some w) :
    ¬ f.Correct := by
  rw [← f.witness_iff, chosen]
  simp

theorem File.Counterexample.refutes {f : File} {w : Witness} (evidence : f.Counterexample w) :
    ¬ f.Correct := by
  intro proof
  have ok := (f.meets_iff evidence.1 _).mpr (proof _ evidence.1 _ evidence.2.1)
  rw [evidence.2.2.2] at ok
  contradiction

end ECMA.Arrays
