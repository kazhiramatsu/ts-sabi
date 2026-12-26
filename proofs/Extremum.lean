import NumericClosure

namespace JSNumber

-- Ordinary number comparisons do not observe the sign of zero.
-- For minimum and maximum -0 precedes +0 in an otherwise equal pair.
def Ordered (x y : JSNumber) : Prop :=
  x.le y = true ∧ (x.eq y = true → y.isNegZero = true → x.isNegZero = true)

def priority (high : Bool) (x : JSNumber) : Int :=
  let k := match x with
    | .nan => 0
    | .negZero => -1
    | .ord r => 2 * r
  if high then -k else k

def extreme (high : Bool) (x y : JSNumber) : JSNumber :=
  if x.isNaN || y.isNaN then nan
  else if priority high x ≤ priority high y then x else y

def Preferred (high : Bool) (x y : JSNumber) : Prop :=
  if high then Ordered y x else Ordered x y

def Extreme (high : Bool) (x y z : JSNumber) : Prop :=
  if x.isNaN || y.isNaN then z = nan
  else (z = x ∨ z = y) ∧ Preferred high z x ∧ Preferred high z y

variable {x y : JSNumber}

theorem priority_iff (high : Bool) (hx : x.isNaN = false) (hy : y.isNaN = false) :
    priority high x ≤ priority high y ↔ Preferred high x y := by
  cases high <;> cases x <;> cases y <;> simp_all [priority, Preferred, Ordered] <;> omega

theorem priority_injective (high : Bool) (hx : x.isNaN = false) (hy : y.isNaN = false)
    (h : priority high x = priority high y) : x = y := by
  cases high <;> cases x <;> cases y <;> simp_all [priority] <;> omega

theorem extreme_spec (high : Bool) (x y z : JSNumber) :
    extreme high x y = z ↔ Extreme high x y z := by
  unfold extreme Extreme
  split
  · exact eq_comm
  next h =>
    obtain ⟨hx, hy⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
    have hxy := priority_iff high hx hy
    have hyx := priority_iff high hy hx
    have hxx := priority_iff high hx hx
    have hyy := priority_iff high hy hy
    have eq := priority_injective high hx hy
    grind

@[simp] theorem extreme_nan (high : Bool) (x y : JSNumber) :
    (extreme high x y).isNaN = (x.isNaN || y.isNaN) := by
  unfold extreme; split
  next h => rw [h]; rfl
  next h =>
    obtain ⟨hx, hy⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
    split <;> simp only [hx, hy, Bool.or_false]

theorem extreme_choice (high : Bool) (hx : x.isNaN = false) (hy : y.isNaN = false) :
    extreme high x y = x ∨ extreme high x y = y := by
  unfold extreme
  rw [hx, hy]; simp only [Bool.or_false, Bool.false_eq_true, ite_false]
  split <;> simp

@[simp] theorem extreme_valid (high : Bool) (x y : JSNumber) (hx : x.Valid) (hy : y.Valid) :
    (extreme high x y).Valid := by
  unfold extreme
  split
  · simp
  · split <;> assumption

@[simp] theorem extreme_self (high : Bool) (x : JSNumber) : extreme high x x = x := by
  cases x <;> simp [extreme]

theorem extreme_comm (high : Bool) (x y : JSNumber) :
    extreme high x y = extreme high y x := by
  rw [extreme_spec]
  have h := (extreme_spec high y x _).mp rfl
  rw [Extreme, Bool.or_comm] at h
  unfold Extreme
  split at h <;> grind

@[simp] theorem extreme_swap (high : Bool) (x y : JSNumber) :
    (extreme high x y).same (extreme high y x) = true := by
  rw [extreme_comm high, same_self]

end JSNumber

namespace JSNumber

theorem zero_pair :
    extreme false (.ord 0) negZero = negZero ∧ extreme true (.ord 0) negZero = .ord 0 ∧
    extreme false negZero (.ord 0) = negZero ∧ extreme true negZero (.ord 0) = .ord 0 := by
  decide +kernel

@[simp] theorem nan_extreme (high : Bool) (x : JSNumber) : extreme high nan x = nan := by
  simp [extreme]
@[simp] theorem extreme_with_nan (high : Bool) (x : JSNumber) : extreme high x nan = nan := by
  rw [extreme_comm, nan_extreme]

end JSNumber

namespace JSNumber

theorem priority_extreme (high : Bool) {x y : JSNumber}
    (hx : x.isNaN = false) (hy : y.isNaN = false) :
    priority high (extreme high x y) = min (priority high x) (priority high y) := by
  unfold extreme
  rw [hx, hy]
  simp only [Bool.or_false, Bool.false_eq_true, ite_false]
  split
  next h => exact (Int.min_eq_left h).symm
  next h => symm; apply Int.min_eq_right; omega

theorem nan_iff (x : JSNumber) : x.isNaN = true ↔ x = nan := by cases x <;> simp

theorem extreme_assoc (high : Bool) (x y z : JSNumber) :
    extreme high (extreme high x y) z = extreme high x (extreme high y z) := by
  cases hx : x.isNaN with
  | true => simp [(nan_iff ..).mp hx]
  | false =>
    cases hy : y.isNaN with
    | true => simp [(nan_iff ..).mp hy]
    | false =>
      cases hz : z.isNaN with
      | true => simp [(nan_iff ..).mp hz]
      | false =>
        have xy : (extreme high x y).isNaN = false := by rw [extreme_nan, hx, hy]; rfl
        have yz : (extreme high y z).isNaN = false := by rw [extreme_nan, hy, hz]; rfl
        apply priority_injective high
        · rw [extreme_nan, xy, hz]; rfl
        · rw [extreme_nan, hx, yz]; rfl
        · rw [priority_extreme _ xy hz, priority_extreme _ hx yz,
            priority_extreme _ hx hy, priority_extreme _ hy hz, Int.min_assoc]

def absolute : JSNumber → JSNumber
  | .nan => .nan
  | .negZero => .ord 0
  | .ord r => .ord r.natAbs

theorem abs_spec (x : JSNumber) : absolute x = extreme true x x.neg := by
  cases x with
  | nan | negZero => rfl
  | ord r =>
    by_cases hz : r = 0
    · subst r; rfl
    · simp [absolute, extreme, neg, withSign, hz, priority]
      split <;> simp <;> omega

@[simp] theorem absolute_neg (x : JSNumber) : absolute x.neg = absolute x := by
  rw [abs_spec, neg_twice, extreme_comm, ← abs_spec]

@[simp] theorem absolute_twice (x : JSNumber) : absolute (absolute x) = absolute x := by
  cases x <;> simp [absolute]

@[simp] theorem valid_absolute (x : JSNumber) : (absolute x).Valid ↔ x.Valid := by
  cases x <;> simp [absolute]

@[simp] theorem absolute_ord (r : Int) : absolute (.ord r) = .ord r.natAbs := rfl
@[simp] theorem absolute_nan : absolute nan = nan := rfl
@[simp] theorem absolute_negZero : absolute negZero = .ord 0 := rfl

theorem abs_units (r : Int) :
    JSNum.unscale (r.natAbs : Int) = (JSNum.unscale r).natAbs := by
  simp only [JSNum.unscale, JSNum.signed_abs, Int.natAbs_natCast]
  simp [JSNum.signed]; omega

end JSNumber

namespace JSNumber

def bound (high : Bool) :=
  if high then ord (-(Rounding.infinity : Int)) else ord Rounding.infinity

@[simp] theorem bound_valid (high : Bool) : (bound high).Valid := by
  cases high <;> simp [bound]

@[simp] theorem extreme_bound (high : Bool) (x : JSNumber) (hx : x.Valid) :
    extreme high (bound high) x = x := by
  cases high <;> cases x <;> simp_all [extreme, priority, bound, Rounding.infinity] <;> omega

theorem extreme_fold (high : Bool) (xs : List JSNumber) (a b : JSNumber) :
    xs.foldl (extreme high) (extreme high a b) =
      extreme high a (xs.foldl (extreme high) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [extreme_assoc, ih]

theorem extreme_chunks (high : Bool) (xs ys : List JSNumber) (a : JSNumber)
    (ha : a.Valid) (hx : ∀ x ∈ xs, x.Valid) :
    (xs ++ ys).foldl (extreme high) a =
    extreme high (xs.foldl (extreme high) a) (ys.foldl (extreme high) (bound high)) := by
  have valid : (xs.foldl (extreme high) a).Valid := by
    induction xs generalizing a with
    | nil => exact ha
    | cons x xs ih =>
      exact ih _ (extreme_valid high _ _ ha (hx _ (by simp))) (by simp_all)
  rw [List.foldl_append, ← extreme_fold, extreme_comm high _ (bound high),
    extreme_bound _ _ valid]

def signum : JSNumber → JSNumber
  | .nan => .nan
  | .negZero => .negZero
  | .ord r =>
    if r < 0 then .ord (-0x3ff0000000000000)
    else if r = 0 then .ord 0 else .ord 0x3ff0000000000000

theorem signum_spec (x : JSNumber) :
    signum x = (if x.lt (.ord 0) then .ord (-0x3ff0000000000000)
      else if (JSNumber.ord 0).lt x then .ord 0x3ff0000000000000 else x) := by
  cases x <;> simp [signum] <;> grind

@[simp] theorem signum_twice (x : JSNumber) : signum (signum x) = signum x := by
  rw [signum_spec x]
  cases x <;> simp <;> grind [signum]

end JSNumber

namespace JSNumber

@[simp] theorem max_neg (x : JSNumber) : extreme true x x.neg = absolute x :=
  (abs_spec x).symm

@[simp] theorem signum_ord (r : Int) : signum (.ord r) =
    (if r < 0 then .ord (-0x3ff0000000000000)
     else if r = 0 then .ord 0 else .ord 0x3ff0000000000000) := rfl

@[simp] theorem signum_nan : signum nan = nan := rfl
@[simp] theorem signum_negZero : signum negZero = negZero := rfl

@[simp] theorem extreme_neg_zero (high : Bool) :
    extreme high (.ord 0) negZero = (if high then .ord 0 else negZero) := by
  cases high <;> rfl

@[simp] theorem extreme_zero_neg (high : Bool) :
    extreme high negZero (.ord 0) = (if high then .ord 0 else negZero) := by
  rw [extreme_comm, extreme_neg_zero]

end JSNumber

attribute [simp] JSNumber.extreme_assoc JSNumber.bound

@[simp] theorem JSNumber.extreme_duplicate (high : Bool) (x y : JSNumber) :
    extreme high x (extreme high x y) = extreme high x y := by
  rw [← extreme_assoc, extreme_self]
