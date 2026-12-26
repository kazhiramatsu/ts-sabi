import Std

/- Only unary minus, strict equality and ordering observe numbers. Collapse
   signed zeros and NaN payloads. For non-NaNs the unsigned magnitude bits
   are ordered, including subnormals and infinity. Negating the rank for the
   negative half gives the comparison order. Quantifying over every integer
   rank overapproximates the ranks of binary64 values. -/
inductive JSNum where
  | nan
  | ord (rank : Int)
  deriving Inhabited

namespace JSNum

def decode (negative : Bool) (magnitude : Nat) : JSNum :=
  if magnitude > 0x7ff0000000000000 then nan
  else ord (if negative then -(magnitude : Int) else magnitude)

@[simp] def neg : JSNum → JSNum
  | nan => nan
  | ord x => ord (-x)

def eq : JSNum → JSNum → Bool
  | ord x, ord y => x == y
  | _, _ => false

@[simp, grind =] theorem eq_ord (x y : Int) : eq (ord x) (ord y) = (x == y) := rfl
@[simp, grind =] theorem eq_nan (x : JSNum) : eq x nan = false := by cases x <;> rfl
@[simp, grind =] theorem nan_eq (x : JSNum) : eq nan x = false := by cases x <;> rfl

@[simp] theorem eq_ite_left (p : Prop) [Decidable p] (x y z : JSNum) :
    eq (if p then x else y) z = (if p then eq x z else eq y z) := by split <;> rfl

@[simp] theorem eq_ite_right (p : Prop) [Decidable p] (x y z : JSNum) :
    eq x (if p then y else z) = (if p then eq x y else eq x z) := by split <;> rfl

@[simp] def lt : JSNum → JSNum → Bool
  | ord x, ord y => decide (x < y)
  | _, _ => false

def le : JSNum → JSNum → Bool
  | ord x, ord y => decide (x ≤ y)
  | _, _ => false

@[simp, grind =] theorem le_ord (x y : Int) : le (ord x) (ord y) = decide (x ≤ y) := rfl
@[simp] theorem le_nan (x : JSNum) : le x nan = false := by cases x <;> rfl
@[simp] theorem nan_le (x : JSNum) : le nan x = false := by cases x <;> rfl

theorem flip_sign (sign : Bool) (magnitude : Nat) :
    neg (decode sign magnitude) = decode (!sign) magnitude := by
  unfold decode
  cases sign <;> split <;> simp

theorem self_eq (x : JSNum) : eq x x = true ↔ x ≠ nan := by
  cases x <;> simp

theorem zero_sign : decode true 0 = decode false 0 := by rfl

end JSNum
