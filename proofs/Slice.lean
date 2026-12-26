import Relative

namespace Offset

-- slice uses offsets from either end. substring clamps both arguments
-- directly to the string bounds before ordering them.
def clamp (n : Nat) : Offset → Nat
  | .below => 0
  | .above => n
  | .integer z => min n (relative n z).toNat

def absolute (n : Nat) : Offset → Nat
  | .below => 0
  | .above => n
  | .integer z => min n z.toNat

theorem clamp_le (n : Nat) (k : Offset) : clamp n k ≤ n := by
  cases k <;> simp [clamp] <;> omega

theorem absolute_le (n : Nat) (k : Offset) : absolute n k ≤ n := by
  cases k <;> simp [absolute] <;> omega

theorem clamp_nonnegative (n : Nat) (z : Int) (h : 0 ≤ z) :
    clamp n (.integer z) = absolute n (.integer z) := by
  simp [clamp, absolute, relative, Int.not_lt.mpr h]

theorem clamp_negative (n : Nat) (z : Int) (h : z < 0) :
    clamp n (.integer z) = n - z.natAbs ∧ absolute n (.integer z) = 0 := by
  simp [clamp, absolute, relative, h]; omega

@[simp] theorem clamp_zero (n : Nat) : clamp n (.integer 0) = 0 := by
  simp [clamp, relative]

@[simp] theorem clamp_above (n : Nat) : clamp n .above = n := rfl

@[simp] theorem clamp_prev (n : Nat) : clamp n (.integer (-1)) = n - 1 :=
  (clamp_negative n _ (by decide : (-1 : Int) < 0)).1

variable {α : Type}

def slice (xs : List α) (a b : Offset) : List α :=
  (xs.take (clamp xs.length b)).drop (clamp xs.length a)

def substring (xs : List UInt16) (a b : Offset) : List UInt16 :=
  let x := absolute xs.length a
  let y := absolute xs.length b
  (xs.take (max x y)).drop (min x y)

@[simp] theorem slice_length (xs : List α) (a b : Offset) :
    (slice xs a b).length = clamp xs.length b - clamp xs.length a := by
  simp [slice, Nat.min_eq_left (clamp_le ..)]

theorem slice_sublist (xs : List α) (a b : Offset) :
    (slice xs a b).Sublist xs :=
  (List.drop_sublist ..).trans (List.take_sublist ..)

theorem slice_index (xs : List α) (a b : Offset) (j : Nat) :
    (slice xs a b)[j]? =
    if j < clamp xs.length b - clamp xs.length a then xs[clamp xs.length a + j]? else none := by
  simp only [slice, List.getElem?_drop, List.getElem?_take]
  split <;> split <;> first | rfl | omega

end Offset

namespace Offset

@[simp] theorem reassemble {α : Type} (xs : List α) (k : Offset) :
    slice xs (.integer 0) k ++ slice xs k .above = xs := by
  simp [slice]

end Offset

namespace Offset
variable {α : Type}

@[simp] theorem whole (xs : List α) : slice xs (.integer 0) .above = xs := by simp [slice]

@[simp] theorem slice_same (xs : List α) (k : Offset) : slice xs k k = [] := by
  apply List.eq_nil_of_length_eq_zero; simp

@[simp] theorem rotate_length (xs : List α) (k : Offset) :
    (slice xs k .above ++ slice xs (.integer 0) k).length = xs.length := by
  rw [List.length_append, Nat.add_comm, ← List.length_append, reassemble]

theorem rotate_members (xs : List α) (k : Offset) (v : α) :
    v ∈ slice xs k .above ++ slice xs (.integer 0) k ↔ v ∈ xs := by
  rw [List.mem_append, or_comm, ← List.mem_append, reassemble]

@[simp] theorem substring_length (xs : List UInt16) (a b : Offset) :
    (substring xs a b).length =
      max (absolute xs.length a) (absolute xs.length b) -
      min (absolute xs.length a) (absolute xs.length b) := by
  have le := Nat.max_le.mpr ⟨absolute_le xs.length a, absolute_le xs.length b⟩
  simp [substring, Nat.min_eq_left le]

theorem substring_comm (xs : List UInt16) (a b : Offset) :
    substring xs a b = substring xs b a := by
  simp only [substring, Nat.max_comm, Nat.min_comm]

@[simp] theorem substring_eq (xs : List UInt16) (a b : Offset) :
    (substring xs a b == substring xs b a) = true := by
  rw [substring_comm]
  simp

theorem substring_index (xs : List UInt16) (a b : Offset) (j : Nat) :
    (substring xs a b)[j]? = if j < (substring xs a b).length then
      xs[min (absolute xs.length a) (absolute xs.length b) + j]? else none := by
  rw [substring_length]
  simp only [substring, List.getElem?_drop, List.getElem?_take]
  split <;> split <;> first | rfl | omega

theorem substring_slice (xs : List UInt16) (i j : Int) (hi : 0 ≤ i) (hj : i ≤ j) :
    substring xs (.integer i) (.integer j) = slice xs (.integer i) (.integer j) := by
  have order : absolute xs.length (.integer i) ≤ absolute xs.length (.integer j) := by
    simp [absolute]; omega
  unfold substring slice
  rw [clamp_nonnegative _ _ hi, clamp_nonnegative _ _ (Int.le_trans hi hj)]
  simp [Nat.min_eq_left order, Nat.max_eq_right order]

end Offset

grind_pattern Offset.clamp_le => Offset.clamp n k
grind_pattern Offset.absolute_le => Offset.absolute n k
