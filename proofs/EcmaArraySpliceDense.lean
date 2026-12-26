import EcmaArraySpliceValidity

namespace ECMA.Arrays.Sparse.Splice
open Primitive Dense

def densePlan (start remove : Nat) (ys : List Int) : Plan := ⟨start,remove,ys.map Value.big⟩

def edited (xs : List Int) (start remove : Nat) (ys : List Int) :=
  xs.take start ++ ys ++ xs.drop (start+remove)

def deleted (xs : List Int) (start remove : Nat) := (xs.drop start).take remove

variable {xs ys : List Int} {a d : Nat}

theorem present_copy (xs : List Int) (i : Nat) :
    present (copy xs) i = xs[i]?.map Value.big := by
  simp only [present, copy, State.dense, List.getElem?_map]
  cases xs[i]? <;> rfl

theorem edited_length (xs ys : List Int) (a d : Nat) :
    (edited xs a d ys).length = min a xs.length + ys.length + (xs.length - (a+d)) := by
  simp [edited, Nat.add_assoc]

theorem dense_length (ys : List Int) (fit : a+d ≤ xs.length) :
    (densePlan a d ys).size (copy xs).length = (edited xs a d ys).length := by
  rw [edited_length, Plan.size, densePlan, copy_length]
  simp only [List.length_map]
  omega

theorem dense_selected (ys : List Int) (fit : a+d ≤ xs.length) (i : Nat) :
    selected (copy xs) (densePlan a d ys) i = (edited xs a d ys)[i]?.map Value.big := by
  have len : (xs.take a).length = a := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have first : (xs.take a ++ ys).length = a + ys.length := by rw [List.length_append, len]
  simp only [selected, densePlan, edited, List.length_map]
  split
  next front =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt front, present_copy]
  next later =>
    split
    next middle =>
      rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), len, List.getElem?_map]
    next back =>
      rw [List.getElem?_append_right (by omega), first, List.getElem?_drop, present_copy]
      rw [show i - ys.length + d = a + d + (i - (a + ys.length)) by omega]

theorem dense_removed (valid : xs.length < NativeArray.limit) (fit : a+d ≤ xs.length) (ys : List Int) :
    removed (copy xs) (densePlan a d ys) = copy (deleted xs a d) := by
  have length : (deleted xs a d).length = d := by
    rw [deleted, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have room : (deleted xs a d).length < NativeArray.limit := by rw [length]; omega
  have bound : d ≤ maxLength := Nat.le_of_lt_succ (length ▸ room)
  apply ordinary_ext (fresh_ordinary bound _) (copy_ordinary room)
  · rw [copy_length, length]; rfl
  · intro k zero
    exact (clean_fresh bound _ k zero).trans (clean_copy room k zero).symm
  · intro i inside
    rw [copy_length, length] at inside
    rw [fresh_read inside _, present_copy, present_copy, deleted,
      List.getElem?_take_of_lt inside, List.getElem?_drop]
    rfl

theorem dense_arrays (fit : a+d ≤ xs.length) (room : (edited xs a d ys).length < NativeArray.limit) :
    updated (copy xs) (densePlan a d ys) = copy (edited xs a d ys) ∧
    copied (copy xs) (densePlan a d ys) = copy (edited xs a d ys) := by
  let p := densePlan a d ys
  have length := dense_length ys fit
  have small : p.size (copy xs).length ≤ maxLength := length ▸ Nat.le_of_lt_succ room
  have read (i : Nat) (inside : i < (copy (edited xs a d ys)).length) :
      i < p.size (copy xs).length := by rw [copy_length, ← length] at inside; exact inside
  constructor
  · apply ordinary_ext (fresh_ordinary small _) (copy_ordinary room)
    · exact length.trans (copy_length _).symm
    · intro k zero
      exact (clean_fresh small _ k zero).trans (clean_copy room k zero).symm
    · intro i inside
      rw [fresh_read (read i inside) _, dense_selected _ fit, present_copy]
  · apply ordinary_ext (fresh_ordinary small _) (copy_ordinary room)
    · exact length.trans (copy_length _).symm
    · intro k zero
      exact (clean_fresh small _ k zero).trans (clean_copy room k zero).symm
    · intro i inside
      rw [fresh_read (read i inside) _, dense_selected _ fit, present_copy]
      rw [copy_length] at inside
      rw [List.getElem?_eq_getElem inside]
      rfl

theorem dense_result (valid : xs.length < NativeArray.limit)
    (fit : a+d ≤ xs.length) (room : (edited xs a d ys).length < NativeArray.limit) :
    splicePlan (copy xs) (densePlan a d ys) =
      ⟨copy (edited xs a d ys), .ok (copy (deleted xs a d))⟩ ∧
    toSplicedPlan (copy xs) (densePlan a d ys) = ⟨copy xs, .ok (copy (edited xs a d ys))⟩ := by
  have small : (densePlan a d ys).size (copy xs).length ≤ maxLength := by
    rw [dense_length ys fit]
    exact Nat.le_of_lt_succ room
  have fits : (densePlan a d ys).fits (copy xs).length := by rw [copy_length]; exact fit
  obtain ⟨moved,fresh⟩ := dense_arrays fit room
  rw [success_exact (copy_ordinary valid) (clean_copy valid) fits small, copy_success _ _ small,
    dense_removed valid fit, moved, fresh]
  exact ⟨rfl,rfl⟩

end ECMA.Arrays.Sparse.Splice
