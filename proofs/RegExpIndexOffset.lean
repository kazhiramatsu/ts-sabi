import RegExpIndexOrder
import RegExpSurrogate

namespace ECMA.RegExp.Index
open JSText

/- Offsets are always measured in UTF-16 units. A starting offset in the
   middle of a surrogate pair maps to its containing input character in u
   mode (ECMA-262 §22.2.7.2 RegExpBuiltinExec). -/
def width (c : Nat) : Nat := if c < 0x10000 then 1 else 2

def units : Codes → Nat
  | [] => 0
  | c :: cs => width c + units cs

theorem units_append (xs ys : Codes) : units (xs ++ ys) = units xs + units ys := by
  induction xs <;> simp [units, *, Nat.add_assoc]

theorem unit_width (u : UInt16) : width u.toNat = 1 := ite_eq_left u.toNat_lt

theorem decode_width (unicode : Bool) (xs : Units) : units (decode unicode xs) = xs.length := by
  match xs with
  | [] => rfl
  | [u] => simp [decode, units, unit_width]
  | u :: v :: tail =>
      rw [decode]
      split
      · rename_i paired
        obtain ⟨a, low⟩ := (Bool.and_eq_true ..).mp paired
        have high := ((Bool.and_eq_true ..).mp a).2
        have pairWidth : width (combine u.toNat v.toNat) = 2 :=
          ite_eq_right (Nat.not_lt.mpr (combine_covers _ _ high low).1)
        rw [units, pairWidth, decode_width unicode tail, List.length_cons, List.length_cons]
        omega
      · rw [units, unit_width, decode_width unicode (v :: tail)]
        simp only [List.length_cons]
        omega
termination_by structural xs

def locate (m : Bool) (i : Nat) (start : Context) : Codes → Option Pos
  | [] => if i = 0 then some ⟨start, []⟩ else none
  | u :: tail =>
      if i < width u then some ⟨start, u :: tail⟩
      else locate m (i - width u) (mark m u) tail

def containsOffset (i : Nat) : Codes → Prop
  | [] => i = 0
  | u :: _ => i < width u

def AtOffset (m : Bool) (i : Nat) (a : Context) (xs : Codes) (pos : Pos) : Prop :=
  ∃ head, xs = head ++ pos.tail ∧ pos.start = cursor m a head ∧
    units head ≤ i ∧ containsOffset (i - units head) pos.tail

theorem locate_none (m : Bool) (i : Nat) (a : Context) (xs : Codes) :
    locate m i a xs = none ↔ units xs < i := by
  induction xs generalizing i a with
  | nil => simp [locate, units]; omega
  | cons u xs ih =>
      rw [locate, units]
      split
      · simp; omega
      · rw [ih]; omega

theorem located (m : Bool) (i : Nat) (a : Context) (xs : Codes) (pos : Pos)
    (found : locate m i a xs = some pos) : AtOffset m i a xs pos := by
  induction xs generalizing i a with
  | nil =>
      rw [locate] at found
      split at found
      · rename_i eq
        cases found
        exact ⟨[], rfl, rfl, Nat.zero_le _, eq⟩
      · contradiction
  | cons u xs ih =>
      rw [locate] at found
      split at found
      · rename_i lt
        cases found
        exact ⟨[], rfl, rfl, Nat.zero_le _, lt⟩
      · rename_i ge
        obtain ⟨head, rfl, cursorPos, le, inPos⟩ := ih _ _ found
        refine ⟨u :: head, rfl, cursorPos, ?_, ?_⟩
        · rw [units]; omega
        · rw [units, ← Nat.sub_sub]
          exact inPos

theorem locate_start (m : Bool) (a : Context) (xs : Codes) :
    locate m 0 a xs = some ⟨a,xs⟩ := by
  cases xs with
  | nil => rfl
  | cons u xs =>
      have lt : 0 < width u := by unfold width; split <;> decide
      rw [locate, ite_eq_left lt]

theorem Matches.width_le {m : Bool} {p : Pattern} {s t : Pos}
    (run : Matches m p s t) : units t.tail ≤ units s.tail := by
  obtain ⟨head, eq, _⟩ := Run.suffix run
  rw [eq, units_append]
  omega

end ECMA.RegExp.Index
