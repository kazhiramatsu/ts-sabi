import TextSearch

/- ECMAScript String.prototype.startsWith and endsWith use a clamped
   absolute position. For endsWith the position is exclusive. An omitted
   or undefined position selects 0 for startsWith and length for endsWith. -/
namespace JSText

def startsAt (x p : Units) (k : Offset) : Bool :=
  startsWith (x.drop (Offset.absolute x.length k)) p

def endsAt (x p : Units) (k : Offset) : Bool :=
  endsWith (x.take (Offset.absolute x.length k)) p

theorem startsAt_iff (x p : Units) (k : Offset) :
    startsAt x p k = true ↔ occursAt x p (Offset.absolute x.length k) := by
  rw [occurs_iff, and_iff_right (Offset.absolute_le ..), startsAt]

theorem endsAt_iff (x p : Units) (k : Offset) :
    endsAt x p k = true ↔ p.length ≤ Offset.absolute x.length k ∧
      occursAt x p (Offset.absolute x.length k - p.length) := by
  let stop := Offset.absolute x.length k
  have le : stop ≤ x.length := Offset.absolute_le ..
  change endsWith (x.take stop) p = true ↔ p.length ≤ stop ∧ occursAt x p (stop - p.length)
  rw [ends_iff]
  constructor
  · rintro ⟨left, h⟩
    have len := congrArg List.length h
    simp only [List.length_append, List.length_take, Nat.min_eq_left le] at len
    exact ⟨by omega, left, x.drop stop, by omega, by rw [h, List.take_append_drop]⟩
  · rintro ⟨bound, left, right, len, h⟩
    have width : stop = (left ++ p).length := by rw [List.length_append]; omega
    exact ⟨left, by rw [width, ← h, List.take_left]⟩

theorem startsAt_units (x p : Units) (k : Offset) :
    startsAt x p k = true ↔
      Offset.absolute x.length k + p.length ≤ x.length ∧
      ∀ j, j < p.length → x[Offset.absolute x.length k + j]? = p[j]? := by
  rw [startsAt_iff, occurs_units]

theorem endsAt_units (x p : Units) (k : Offset) :
    endsAt x p k = true ↔
      p.length ≤ Offset.absolute x.length k ∧
      ∀ j, j < p.length → x[Offset.absolute x.length k - p.length + j]? = p[j]? := by
  rw [endsAt_iff, occurs_units]
  have le := Offset.absolute_le x.length k
  exact and_congr_right fun _ => and_iff_right (by omega)

theorem startsAt_indexOf (x p : Units) (k : Offset) :
    startsAt x p k = true ↔ indexOf x p k = some (Offset.absolute x.length k) := by
  rw [indexOf_start, suffix_substring, startsAt]

theorem prefix_substring (x : Units) (k : Offset) :
    Offset.substring x (.integer 0) k = x.take (Offset.absolute x.length k) := by
  simp [Offset.substring]

@[simp] theorem startsAt_substring (x p : Units) (k : Offset) :
    startsAt x p k = startsWith (Offset.substring x k .above) p := by
  rw [suffix_substring, startsAt]

@[simp] theorem endsAt_substring (x p : Units) (k : Offset) :
    endsAt x p k = endsWith (Offset.substring x (.integer 0) k) p := by
  rw [prefix_substring, endsAt]

@[simp] theorem starts_empty (x : Units) : startsWith x [] = true :=
  (starts_iff ..).mpr ⟨x, rfl⟩

@[simp] theorem ends_empty (x : Units) : endsWith x [] = true :=
  (ends_iff ..).mpr ⟨x, List.append_nil _⟩

theorem boundary_empty (x : Units) (k : Offset) :
    startsAt x [] k = true ∧ endsAt x [] k = true := by simp

theorem boundary_default (x p : Units) :
    startsAt x p (.integer 0) = startsWith x p ∧ endsAt x p .above = endsWith x p := by simp

theorem boundary_negative (x p : Units) (z : Int) (h : z < 0) :
    startsAt x p (.integer z) = startsWith x p ∧ endsAt x p (.integer z) = p.isEmpty := by
  rw [startsAt, endsAt, (Offset.clamp_negative _ _ h).2]
  cases p <;> simp [endsWith]

theorem boundary_nan (x p : Units) :
    startsAt x p JSNumber.nan.offset = startsWith x p ∧
    endsAt x p JSNumber.nan.offset = p.isEmpty := by
  rw [startsAt, endsAt, JSNumber.offset_nan, Offset.absolute_zero]
  cases p <;> simp [endsWith]

theorem boundary_infinite (x p : Units) (neg : Bool) :
    let k := (JSNumber.ord (JSNum.signed neg Rounding.infinity)).offset
    startsAt x p k = (if neg then startsWith x p else p.isEmpty) ∧
    endsAt x p k = (if neg then p.isEmpty else endsWith x p) := by
  simp only [JSNumber.offset_infinite, startsAt, endsAt]
  cases neg <;> cases p <;> simp [Offset.absolute, startsWith, endsWith]

end JSText

namespace Term
open JSText

@[simp] def textStartsWith (input needle : Term Units) (start : Term Offset) : Term Bool :=
  arraySearch input needle start JSText.startsAt

@[simp] def textEndsWith (input needle : Term Units) (stop : Term Offset) : Term Bool :=
  arraySearch input needle stop JSText.endsAt

theorem textStartsWith_ok (input needle : Term Units) (start : Term Offset) (result : Bool) :
    (textStartsWith input needle start).execute = .ok result ↔
      ∃ x p k, input.execute = .ok x ∧ needle.execute = .ok p ∧ start.execute = .ok k ∧
        (result = true ↔ occursAt x p (Offset.absolute x.length k)) := by
  rw [textStartsWith, execute_arraySearch]
  cases input.execute <;> cases needle.execute <;> cases start.execute <;>
    simp [Except.bind, Except.map, ← startsAt_iff]
  exact eq_comm

theorem textEndsWith_ok (input needle : Term Units) (stop : Term Offset) (result : Bool) :
    (textEndsWith input needle stop).execute = .ok result ↔
      ∃ x p k, input.execute = .ok x ∧ needle.execute = .ok p ∧ stop.execute = .ok k ∧
        (result = true ↔ p.length ≤ Offset.absolute x.length k ∧
          occursAt x p (Offset.absolute x.length k - p.length)) := by
  rw [textEndsWith, execute_arraySearch]
  cases input.execute <;> cases needle.execute <;> cases stop.execute <;>
    simp [Except.bind, Except.map, ← endsAt_iff]
  exact eq_comm

end Term
