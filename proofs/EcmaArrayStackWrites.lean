import EcmaArrayStack

namespace ECMA.Arrays.Sparse.Stack
open Primitive

-- A pure description of all completed property writes. The cursor
-- continues to increase even after the uint32 array length stops.
def stored (s : State) (next : Nat) : List Value → State
  | [] => s
  | x :: rest => stored (s.put (.nat next) { value := x }) (next + 1) rest

variable {s : State} {i n : Nat} {items : List Value} {v : Value}

theorem stored_ok (ok : Ordinary s) (i : Nat) (items : List Value) :
    Ordinary (stored s i items) := by
  induction items generalizing s i with
  | nil => exact ok
  | cons x rest ih => exact ih (ok.put _ _) _

theorem writes_stored (ok : Ordinary s) (i : Nat) (items : List Value) :
    writeItems s i items = done (stored s i items) := by
  induction items generalizing s i with
  | nil => rfl
  | cons x rest ih =>
    rw [writeItems, ok.write]
    exact ih (ok.put _ _) _

theorem stored_length (cursor : s.length = min i maxLength) (items : List Value) :
    (stored s i items).length = min (i + items.length) maxLength := by
  induction items generalizing s i with
  | nil => exact cursor
  | cons x rest ih =>
    rw [stored, List.length_cons, ih]
    · omega
    · simp only [State.put, Key.bound]
      split <;> omega

def outside (start stop : Nat) : Key → Prop
  | .nat j => j < start ∨ stop ≤ j
  | .other _ => True

theorem stored_outside {k : Key} (apart : outside i (i + items.length) k) :
    (stored s i items).slots k = s.slots k := by
  induction items generalizing s i with
  | nil => rfl
  | cons x rest ih =>
    have ne : k ≠ .nat i := by
      intro eq
      subst k
      simp [outside] at apart
      omega
    rw [stored, ih]
    · simp [State.put, State.replace, ne]
    · cases k <;> simp only [outside, List.length_cons] at * <;> first | trivial | omega

theorem stored_inside (s : State) (i : Nat) (found : items[n]? = some v) :
    (stored s i items).slots (.nat (i+n)) = some { value := v } := by
  induction items generalizing s i n with
  | nil => simp at found
  | cons x rest ih =>
    rw [stored]
    cases n with
    | zero =>
      rw [stored_outside (by simp [outside])]
      simp at found
      simp [State.put, State.replace, found]
    | succ n =>
      rw [show i + (n+1) = i + 1 + n by omega]
      exact ih _ _ (by simpa using found)

theorem cut_current (valid : Valid s) : s.cut s.length false = s := by
  have slots : (fun k => if k.bound ≤ s.length then s.slots k else none) = s.slots := by
    funext k
    split
    · rfl
    · exact (valid.absent (by omega)).symm
  simp [State.cut, slots]

theorem current_length (ok : Ordinary s) : s.assignLength (.fromBig s.length) = done s := by
  have small := ok.toValid.length
  rw [ok.length_write ⟨s.length, Nat.lt_succ_of_le small⟩ (natural_length _ small),
    cut_current ok.toValid]

theorem push_success (ok : Ordinary s) (room : s.length + items.length ≤ maxLength) :
    push s items = ⟨stored s s.length items, .ok (.num (.fromBig (s.length + items.length : Nat)))⟩ := by
  have safe : ¬safeLength < s.length + items.length := by unfold safeLength; unfold maxLength at room; omega
  have length := stored_length (s := s) (Nat.min_eq_left ok.toValid.length).symm items
  rw [Nat.min_eq_left room] at length
  have assign := current_length (stored_ok ok s.length items)
  rw [length] at assign
  simp only [push, ite_eq_right safe, writes_stored ok, Completion.bind, done, assign]
  rfl

theorem overflow_length (writable : s.writable = true) (large : maxLength < n)
    (exact : n ≤ safeLength) : s.assignLength (.fromBig n) = failed s .rangeError := by
  apply invalid_length _ _ writable
  rintro ⟨m, pos, small⟩
  rw [← JSNumber.position_iff, JSNumber.length_index n (by unfold safeLength at exact; omega),
    Option.some.injEq] at pos
  omega

theorem push_overflow (ok : Ordinary s) (large : maxLength < s.length + items.length)
    (safe : s.length + items.length ≤ safeLength) :
    push s items = ⟨stored s s.length items, .error .rangeError⟩ := by
  have fail := overflow_length (stored_ok ok s.length items).writable large safe
  simp only [push, ite_eq_right (Nat.not_lt_of_ge safe), writes_stored ok, Completion.bind,
    done, fail]
  rfl

theorem push_effect (ok : Ordinary s) (safe : s.length + items.length ≤ safeLength) :
    (push s items).state = stored s s.length items := by
  by_cases room : s.length + items.length ≤ maxLength
  · rw [push_success ok room]
  · rw [push_overflow ok (Nat.lt_of_not_ge room) safe]

theorem push_length (ok : Ordinary s) (safe : s.length + items.length ≤ safeLength) :
    (push s items).state.length = min (s.length + items.length) maxLength := by
  rw [push_effect ok safe]
  exact stored_length (Nat.min_eq_left ok.toValid.length).symm _

theorem push_writes (ok : Ordinary s) (safe : s.length + items.length ≤ safeLength)
    (found : items[n]? = some v) :
    (push s items).state.get (.nat (s.length + n)) = v ∧
      (push s items).state.has (.nat (s.length + n)) = true := by
  rw [push_effect ok safe, State.get, State.has, stored_inside _ _ found]
  exact ⟨rfl,rfl⟩

end ECMA.Arrays.Sparse.Stack
