import EcmaArrayDense

/- ECMA-262 (2025) §§23.1.3.22 and 23.1.3.23. The receiver is an
   actual Array with ordinary numeric data properties, no indexed
   prototype properties and unmodified built-ins. Arguments have already
   been evaluated. Pop deletes before the final write to length. Push
   writes all numeric properties before setting length, including keys
   beyond the largest array index. Abrupt completion retains the heap. -/
namespace ECMA.Arrays.Sparse.Stack
open Primitive

structure Outcome where
  state : State
  result : Except Error Value

def complete (out : Completion) (value : Value) : Outcome :=
  ⟨out.state, match out.error with | some e => .error e | none => .ok value⟩

abbrev safeLength : Nat := 9007199254740991

def writeItems (s : State) (next : Nat) : List Value → Completion
  | [] => done s
  | x :: rest => (s.write (.nat next) x).bind fun t => writeItems t (next + 1) rest

def push (s : State) (items : List Value) : Outcome :=
  let n := s.length + items.length
  if safeLength < n then ⟨s, .error .typeError⟩
  else
    let endIndex := JSNumber.fromBig n
    complete ((writeItems s s.length items).bind fun t => t.assignLength endIndex) (.num endIndex)

def pop (s : State) : Outcome :=
  match s.length with
  | 0 => complete (s.assignLength (.ord 0)) .undef
  | n+1 =>
    let last := s.get (.nat n)
    complete ((s.erase (.nat n)).bind fun t => t.assignLength (.fromBig n)) last

variable {s : State} {i n : Nat} {items : List Value}

private theorem valid_bind (out : Completion) (valid : Valid out.state)
    (next : State → Completion) (preserved : ∀ t, Valid t → Valid (next t).state) :
    Valid (out.bind next).state := by
  rw [Completion.bind]
  split
  · exact valid
  · exact preserved _ valid

theorem writes_valid (valid : Valid s) (i : Nat) (items : List Value) :
    Valid (writeItems s i items).state := by
  induction items generalizing i s with
  | nil => exact valid
  | cons x xs ih =>
    rw [writeItems]
    exact valid_bind _ (valid.write _ _) _ (fun _ ok => ih ok _)

theorem push_valid (valid : Valid s) (items : List Value) : Valid (push s items).state := by
  simp only [push]
  split
  · exact valid
  · exact valid_bind _ (writes_valid valid _ _) _ (fun _ ok => ok.assignLength _)

theorem pop_valid (valid : Valid s) : Valid (pop s).state := by
  rw [pop]
  split
  · exact valid.assignLength _
  · exact valid_bind _ (valid.erase _) _ (fun _ ok => ok.assignLength _)

theorem push_index (room : s.length + items.length ≤ safeLength) (inside : i < items.length) :
    Key.numeric (.fromBig (s.length + i : Nat)) = .nat (s.length + i) :=
  Key.of_natural _ (by unfold safeLength at room; omega)

theorem pop_index (valid : Valid s) (len : s.length = n + 1) :
    Key.numeric (.fromBig n) = .nat n := by
  have bound := valid.length
  exact Key.of_natural _ (by unfold maxLength at bound; omega)

theorem push_too_many (s : State) (items : List Value) (tooMany : safeLength < s.length + items.length) :
    push s items = ⟨s, .error .typeError⟩ := by simp [push, tooMany]

theorem pop_empty_fixed (empty : s.length = 0) (readOnly : s.writable = false) :
    pop s = ⟨s, .error .typeError⟩ := by
  simp [pop, empty, State.assignLength, readOnly, complete, failed]

theorem pop_pinned {cell : Cell} (len : s.length = n + 1)
    (existsAt : s.slots (.nat n) = some cell) (fixed : cell.configurable = false) :
    pop s = ⟨s, .error .typeError⟩ := by
  simp [pop, len, State.erase, existsAt, fixed, Completion.bind, complete, failed]

theorem pop_fixed_length (len : s.length = n + 1) (readOnly : s.writable = false)
    (removable : (s.slots (.nat n)).all Cell.configurable = true) :
    pop s = ⟨s.replace (.nat n) none, .error .typeError⟩ := by
  simp [pop, len, State.erase, removable, Completion.bind, complete, done, failed, State.assignLength,
    State.replace, readOnly]

theorem push_fails_first {x : Value} {rest : List Value}
    (refused : s.write (.nat s.length) x = failed s .typeError) :
    push s (x :: rest) = ⟨s, .error .typeError⟩ := by
  simp only [push, writeItems, refused]
  split <;> rfl

theorem push_empty_fixed (readOnly : s.writable = false) :
    push s [] = ⟨s, .error .typeError⟩ := by
  simp only [push, writeItems]
  split
  · rfl
  · simp [Completion.bind, done, complete, State.assignLength, readOnly, failed]

theorem push_after_one {t : State} {x y : Value} {rest : List Value}
    (safe : s.length + (x :: y :: rest).length ≤ safeLength)
    (first : s.write (.nat s.length) x = done t)
    (second : t.write (.nat (s.length + 1)) y = failed t .typeError) :
    push s (x :: y :: rest) = ⟨t, .error .typeError⟩ := by
  simp only [push, ite_eq_right (Nat.not_lt_of_ge safe), writeItems,
    first, Completion.bind, done, second]
  rfl

end ECMA.Arrays.Sparse.Stack
