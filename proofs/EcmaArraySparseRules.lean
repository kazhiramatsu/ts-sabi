import EcmaArraySparseDelete

/- Number keys and uint32 length conversion, followed by observational
   rules for strict writes, deletion, growth, truncation and failure. -/
namespace ECMA.Arrays.Sparse
open Primitive

def uint32 (x : JSNumber) : Nat :=
  match x.offset with
  | .above | .below => 0
  | .integer z => (z % 4294967296).toNat

theorem uint32_bound (x : JSNumber) : uint32 x ≤ maxLength := by
  unfold uint32 maxLength
  split <;> omega

variable {i n : Nat} {s : State} {k j : Key} {x : JSNumber}

theorem length_iff (x : JSNumber) (n : Nat) :
    length? x = some n ↔ x.Position n ∧ n ≤ maxLength := by
  rw [length?, ← JSNumber.position_iff]
  cases x.index? <;> simp [Option.filter] <;> grind

theorem numeric_eq (x : JSNumber) (n : Nat) (h : n ≤ maxLength) :
    x.eq (.fromBig n) = true ↔ Key.numeric x = .nat n := by
  rw [← JSNumber.length_eq x n (by unfold maxLength at h; omega),
    JSNumber.equal_length_iff, Key.at_index]

private theorem same_length (x : JSNumber) (n : Nat) (h : n ≤ maxLength) :
    x.sameZero (.fromBig n) = true ↔ x.Position n := by
  have nonNaN : (JSNumber.fromBig n).isNaN = false := rfl
  rw [JSNumber.sameZero, nonNaN, Bool.and_false, Bool.or_false,
    numeric_eq x n h, Key.at_index]

-- The direct integral-range check agrees with the specification's
-- ToUint32 conversion followed by SameValueZero, including -0.
theorem length_conversion (x : JSNumber) :
    length? x =
      (if x.sameZero (.fromBig (uint32 x)) then some (uint32 x) else none) := by
  cases h : length? x with
  | none =>
    rw [ite_eq_right]
    intro same
    have indexed := (same_length x _ (uint32_bound x)).mp same
    rw [(length_iff x _).mpr ⟨indexed, uint32_bound x⟩] at h
    contradiction
  | some n =>
    obtain ⟨pos, small⟩ := (length_iff x n).mp h
    have exact : uint32 x = n := by
      rw [uint32, JSNumber.offset_position x n pos]
      unfold maxLength at small
      simp only
      omega
    rw [exact, ite_eq_left ((same_length x n small).mpr pos)]

theorem natural_length (n : Nat) (small : n ≤ maxLength) :
    length? (.fromBig n) = some n := by
  rw [length_iff, ← JSNumber.position_iff, JSNumber.length_index n (by unfold maxLength at small; omega)]
  exact ⟨rfl, small⟩

theorem dense_index (xs : List Value) (valid : xs.length < NativeArray.limit) (x : JSNumber) :
    (State.dense xs).get (.numeric x) = run xs (.index x) := by
  rw [run, property_eq _ valid, Key.numeric]
  cases x.index? with
  | none => rfl
  | some i =>
    simp only [State.get, State.dense, Option.bind_some]
    cases xs[i]? <;> rfl

theorem dense_at (xs : List Value) (valid : xs.length < NativeArray.limit) (x : JSNumber) :
    (State.dense xs).atIndex x = run xs (.atIndex x) := by
  rw [run, relative?, State.atIndex]
  cases x.offset with
  | above | below => rfl
  | integer i =>
    have read (n : Nat) : (State.dense xs).get (.nat n) = (own xs n).getD .undef := by
      rw [own_eq _ valid, State.get]
      simp only [State.dense]
      cases xs[n]? <;> rfl
    have len : (State.dense xs).length = xs.length := rfl
    simp only [read, len]
    by_cases low : i < 0
    · simp [low, Int.not_le.mpr low]; split <;> rfl
    · simp [low, Int.le_of_not_gt low]; split <;> rfl

theorem write_result (s : State) (k : Key) (v : Value) :
    let out := s.write k v
    (out = failed s .typeError) ∨
    (out.error = none ∧ out.state.length = max s.length k.bound ∧
      out.state.has k = true ∧ out.state.get k = v ∧
      ∀ j, j ≠ k → out.state.slots j = s.slots j) := by
  simp only [State.write]
  split
  · exact .inl rfl
  · cases s.slots k <;> simp only <;> split
    all_goals first
      | exact .inl rfl
      | right; simp [done, State.put, State.replace, State.has, State.get]; grind

theorem erase_result (s : State) (k : Key) :
    let out := s.erase k
    (out = failed s .typeError) ∨
    (out.error = none ∧ out.state.length = s.length ∧ out.state.has k = false ∧
      out.state.get k = .undef ∧ ∀ j, j ≠ k → out.state.slots j = s.slots j) := by
  simp only [State.erase]
  split
  · right; simp [done, State.replace, State.has, State.get]; grind
  · exact .inl rfl

theorem write_growth (s : State) (i : Nat) (v : Value)
    (small : i < maxLength) (fresh : s.length ≤ i)
    (success : (s.write (.nat i) v).error = none) :
    (s.write (.nat i) v).state.length = i + 1 := by
  rcases write_result s (.nat i) v with failed | ⟨_, size, _⟩
  · rw [failed] at success; cases success
  · rw [size, Key.bound, ite_eq_left small, Nat.max_eq_right (by omega)]

theorem write_gap (ok : Valid s) (v : Value) (fresh : s.length ≤ n) (before : n < i)
    (small : i < maxLength) : (s.write (.nat i) v).state.has (.nat n) = false ∧
      (s.write (.nat i) v).state.get (.nat n) = .undef := by
  have absent : s.slots (.nat n) = none := ok.absent (by
    rw [Key.bound, ite_eq_left (by omega : n < maxLength)]; omega)
  have preserved : (s.write (.nat i) v).state.slots (.nat n) = none := by
    rcases write_result s (.nat i) v with failed | ⟨_, _, _, _, others⟩
    · rw [failed]; exact absent
    · exact (others _ (by simp [Nat.ne_of_lt before])).trans absent
  simp [State.has, State.get, preserved]

theorem invalid_length (s : State) (x : JSNumber) (writable : s.writable = true)
    (bad : ¬∃ n, x.Position n ∧ n ≤ maxLength) :
    s.assignLength x = failed s .rangeError := by
  have fail : length? x = none := by
    cases h : length? x with
    | none => rfl
    | some n => exact False.elim (bad ⟨n, (length_iff x n).mp h⟩)
  simp [State.assignLength, writable, State.defineLength, fail]

theorem blocked_shrink (ok : Valid s) (writable : s.writable = true)
    (blocked : n < s.barrier) (freeze : Bool) :
    let out := s.resize n freeze
    out.error = some .typeError ∧ out.state.length = s.barrier ∧
    out.state.writable = !freeze ∧ ∀ k, out.state.slots k =
      if k.bound ≤ s.barrier then s.slots k else none := by
  have valid := Nat.le_trans ok.below ok.length
  simp [State.resize, writable, blocked, show ¬maxLength < n by omega, failed, State.cut]

end ECMA.Arrays.Sparse
