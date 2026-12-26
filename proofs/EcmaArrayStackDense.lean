import EcmaArrayStackWrites

namespace ECMA.Arrays.Sparse.Stack
open Primitive Dense

variable {s : State} {n : Nat} {xs ys : List Int}

private theorem erase_cut (s : State) (small : n < maxLength) :
    (s.replace (.nat n) none).cut n false = s.cut n false := by
  simp only [State.cut, State.replace, State.mk.injEq, true_and, and_true]
  funext k
  by_cases eq : k = .nat n
  · simp [eq, Key.bound, small, Nat.not_succ_le_self]
  · simp [eq]

theorem pop_nonempty (ok : Ordinary s) (len : s.length = n + 1) :
    pop s = ⟨s.cut n false, .ok (s.get (.nat n))⟩ := by
  have bound := ok.toValid.length
  have index : n < maxLength := by omega
  have assign := (ok.remove (.nat n)).length_write ⟨n, Nat.lt_succ_of_le (Nat.le_of_lt index)⟩
    (natural_length n (Nat.le_of_lt index))
  simp only [pop, len, ok.erase, Completion.bind, done, assign, erase_cut s index]
  rfl

theorem pop_empty (ok : Ordinary s) (empty : s.length = 0) :
    pop s = ⟨s, .ok .undef⟩ := by
  have assign := current_length ok
  rw [empty] at assign
  have zero : JSNumber.fromBig (Int.ofNat 0) = .ord 0 := by decide +kernel
  rw [show ((0 : Nat) : Int) = Int.ofNat 0 by rfl, zero] at assign
  simp [pop, empty, assign, complete, done]

theorem pop_length (ok : Ordinary s) : (pop s).state.length = s.length - 1 := by
  cases len : s.length with
  | zero => rw [pop_empty ok len]; exact len
  | succ n => rw [pop_nonempty ok len]; rfl

theorem pop_keeps (ok : Ordinary s) (k : Key) (other : k.bound < s.length ∨ k.bound = 0) :
    (pop s).state.slots k = s.slots k := by
  cases len : s.length with
  | zero => rw [pop_empty ok len]
  | succ n =>
    rw [pop_nonempty ok len]
    exact ite_eq_left (by omega : k.bound ≤ n)

theorem pop_hole (ok : Ordinary s) (len : s.length = n + 1) (hole : s.has (.nat n) = false) :
    (pop s).result = .ok .undef := by
  rw [pop_nonempty ok len]
  cases read : s.slots (.nat n) with
  | none => simp [State.get, read]
  | some => simp [State.has, read] at hole

private theorem dense_ext (ok : Ordinary s) (length : s.length = xs.length)
    (slots : ∀ k, s.slots k = (copy xs).slots k) : s = copy xs := by
  cases s
  rw [copy, State.dense, State.mk.injEq]
  exact ⟨length.trans (copy_length xs).symm, funext slots, ok.writable, ok.extensible, ok.clear⟩

theorem store_copy (room : xs.length + ys.length ≤ maxLength) :
    stored (copy xs) xs.length (ys.map Value.big) = copy (xs ++ ys) := by
  have valid : xs.length < NativeArray.limit := Nat.lt_succ_of_le (by omega : xs.length ≤ maxLength)
  apply dense_ext (stored_ok (copy_ordinary valid) _ _)
  · rw [stored_length, List.length_append, List.length_map, Nat.min_eq_left room]
    rw [copy_length, Nat.min_eq_left (by omega : xs.length ≤ maxLength)]
  · intro k
    cases k with
    | other => rw [stored_outside (by trivial)]; rfl
    | nat i =>
      by_cases left : i < xs.length
      · rw [stored_outside (by exact .inl left)]
        simp only [copy, State.dense, List.getElem?_map, List.getElem?_append_left left]
      by_cases endOf : xs.length + ys.length ≤ i
      · rw [stored_outside (by rw [List.length_map]; exact .inr endOf)]
        rw [copy_empty (by omega), copy_empty (by rw [List.length_append]; omega)]
      · have less : i - xs.length < ys.length := by omega
        have found : (ys.map Value.big)[i - xs.length]? = some (.big ys[i - xs.length]) := by
          simp [List.getElem?_eq_getElem less]
        have wrote := stored_inside (copy xs) xs.length found
        rw [show xs.length + (i - xs.length) = i by omega] at wrote
        rw [wrote]
        simp only [copy, State.dense, List.getElem?_map, List.getElem?_append_right (Nat.le_of_not_gt left),
          List.getElem?_eq_getElem less, Option.map_some]

theorem push_copy (room : xs.length + ys.length ≤ maxLength) :
    push (copy xs) (ys.map Value.big) =
      ⟨copy (xs ++ ys), .ok (.num (.fromBig (xs.length + ys.length : Nat)))⟩ := by
  have valid : xs.length < NativeArray.limit := Nat.lt_succ_of_le (by omega : xs.length ≤ maxLength)
  rw [push_success (copy_ordinary valid) (by simpa [copy_length] using room),
    copy_length, List.length_map, store_copy room]

theorem cut_copy (valid : xs.length < NativeArray.limit) :
    (copy xs).cut (xs.length - 1) false = copy xs.dropLast := by
  have small : xs.length - 1 ≤ maxLength := Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ valid)
  apply dense_ext ((copy_ordinary valid).cut ⟨_, Nat.lt_succ_of_le small⟩)
  · exact List.length_dropLast.symm
  · intro k
    cases k with
    | other => rfl
    | nat i =>
      by_cases index : i < maxLength
      · simp only [State.cut, Key.bound, ite_eq_left index, copy, State.dense, List.getElem?_map,
          List.getElem?_dropLast]
        split <;> split <;> first | rfl | omega
      · have high : xs.length ≤ i := Nat.le_trans (Nat.le_of_lt_succ valid) (Nat.le_of_not_gt index)
        simp [State.cut, Key.bound, index, copy_empty high,
          copy_empty (by rw [List.length_dropLast]; omega : xs.dropLast.length ≤ i)]

theorem pop_copy (valid : xs.length < NativeArray.limit) :
    pop (copy xs) = ⟨copy xs.dropLast, .ok (box xs.getLast?)⟩ := by
  have ok := copy_ordinary valid
  cases len : xs.length with
  | zero =>
    rw [pop_empty ok ((copy_length xs).trans len)]
    rw [List.eq_nil_of_length_eq_zero len]
    rfl
  | succ n =>
    have cut := cut_copy valid
    rw [len, Nat.add_sub_cancel] at cut
    rw [pop_nonempty ok ((copy_length xs).trans len), cut, List.getLast?_eq_getElem?, len,
      Nat.add_sub_cancel]
    simp only [State.get, copy, State.dense, List.getElem?_map]
    cases xs[n]? <;> rfl

theorem push_then_pop (room : xs.length < maxLength) (x : Int) :
    let pushed := push (copy xs) [.big x]
    pop pushed.state = ⟨copy xs, .ok (.big x)⟩ := by
  have step := push_copy (xs := xs) (ys := [x]) room
  have valid : (xs ++ [x]).length < NativeArray.limit :=
    Nat.lt_succ_of_le (show (xs ++ [x]).length ≤ maxLength by rw [List.length_append]; exact room)
  change pop (push (copy xs) ([x].map Value.big)).state = _
  rw [step, pop_copy valid, List.dropLast_concat, List.getLast?_concat]
  rfl

end ECMA.Arrays.Sparse.Stack
