import EcmaArraySplicePlan

/- Direction matters for overlapping ranges. Copy left from the front,
   copy right from the back. A missing source slot deletes the target,
   while a present undefined value is written as an own property. -/
namespace ECMA.Arrays.Sparse.Splice
open Primitive Stack

def move (s : State) (src dst : Nat) :=
  if s.has (.nat src) then s.write (.nat dst) (s.get (.nat src)) else s.erase (.nat dst)

def left (s : State) (src dst : Nat) : Nat → Completion
  | 0 => done s
  | n+1 => (move s src dst).bind fun t => left t (src+1) (dst+1) n

def right (s : State) (src dst : Nat) : Nat → Completion
  | 0 => done s
  | n+1 => (move s (src+n) (dst+n)).bind fun t => right t src dst n

def trim (s : State) (start : Nat) : Nat → Completion
  | 0 => done s
  | n+1 => (s.erase (.nat (start+n))).bind fun t => trim t start n

structure Moved (s t : State) (src dst n : Nat) : Prop where
  ok : Ordinary t
  copied : ∀ j, j < n → t.slots (.nat (dst+j)) = s.slots (.nat (src+j))
  kept : ∀ k, outside dst (dst+n) k → t.slots k = s.slots k

variable {s : State} {src dst : Nat}

theorem move_one (ok : Ordinary s) (src dst : Nat) :
    ∃ t, move s src dst = done t ∧ Ordinary t ∧
      t.slots (.nat dst) = s.slots (.nat src) ∧
      ∀ k, k ≠ .nat dst → t.slots k = s.slots k := by
  cases slot : s.slots (.nat src) with
  | none =>
    refine ⟨_, ?_, ok.remove (.nat dst), ?_, ?_⟩
    · simp [move, State.has, slot, ok.erase]
    · simp [State.replace]
    · intro k ne; simp [State.replace, ne]
  | some c =>
    refine ⟨_, ?_, ok.put (.nat dst) c.value, ?_, ?_⟩
    · simp [move, State.has, State.get, slot, ok.write]
    · obtain ⟨w,d⟩ := ok.plain _ _ slot
      simp [State.put, State.replace]
      cases c
      simp_all
    · intro k ne; simp [State.put, State.replace, ne]

theorem left_moves (ok : Ordinary s) (direction : dst < src) (n : Nat) :
    ∃ t, left s src dst n = done t ∧ Moved s t src dst n := by
  induction n generalizing s src dst with
  | zero => exact ⟨s, rfl, ok, fun _ h => False.elim (by omega), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,step,valid,first,other⟩ := move_one ok src dst
    obtain ⟨t,rest,h⟩ := ih valid (Nat.succ_lt_succ direction)
    rw [left, step]
    refine ⟨t,rest,h.ok,?_,?_⟩
    · intro j lt
      cases j with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, h.kept (.nat dst) (Or.inl (Nat.lt_succ_self dst))]
        exact first
      | succ j =>
        have less : j < n := by omega
        rw [show dst+(j+1)=dst+1+j by omega, show src+(j+1)=src+1+j by omega, h.copied j less]
        exact other _ (by simp; omega)
    · intro k outside
      apply Eq.trans (h.kept k _)
      · apply other
        intro eq; subst k
        unfold Stack.outside at outside
        omega
      · cases k <;> simp only [Stack.outside] at * <;> first | trivial | omega

theorem right_moves (ok : Ordinary s) (direction : src < dst) (n : Nat) :
    ∃ t, right s src dst n = done t ∧ Moved s t src dst n := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, ok, fun _ h => False.elim (by omega), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,step,valid,last,other⟩ := move_one ok (src+n) (dst+n)
    obtain ⟨t,rest,h⟩ := ih valid
    rw [right, step]
    refine ⟨t,rest,h.ok,?_,?_⟩
    · intro j lt
      by_cases equal : j = n
      · subst j
        rw [h.kept (.nat (dst+n)) (Or.inr (Nat.le_refl _)), last]
      · rw [h.copied j (by omega)]
        exact other _ (by simp; omega)
    · intro k outside
      apply Eq.trans (h.kept k _)
      · apply other
        intro eq; subst k
        unfold Stack.outside at outside
        omega
      · cases k <;> simp only [Stack.outside] at * <;> first | trivial | omega

theorem trimmed (ok : Ordinary s) (start n : Nat) :
    ∃ t, trim s start n = done t ∧ Ordinary t ∧
      (∀ i, start ≤ i → i < start+n → t.slots (.nat i) = none) ∧
      ∀ k, outside start (start+n) k → t.slots k = s.slots k := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, ok, by intros; omega, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t,rest,valid,gone,kept⟩ := ih (ok.remove (.nat (start+n)))
    rw [trim, ok.erase]
    refine ⟨t,rest,valid,?_,?_⟩
    · intro i lo hi
      by_cases equal : i = start+n
      · subst i
        rw [kept (.nat (start+n)) (Or.inr (Nat.le_refl _))]
        simp [State.replace]
      · exact gone i lo (by omega)
    · intro k outside
      have ne : k ≠ .nat (start+n) := by
        intro eq; subst k
        unfold Stack.outside at outside
        omega
      rw [kept]
      · simp [State.replace, ne]
      · cases k <;> simp only [Stack.outside] at * <;> first | trivial | omega

end ECMA.Arrays.Sparse.Splice
