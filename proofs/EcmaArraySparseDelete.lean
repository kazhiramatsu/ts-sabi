import EcmaArraySparseInvariant

/- Relate the constant-space shrink operation to individual descending
   [[Delete]] calls. Since the array has ordinary data properties and
   deletion cannot re-enter user code, its length is observed only at
   the end. A late rejection commits the deletions already performed. -/
namespace ECMA.Arrays.Sparse

def State.settle (s : State) (n : Nat) (freeze : Bool) :=
  { s with length := n, writable := s.writable && !freeze }

inductive Deletes (target : Nat) (freeze : Bool) : State → Nat → Completion → Prop
  | finished (s : State) :
      Deletes target freeze s target (done (s.settle target freeze))
  | rejected {s : State} {i : Nat} (needed : target ≤ i)
      (blocked : s.erase (.nat i) = failed s .typeError) :
      Deletes target freeze s (i + 1) (failed (s.settle (i + 1) freeze) .typeError)
  | removed {s t : State} {i : Nat} {out : Completion} (needed : target ≤ i)
      (removed : s.erase (.nat i) = done t)
      (tail : Deletes target freeze t i out) :
      Deletes target freeze s (i + 1) out

variable {s : State} {n i : Nat} {freeze : Bool} {out other : Completion}

theorem Deletes.unique (one : Deletes n freeze s i out) (two : Deletes n freeze s i other) :
    out = other := by
  induction one generalizing other with
  | finished => cases two <;> first | rfl | omega
  | rejected need bad =>
    cases two with
    | finished => omega
    | rejected => rfl
    | removed _ good => cases bad.symm.trans good
  | removed need good _ ih =>
    cases two with
    | finished => omega
    | rejected _ bad => cases bad.symm.trans good
    | removed _ same tail =>
      have eq := congrArg Completion.state (good.symm.trans same)
      simp only [done] at eq
      cases eq
      exact ih tail

private def trim (s : State) (i : Nat) :=
  { s with slots := fun k => if k.bound ≤ i then s.slots k else none }

private theorem trim_full (ok : Valid s) : trim s s.length = s := by
  have eq : (fun k : Key => if k.bound ≤ s.length then s.slots k else none) = s.slots := by
    funext k
    split
    · rfl
    next no => exact (ok.absent (Nat.lt_of_not_le no)).symm
  rw [trim, eq]

private theorem sole {k : Key} (h : k.bound = i + 1) : k = .nat i := by
  cases k with
  | other => simp [Key.bound] at h
  | nat j =>
    rw [Key.bound] at h
    split at h <;> simp_all

private theorem trim_read (small : i < maxLength) :
    (trim s (i + 1)).slots (.nat i) = s.slots (.nat i) := by
  simp [trim, Key.bound, small]

private theorem trim_delete (small : i < maxLength) :
    (trim s (i + 1)).replace (.nat i) none = trim s i := by
  have eq : (fun k : Key => if k = .nat i then none else (trim s (i + 1)).slots k) =
      (fun k : Key => if k.bound ≤ i then s.slots k else none) := by
    funext k
    by_cases same : k = .nat i
    · simp [same, Key.bound, small] <;> omega
    · have other : k.bound ≠ i + 1 := fun h => same (sole h)
      simp only [same, ite_false, trim]
      split <;> split <;> first | rfl | omega
  rw [State.replace, eq]
  rfl

private theorem trim_pass (ok : Valid s) (small : i < maxLength) (pass : s.barrier ≤ i) :
    (trim s (i + 1)).erase (.nat i) = done (trim s i) := by
  have allow : (s.slots (.nat i)).all Cell.configurable = true := by
    cases read : s.slots (.nat i) with
    | none => rfl
    | some c =>
      exact ok.configurable (by rw [Key.bound, ite_eq_left small]; omega) read
  rw [State.erase, trim_read small, allow, ite_eq_left rfl, trim_delete small]

private theorem trim_stop (ok : Valid s) (blocked : s.barrier = i + 1) :
    (trim s (i + 1)).erase (.nat i) = failed (trim s (i + 1)) .typeError := by
  obtain ⟨k, c, present, lock, top⟩ := ok.reached (by omega)
  obtain rfl : k = .nat i := sole (top.trans blocked)
  have small : i < maxLength := Nat.le_trans (blocked ▸ ok.below : i + 1 ≤ s.length) ok.length
  simp [State.erase, trim_read small, present, lock]

private theorem descend (ok : Valid s) (writable : s.writable = true) (size : i ≤ s.length)
    (target : n ≤ i) (low : s.barrier ≤ i) :
    Deletes n freeze (trim s i) i (s.resize n freeze) := by
  induction i with
  | zero =>
    have eq : n = 0 := Nat.eq_zero_of_le_zero target
    subst n
    rw [State.resize, ite_eq_right (by omega), ite_eq_right (by simp [writable]), ite_eq_right (by omega)]
    exact .finished _
  | succ i ih =>
    by_cases endNow : n = i + 1
    · subst n
      rw [State.resize, ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans size ok.length)),
        ite_eq_right (by simp [writable]), ite_eq_right (Nat.not_lt_of_ge low)]
      exact .finished _
    have needed : n ≤ i := by omega
    by_cases blocked : s.barrier = i + 1
    · rw [State.resize, ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans target (Nat.le_trans size ok.length))),
        ite_eq_right (by simp [writable]), ite_eq_left (by omega), blocked]
      exact .rejected needed (trim_stop ok blocked)
    have pass : s.barrier ≤ i := by omega
    exact .removed needed (trim_pass ok (Nat.le_trans size ok.length) pass)
      (ih (by omega) needed pass)

theorem resize_deletes (ok : Valid s) (writable : s.writable = true)
    (shrinking : n ≤ s.length) (freeze : Bool) :
    Deletes n freeze s s.length (s.resize n freeze) := by
  have witness := descend (freeze := freeze) ok writable (Nat.le_refl _) shrinking ok.below
  rwa [trim_full ok] at witness

theorem resize_iff_deletes (ok : Valid s) (writable : s.writable = true)
    (shrinking : n ≤ s.length) :
    s.resize n freeze = out ↔ Deletes n freeze s s.length out := by
  constructor
  · rintro rfl
    exact resize_deletes ok writable shrinking freeze
  · exact (resize_deletes ok writable shrinking freeze).unique

end ECMA.Arrays.Sparse
