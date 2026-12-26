import EcmaArrayRangeSafety

namespace ECMA.Arrays.Sparse.RangeOps
open Primitive Splice Stack

variable {s : State} {src dst n : Nat} {r : Interval}

-- Unlike splice, disjoint ranges to the right still copy forward.
-- The identity case must perform real writes: a non-writable slot
-- can throw even when assigned its own value.
theorem forward (ok : Ordinary s) (direction : dst ≤ src ∨ src+n ≤ dst) :
    ∃ t, left s src dst n = done t ∧ Moved s t src dst n := by
  induction n generalizing s src dst with
  | zero => exact ⟨s,rfl,ok,fun _ h => False.elim (by omega),fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,step,valid,first,other⟩ := move_one ok src dst
    obtain ⟨t,rest,h⟩ := ih valid (show dst+1 ≤ src+1 ∨ src+1+n ≤ dst+1 by omega)
    rw [left, step]
    refine ⟨t,rest,h.ok,?_,?_⟩
    · intro j lt
      cases j with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, h.kept (.nat dst) (Or.inl (Nat.lt_succ_self _)), first]
      | succ j =>
        rw [show dst+(j+1) = dst+1+j by omega, show src+(j+1) = src+1+j by omega,
          h.copied j (by omega)]
        exact other _ (by simp; omega)
    · intro k apart
      rw [h.kept, other]
      · intro eq; subst k; unfold outside at apart; omega
      · cases k <;> simp only [outside] at * <;> first | trivial | omega

theorem copied_interval (ok : Ordinary s) (r : Interval) :
    ∃ t, runCopy s r = done t ∧ Moved s t r.source r.target r.count := by
  rw [runCopy]
  split
  next overlap =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at overlap
    exact right_moves ok overlap.1 _
  next separate =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at separate
    exact forward ok (by omega)

def origin (r : Interval) (i : Nat) :=
  if r.target ≤ i ∧ i < r.target+r.count then r.source + (i-r.target) else i

theorem origin_bound (fit : r.fits n) {i : Nat} (inside : i < n) : origin r i < n := by
  unfold Interval.fits at fit
  rw [origin]
  split <;> omega

theorem copy_effect (ok : Ordinary s) (r : Interval) :
    ∃ t, runCopy s r = done t ∧ Ordinary t ∧ ∀ i, present t i = present s (origin r i) := by
  obtain ⟨t,step,h⟩ := copied_interval ok r
  refine ⟨t,step,h.ok,?_⟩
  intro i
  rw [origin, present, present]
  split
  next inside =>
    have same := h.copied (i-r.target) (by omega)
    rw [show r.target + (i-r.target) = i by omega] at same
    rw [same]
  next outside => rw [h.kept]; exact (show i < r.target ∨ r.target+r.count ≤ i by omega)

theorem write_repeated (s : State) (v : Value) (i n : Nat) :
    writeRun s v i n = writeItems s i (List.replicate n v) := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih =>
    rw [writeRun, List.replicate_succ, writeItems]
    simp only [ih]

def covered (length : Nat) (start : JSNumber) (stop : Option JSNumber) (i : Nat) :=
  decide (startIndex length start ≤ i ∧ i < endIndex length stop)

theorem fill_effect (ok : Ordinary s) (v : Value) (start : JSNumber) (stop : Option JSNumber) :
    ∃ t, runFill s v start stop = done t ∧ Ordinary t ∧
      ∀ i, present t i = if covered s.length start stop i then some v else present s i := by
  let lo := startIndex s.length start
  let hi := endIndex s.length stop
  let items := List.replicate (hi-lo) v
  rw [runFill, write_repeated, writes_stored ok]
  refine ⟨_,rfl,stored_ok ok _ items,?_⟩
  intro i
  change present (stored s lo items) i = if decide (lo ≤ i ∧ i < hi) then some v else present s i
  have len : items.length = hi-lo := List.length_replicate
  split
  next hit =>
    have h := of_decide_eq_true hit
    have found : items[i-lo]? = some v := by
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (List.getElem_replicate _)
    have read := stored_inside s lo found
    rw [show lo+(i-lo) = i by omega] at read
    rw [present, read]
    rfl
  next miss =>
    simp only [decide_eq_true_eq] at miss
    rw [present, stored_outside]
    · rfl
    · exact (show i < lo ∨ lo+items.length ≤ i by omega)

end ECMA.Arrays.Sparse.RangeOps
