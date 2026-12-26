import EcmaArraySpliceRuntime

namespace ECMA.Arrays.Sparse.Splice
open Primitive Stack

-- Ordinary keys whose names are not array indices survive a successful
-- splice unchanged. The special case with no such keys gives equality
-- of the complete state, including its descriptor flags.
def Clean (s : State) : Prop := ∀ k, k.bound = 0 → s.slots k = none

structure Changes (s t : State) (p : Plan) : Prop where
  ok : Ordinary t
  length : t.length = p.size s.length
  read : ∀ i, i < p.size s.length → present t i = selected s p i
  extras : ∀ k, k.bound = 0 → t.slots k = s.slots k

variable {s t : State} {p : Plan} {n : Nat}

private theorem flags (ok : Ordinary s) (i : Nat) :
    s.slots (.nat i) = (present s i).map fun x => { value := x } := by
  rw [present]
  cases slot : s.slots (.nat i) with
  | none => rfl
  | some c =>
    obtain ⟨w,d⟩ := ok.plain _ _ slot
    cases c
    simp_all

theorem clean_copy {xs : List Int} (valid : xs.length < NativeArray.limit) :
    Clean (copy xs) := by
  have bound : xs.length ≤ maxLength := Nat.le_of_lt_succ valid
  intro k zero
  cases k with
  | other => rfl
  | nat i =>
    rw [Key.bound] at zero
    split at zero
    · contradiction
    · exact Dense.copy_empty (by omega)

theorem clean_fresh (small : n ≤ maxLength) (slot : Nat → Option Value) :
    Clean (fresh n slot) := by
  intro k zero
  cases k with
  | other => rfl
  | nat i =>
    by_cases h : i < n
    · rw [Key.bound, ite_eq_left (Nat.lt_of_lt_of_le h small)] at zero
      contradiction
    · simp [fresh, h]

theorem ordinary_ext (a : Ordinary s) (b : Ordinary t) (len : s.length = t.length)
    (extra : ∀ k, k.bound = 0 → s.slots k = t.slots k)
    (same : ∀ i, i < t.length → present s i = present t i) : s = t := by
  have slots : s.slots = t.slots := by
    funext k
    by_cases zero : k.bound = 0
    · exact extra k zero
    cases k with
    | other => exact False.elim (zero rfl)
    | nat i =>
      by_cases inside : i < t.length
      · rw [flags a, flags b, same i inside]
      · rw [Key.bound] at zero
        split at zero
        next index =>
          have beyond : t.length < (Key.nat i).bound := by rw [Key.bound, ite_eq_left index]; omega
          rw [b.toValid.absent beyond, a.toValid.absent (len ▸ beyond)]
        next => contradiction
  cases s
  cases t
  rw [State.mk.injEq]
  exact ⟨len,slots,a.writable.trans b.writable.symm,
    a.extensible.trans b.extensible.symm,a.clear.trans b.clear.symm⟩

theorem success (ok : Ordinary s) (fit : p.fits s.length) (room : p.size s.length ≤ maxLength) :
    ∃ t, splicePlan s p = ⟨t, .ok (removed s p)⟩ ∧ Changes s t p := by
  have safe : ¬safeLength < p.size s.length := by unfold safeLength; unfold maxLength at room; omega
  obtain ⟨u,step,h⟩ := prepared ok fit
  let length : Literal := ⟨_,Nat.lt_succ_of_le room⟩
  have assign : u.assignLength (.fromBig (p.size s.length)) = done (u.cut (p.size s.length) false) :=
    h.ok.length_write length (natural_length _ room)
  refine ⟨_, ?_, h.ok.cut length, rfl, ?_, ?_⟩
  · simp only [splicePlan, ite_eq_right safe, step, Completion.bind, done, assign]
    rfl
  · intro i inside
    rw [← h.slots i inside, present, present]
    have small : (Key.nat i).bound ≤ p.size s.length := by rw [Key.bound]; split <;> omega
    simp only [State.cut, length, ite_eq_left small]
  · intro k zero
    have bounded := ok.toValid.length
    have apart : outside p.start (max s.length (p.size s.length)) k := by
      cases k with
      | other => trivial
      | nat i =>
        rw [Key.bound] at zero
        split at zero
        · contradiction
        · exact Or.inr (by omega)
    simp [State.cut, zero, h.kept k apart]

theorem success_exact (ok : Ordinary s) (clean : Clean s) (fit : p.fits s.length)
    (room : p.size s.length ≤ maxLength) :
    splicePlan s p = ⟨updated s p, .ok (removed s p)⟩ := by
  obtain ⟨t,step,h⟩ := success ok fit room
  have equal : t = updated s p := by
    apply ordinary_ext h.ok (fresh_ordinary room _) h.length
    · intro k zero
      exact (h.extras k zero).trans ((clean k zero).trans ((clean_fresh room _ k zero).symm))
    · intro i inside
      exact (h.read i inside).trans (updated_read _ _ inside).symm
  rw [step, equal]

theorem copy_success (s : State) (p : Plan) (room : p.size s.length ≤ maxLength) :
    toSplicedPlan s p = ⟨s, .ok (copied s p)⟩ := by
  have safe : ¬safeLength < p.size s.length := by unfold safeLength; unfold maxLength at room; omega
  simp [toSplicedPlan, safe, Nat.not_lt_of_ge room]

theorem both (ok : Ordinary s) (fit : p.fits s.length) (room : p.size s.length ≤ maxLength) :
    ∃ t a, splicePlan s p = ⟨t, .ok (removed s p)⟩ ∧ toSplicedPlan s p = ⟨s,.ok a⟩ ∧
      a.length = t.length ∧ ∀ i, i < a.length →
        present a i = some ((present t i).getD .undef) := by
  obtain ⟨t,step,h⟩ := success ok fit room
  refine ⟨t,copied s p,step,copy_success s p room,h.length.symm,?_⟩
  intro i inside
  rw [h.read i inside, copied_read _ _ inside]

end ECMA.Arrays.Sparse.Splice
