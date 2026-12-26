import EcmaArraySpliceMoves

namespace ECMA.Arrays.Sparse.Splice
open Primitive Stack

structure Outcome where
  state : State
  result : Except Error State

def relocate (s : State) (p : Plan) : Completion :=
  let src := p.start + p.remove
  let dst := p.start + p.insert.length
  if p.insert.length < p.remove then
    (left s src dst (p.kept s.length)).bind fun t =>
      trim t (p.size s.length) (p.remove - p.insert.length)
  else if p.remove < p.insert.length then right s src dst (p.kept s.length)
  else done s

def prepare (s : State) (p : Plan) : Completion :=
  (relocate s p).bind fun t => writeItems t p.start p.insert

def splicePlan (s : State) (p : Plan) : Outcome :=
  let n := p.size s.length
  if safeLength < n then ⟨s, .error .typeError⟩
  else
    let deleted := removed s p
    let out := (prepare s p).bind fun t => t.assignLength (.fromBig n)
    ⟨out.state, match out.error with | none => .ok deleted | some e => .error e⟩

def toSplicedPlan (s : State) (p : Plan) : Outcome :=
  let n := p.size s.length
  if safeLength < n then ⟨s, .error .typeError⟩
  else if maxLength < n then ⟨s, .error .rangeError⟩
  else ⟨s, .ok (copied s p)⟩

def splice (s : State) (args : Arguments) := splicePlan s (plan s.length args)

def toSpliced (s : State) (args : Arguments) := toSplicedPlan s (plan s.length args)

structure Adjusted (s t : State) (p : Plan) : Prop where
  ok : Ordinary t
  tail : ∀ j, j < p.kept s.length →
    t.slots (.nat (p.start+p.insert.length+j)) = s.slots (.nat (p.start+p.remove+j))
  kept : ∀ k, outside (p.start+p.insert.length) (max s.length (p.size s.length)) k →
    t.slots k = s.slots k

structure Prepared (s t : State) (p : Plan) : Prop where
  ok : Ordinary t
  slots : ∀ i, i < p.size s.length → present t i = selected s p i
  kept : ∀ k, outside p.start (max s.length (p.size s.length)) k → t.slots k = s.slots k

variable {s t : State} {p : Plan}

theorem adjusted (ok : Ordinary s) (fit : p.fits s.length) :
    ∃ t, relocate s p = done t ∧ Adjusted s t p := by
  have sum := Plan.segments fit
  have formula : p.size s.length = s.length - p.remove + p.insert.length := rfl
  unfold Plan.fits at fit
  simp only [relocate]
  split
  next shorter =>
    obtain ⟨u,step,shift⟩ := left_moves ok
      (Nat.add_lt_add_left shorter p.start) (p.kept s.length)
    obtain ⟨t,rest,valid,_,kept⟩ := trimmed shift.ok (p.size s.length) (p.remove - p.insert.length)
    rw [step]
    refine ⟨t,rest,valid,?_,?_⟩
    · intro j h
      rw [kept, shift.copied j h]
      exact .inl (by omega)
    · intro k apart
      rw [kept, shift.kept]
      all_goals cases k <;> simp only [outside] at * <;> first | trivial | omega
  next longer =>
    split
    next grow =>
      obtain ⟨t,step,shift⟩ := right_moves ok
        (Nat.add_lt_add_left grow p.start) (p.kept s.length)
      refine ⟨t,step,shift.ok,shift.copied,?_⟩
      intro k h
      apply shift.kept
      cases k <;> simp only [outside] at * <;> first | trivial | omega
    next equal =>
      refine ⟨s,rfl,ok,?_,fun _ _ => rfl⟩
      intro j _
      rw [show p.insert.length = p.remove by omega]

theorem prepared (ok : Ordinary s) (fit : p.fits s.length) :
    ∃ t, prepare s p = done t ∧ Prepared s t p := by
  obtain ⟨u,step,h⟩ := adjusted ok fit
  have sum := Plan.segments fit
  rw [prepare, step]
  refine ⟨_, writes_stored h.ok _ _, stored_ok h.ok _ _, ?_, ?_⟩
  · intro i inside
    rw [selected]
    by_cases front : i < p.start
    · rw [ite_eq_left front, present, present, stored_outside, h.kept]
      all_goals exact Or.inl (by omega)
    rw [ite_eq_right front]
    split
    next insert =>
      have found : i - p.start < p.insert.length := by omega
      have hit := List.getElem?_eq_getElem found
      have read := stored_inside u p.start hit
      rw [show p.start + (i-p.start) = i by omega] at read
      rw [present, read, hit]
      rfl
    next tail =>
      let j := i - (p.start + p.insert.length)
      have bound : j < p.kept s.length := by unfold j; omega
      have read := h.tail j bound
      rw [show p.start+p.insert.length+j = i by unfold j; omega,
        show p.start+p.remove+j = i-p.insert.length+p.remove by unfold j; omega] at read
      rw [present, present, stored_outside, read]
      exact Or.inr (by omega)
  · intro k apart
    rw [stored_outside, h.kept]
    all_goals cases k <;> simp only [outside] at * <;> first | trivial | omega

theorem toSpliced_unchanged (s : State) (args : Arguments) :
    (toSpliced s args).state = s := by
  simp only [toSpliced, toSplicedPlan]
  split <;> first | rfl | split <;> rfl

theorem too_many (s : State) (p : Plan) (tooLarge : safeLength < p.size s.length) :
    splicePlan s p = ⟨s,.error .typeError⟩ ∧ toSplicedPlan s p = ⟨s,.error .typeError⟩ := by
  simp [splicePlan, toSplicedPlan, tooLarge]

theorem overflow (ok : Ordinary s) (fit : p.fits s.length) (large : maxLength < p.size s.length)
    (safe : p.size s.length ≤ safeLength) :
    (∃ t, splicePlan s p = ⟨t,.error .rangeError⟩ ∧ Prepared s t p) ∧
    toSplicedPlan s p = ⟨s,.error .rangeError⟩ := by
  obtain ⟨t,ready,h⟩ := prepared ok fit
  refine ⟨⟨t,?_,h⟩,?_⟩
  · simp only [splicePlan, ite_eq_right (Nat.not_lt_of_ge safe), ready, Completion.bind,
      done, overflow_length h.ok.writable large safe]
    rfl
  · simp [toSplicedPlan, Nat.not_lt_of_ge safe, large]

end ECMA.Arrays.Sparse.Splice
