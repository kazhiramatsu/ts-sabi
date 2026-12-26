import EcmaArrayRangeExact
import EcmaArrayFoldExpressions

namespace ECMA.Arrays.Methods

open Indexed (Formula)
open Indexed.Pieces (rules failure failure_none failure_some)
open Sparse.RangeOps (arithmetic coefficients polynomial_value)

theorem captured_regular (name : Option Ident) (key : Ident) :
    arithmetic (captured name key) = true := by
  cases name with
  | none => rfl
  | some n =>
    by_cases same : key = n <;> simp [captured,bindValue,same,arithmetic]

theorem seed_regular (name : Option Ident) (a : AsyncFunctions.Arithmetic) :
    arithmetic (code (captured name) a) = true := by
  induction a with
  | big => rfl
  | var => exact captured_regular ..
  | neg a ih => exact ih
  | add a b left right | sub a b left right | mul a b left right =>
    exact (Bool.and_eq_true ..).mpr ⟨left,right⟩

theorem File.start_regular (f : File) : arithmetic f.startError = true :=
  (Bool.and_eq_true ..).mpr ⟨seed_regular _ _,seed_regular _ _⟩

def File.seedWitness (f : File) : Option Int :=
  let c := Sparse.RangeOps.Polynomial.probe (coefficients f.startError)
  if f.initial c = f.expectedInitial c then none else some c

def File.plan (f : File) : Option (Int × Int × List Threshold.Rule × List Threshold.Rule) := do
  let (k,l) ← f.gains
  let guards ← rules f.firstError
  let changes ← rules f.movement
  return (k,l,guards,changes)

def File.supported (f : File) := f.seedWitness.isSome || f.plan.isSome

def File.findExact (f : File) : Option (List Int × Int) :=
  match f.seedWitness with
  | some c => some ([],c)
  | none => do
    let (k,l,guards,changes) ← f.plan
    match failure f.firstError guards with
    | some (c,x) => return ([x],c)
    | none =>
      if k = l then none
      else
        let (c,x) ← failure f.movement changes
        return ([x,x],c)

def File.decideAll (f : File) := f.supported && f.findExact.isNone

def File.inspection (f : File) : Option (List Int × Int) → Prop
  | none => ∀ xs c, f.judge xs c = true
  | some (xs,c) => xs.length ≤ 2 ∧ f.judge xs c = false ∧
    ∀ ys : List Int, ys.length < xs.length → ∀ d, f.judge ys d = true

variable {f : File} {c x k l : Int} {guards changes : List Threshold.Rule}

theorem File.seedWitness_none (eq : f.seedWitness = none) :
    ∀ c, f.initial c = f.expectedInitial c := by
  dsimp only [seedWitness] at eq
  split at eq
  next same =>
    have zero : Sparse.RangeOps.Polynomial.eval
        (Sparse.RangeOps.Polynomial.probe (coefficients f.startError)) (coefficients f.startError) = 0 := by
      rw [polynomial_value _ f.start_regular,f.start_value,same,Int.sub_self]
    intro c
    have value := Sparse.RangeOps.Polynomial.eval_zero _
      (Sparse.RangeOps.Polynomial.probe_unique _ zero) c
    rw [polynomial_value _ f.start_regular,f.start_value] at value
    omega
  contradiction

theorem File.seedWitness_some (eq : f.seedWitness = some c) : f.initial c ≠ f.expectedInitial c := by
  dsimp only [seedWitness] at eq
  split at eq
  · contradiction
  next ne => cases eq; exact ne

theorem File.plan_ok (found : f.plan = some (k,l,guards,changes)) :
    Gains f k l ∧ rules f.firstError = some guards ∧ rules f.movement = some changes := by
  obtain ⟨⟨a,b⟩,gains,more⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨qs,hq,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨ps,hp,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases ret
  exact ⟨gains_correct gains,hq,hp⟩

theorem File.bad_seed (bad : f.initial c ≠ f.expectedInitial c) :
    f.inspection (some ([],c)) := by
  refine ⟨Nat.zero_le _,?_,fun ys lt => False.elim (Nat.not_lt_zero _ lt)⟩
  exact Bool.eq_false_iff.mpr (mt (f.judge_fold [] c).mp bad)

theorem File.bad_single (seed : ∀ c, f.initial c = f.expectedInitial c)
    (bad : f.first c x ≠ f.expectedFirst c x) : f.inspection (some ([x],c)) := by
  refine ⟨show 1 ≤ 2 by decide,Bool.eq_false_iff.mpr (mt (f.judge_fold [x] c).mp bad),?_⟩
  intro ys small d
  change ys.length < 1 at small
  rw [List.eq_nil_of_length_eq_zero (by omega : ys.length = 0)]
  exact (f.judge_fold [] d).mpr (seed d)

theorem File.bad_pair (law : Gains f k l) (seed : ∀ c, f.initial c = f.expectedInitial c)
    (one : ∀ c x, f.first c x = f.expectedFirst c x) (different : k ≠ l)
    (moved : f.first c x ≠ f.initial c) : f.inspection (some ([x,x],c)) := by
  refine ⟨Nat.le_refl _,Bool.eq_false_iff.mpr ?_,?_⟩
  · intro correct
    exact moved (((law.pair c x (seed c) (one c x)).mp correct).resolve_left different)
  intro ys small d
  change ys.length < 2 at small
  cases ys with
  | nil => exact (f.judge_fold [] d).mpr (seed d)
  | cons y tail =>
    rw [List.length_cons] at small
    rw [List.eq_nil_of_length_eq_zero (by omega : tail.length = 0)]
    exact (f.judge_fold [y] d).mpr (one d y)

theorem File.inspect_exact (ok : f.supported = true) : f.inspection f.findExact := by
  rw [findExact]
  cases empty : f.seedWitness with
  | some arg => exact bad_seed (seedWitness_some empty)
  | none =>
    have seed := seedWitness_none empty
    rw [supported,empty] at ok
    have planned : f.plan.isSome = true := ok
    obtain ⟨⟨k,l,qs,ps⟩,compiled⟩ := Option.isSome_iff_exists.mp planned
    obtain ⟨law,guarded,changed⟩ := plan_ok compiled
    simp only [compiled,bind,Option.bind]
    cases firstHit : failure f.firstError qs with
    | some pair =>
      obtain ⟨arg,item⟩ := pair
      have bad := failure_some firstHit
      rw [first_value] at bad
      exact bad_single (c := arg) (x := item) seed (by omega)
    | none =>
      have one (d y : Int) : f.first d y = f.expectedFirst d y := by
        have agree := failure_none guarded firstHit d y
        rw [first_value] at agree
        omega
      by_cases same : k = l
      · simp only [ite_eq_left same]
        exact law.complete seed one (Or.inl same)
      · simp only [ite_eq_right same]
        cases move : failure f.movement ps with
        | none =>
          have fixed (d y : Int) : f.first d y = f.initial d := by
            have agree := failure_none changed move d y
            rw [movement_value] at agree
            omega
          exact law.complete seed one (Or.inr fixed)
        | some pair =>
          obtain ⟨arg,item⟩ := pair
          have bad := failure_some move
          rw [movement_value] at bad
          exact bad_pair (c := arg) (x := item) law seed one same (by omega)

end ECMA.Arrays.Methods
