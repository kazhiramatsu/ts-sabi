import EcmaArrayPolynomialSearch
import EcmaArrayStackRead

namespace ECMA.Arrays.Sparse.Stack

/- A push after a pop produces one new last value. Empty inputs use
   their own nullish defaults and must be checked first. Every remaining
   counterexample is witnessed by a singleton array. -/
open Indexed Sampling

def File.arithmeticOnly (f : File) :=
  RangeOps.arithmetic f.formula && RangeOps.arithmetic f.spec

def File.findExact (f : File) : Option (List Int × Int) :=
  match captureAt f.formula f.spec 0 f.fallback f.specFallback with
  | some c => some ([],c)
  | none =>
    match varyInput (.sub f.formula f.spec) 0 with
    | some (c,x) => some ([x],c)
    | none => none

def File.decideAll (f : File) := f.arithmeticOnly && f.findExact.isNone

def File.emptyAgrees (f : File) := ∀ c, f.value c f.fallback = f.expected c f.specFallback

def File.inspection (f : File) : Option (List Int × Int) → Prop
  | none => (∀ c x, f.value c x = f.expected c x) ∧ f.emptyAgrees
  | some (xs,c) => xs.length ≤ 1 ∧ f.newLast xs c ≠ f.specLast xs c ∧
    (xs = [] ∨ f.emptyAgrees)

variable {f : File} {c : Int} {xs : List Int} {ts js : List Nat}

theorem File.inspect_exact (ok : f.arithmeticOnly = true) : f.inspection f.findExact := by
  have regular : RangeOps.arithmetic (.sub f.formula f.spec) = true := ok
  rw [arithmeticOnly,Bool.and_eq_true] at ok
  rw [findExact]
  cases empty : captureAt f.formula f.spec 0 f.fallback f.specFallback with
  | some c => exact ⟨by decide, captureAt_some ok.1 ok.2 empty,Or.inl rfl⟩
  | none =>
    have holds : f.emptyAgrees := captureAt_none ok.1 ok.2 empty
    cases items : varyInput (.sub f.formula f.spec) 0 with
    | none =>
      refine ⟨fun c x => ?_,holds⟩
      have equal := varyInput_none regular items c x
      rw [Formula.value] at equal
      unfold value expected
      omega
    | some pair =>
      obtain ⟨c,x⟩ := pair
      have diff := varyInput_some regular items
      rw [Formula.value] at diff
      refine ⟨Nat.le_refl 1,?_,Or.inr holds⟩
      change f.formula.value c 0 x ≠ f.spec.value c 0 x
      omega

structure ShortestFailure (ts js : List Nat) (f : File) (xs : List Int) (c : Int) : Prop where
  short : xs.length ≤ 1
  legal : xs.length < NativeArray.limit
  different : f.newLast xs c ≠ f.specLast xs c
  typed : (f.typed xs c).execute = .ok [f.newLast xs c]
  output : f.output xs c = some [f.newLast xs c]
  post : (f.post xs c [f.newLast xs c]).execute = .ok false
  checked : f.checked xs c [f.newLast xs c] = some false
  violates : check ts js xs c = some false
  shorter : ∀ ys : List Int, ys.length < xs.length → ∀ d, check ts js ys d = some true

theorem ShortestFailure.refutes (bad : ShortestFailure ts js f xs c) :
    ¬ ProgramCorrect ts js := failed_at xs c bad.violates

theorem exact_failure (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true)
    (found : f.findExact = some (xs,c)) : ShortestFailure ts js f xs c := by
  have inspected := File.inspect_exact ok
  rw [found,File.inspection] at inspected
  obtain ⟨short,diff,prior⟩ := inspected
  have legal : xs.length < NativeArray.limit := by unfold NativeArray.limit; omega
  have actual := f.returns c legal
  have typed := f.typed_executes c xs
  have singleton : rebuild xs (f.newLast xs c) = [f.newLast xs c] := by
    have earlier : xs.dropLast = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast];omega)
    rw [rebuild,earlier,List.nil_append]
  rw [singleton] at actual typed
  have rejected := mt (f.correct_iff c legal).mp diff
  have failed : f.judge xs c = false := Bool.eq_false_iff.mpr rejected
  have small : [f.newLast xs c].length < NativeArray.limit := by change 1 < NativeArray.limit;decide
  obtain ⟨checked,post⟩ := f.checks c legal small
  rw [File.judge,actual,Option.any_some,checked] at failed
  change f.test xs c [f.newLast xs c] = false at failed
  rw [failed] at checked post
  refine ⟨short,legal,diff,typed,actual,post,checked,?_,?_⟩
  · have no : f.judge xs c = false := Bool.eq_false_iff.mpr rejected
    simp [check,NativeArray.valid,parsed,legal,_root_.guard,no]
  intro ys lt d
  have nil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ys
  have tiny : ([] : List Int).length < NativeArray.limit := by decide
  have empty : f.emptyAgrees := prior.resolve_left (by intro eq;rw [eq] at lt;omega)
  have accepted := (f.correct_iff d tiny).mpr (empty d)
  simp [check,NativeArray.valid,parsed,_root_.guard,accepted,NativeArray.limit]

theorem exact_none_iff (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true) :
    f.findExact = none ↔ ProgramCorrect ts js := by
  constructor
  · intro missing
    have inspected := File.inspect_exact ok
    rw [missing,File.inspection] at inspected
    exact (characterize parsed).mpr inspected
  · intro all
    cases found : f.findExact with
    | none => rfl
    | some pair =>
      obtain ⟨ys,d⟩ := pair
      exact False.elim ((exact_failure parsed ok found).refutes all)

theorem decideAll_correct (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true) :
    f.decideAll = true ↔ ProgramCorrect ts js := by
  rw [File.decideAll,Bool.and_eq_true,ok,eq_self,true_and,Option.isNone_iff_eq_none]
  exact exact_none_iff parsed ok

theorem proved_all (parsed : readPair ts js = some f) (accepted : f.decideAll = true) :
    ProgramCorrect ts js :=
  (decideAll_correct parsed ((Bool.and_eq_true _ _).mp accepted).1).mp accepted

theorem refuted_all (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true)
    (failed : f.decideAll = false) : ¬ ProgramCorrect ts js := by
  intro correct
  rw [(decideAll_correct parsed ok).mpr correct] at failed
  contradiction

end ECMA.Arrays.Sparse.Stack
