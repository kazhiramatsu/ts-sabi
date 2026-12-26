import EcmaArraySplicePrefix
import EcmaArrayRangeExact

namespace ECMA.Arrays.Sparse.Splice

/- A splice insertion only depends on the captured bigint. Check the
   formulas in source order, retaining the first concrete disagreement.
   No finite pool of captures is assumed to cover every polynomial. -/
open Indexed

def distinguish (a b : Formula) :=
  RangeOps.Route.capture (.fill a) (.fill b)

theorem distinguish_complete (a b : Formula)
    (left : RangeOps.arithmetic a = true) (right : RangeOps.arithmetic b = true)
    (same : a.value (distinguish a b) 0 0 = b.value (distinguish a b) 0 0) :
    ∀ c, a.value c 0 0 = b.value c 0 0 := by
  have agreed := RangeOps.Route.capture_complete (n := 0) (v := .fill a) (u := .fill b)
    left right (congrArg RangeOps.Pick.constant same)
  have atZero := RangeOps.Span.at_fix ⟨1,0,by decide⟩ 0
  exact fun c => RangeOps.Pick.constant.inj (RangeOps.Route.agree_sound (v := .fill a)
    (u := .fill b) atZero left right agreed c)

def itemProbe : List Formula → List Formula → Option Int
  | [],[] => none
  | a::as,b::bs =>
    let c := distinguish a b
    if a.value c 0 0 = b.value c 0 0 then itemProbe as bs else some c
  | _,_ => some 0

def evaluated (xs : List Formula) (c : Int) := xs.map fun e => e.value c 0 0

def ProbeResult (xs ys : List Formula) : Option Int → Prop
  | some c => evaluated xs c ≠ evaluated ys c
  | none => ∀ c, evaluated xs c = evaluated ys c

theorem itemProbe_correct (xs ys : List Formula) (left : xs.all RangeOps.arithmetic = true)
    (right : ys.all RangeOps.arithmetic = true) :
    ProbeResult xs ys (itemProbe xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [itemProbe,ProbeResult,evaluated]
  | cons a as ih =>
    cases ys with
    | nil => simp [itemProbe,ProbeResult,evaluated]
    | cons b bs =>
      rw [List.all_cons, Bool.and_eq_true] at left right
      rw [itemProbe]
      dsimp only
      split
      next eq =>
        have tail := ih bs left.2 right.2
        cases found : itemProbe as bs with
        | none =>
          rw [found,ProbeResult] at tail
          intro c
          change a.value c 0 0 :: evaluated as c = b.value c 0 0 :: evaluated bs c
          rw [distinguish_complete a b left.1 right.1 eq, tail]
        | some c =>
          rw [found,ProbeResult] at tail
          exact fun same => tail (List.cons.inj same).2
      next ne => exact fun same => ne (List.cons.inj same).1

def File.arithmeticOnly (f : File) :=
  f.edit.items.all RangeOps.arithmetic && f.spec.items.all RangeOps.arithmetic

inductive Failure where
  | length (n : Nat)
  | items (c : Int)
  deriving DecidableEq

def File.findExact (f : File) : Option Failure :=
  if f.edit.items.length ≠ f.spec.items.length then some (.length 0)
  else match itemProbe f.edit.items f.spec.items with
    | some c => some (.items c)
    | none => (firstLength f.edit f.spec).map .length

def File.decideAll (f : File) := f.arithmeticOnly && f.findExact.isNone

def File.inspection (f : File) : Option Failure → Prop
  | none => firstLength f.edit f.spec = none ∧ ∀ c, f.edit.values c = f.spec.values c
  | some (.length n) => firstLength f.edit f.spec = some n ∧
    (n = 0 ∨ ∀ c, f.edit.values c = f.spec.values c)
  | some (.items c) => f.edit.values c ≠ f.spec.values c

theorem File.inspect_exact {f : File} (ok : f.arithmeticOnly = true) : f.inspection f.findExact := by
  rw [File.arithmeticOnly,Bool.and_eq_true] at ok
  have probe := itemProbe_correct _ _ ok.1 ok.2
  rw [findExact]
  split
  next diff => exact ⟨by rw [firstLength,ite_eq_left diff],Or.inl rfl⟩
  next =>
    cases found : itemProbe f.edit.items f.spec.items with
    | none =>
      rw [found,ProbeResult] at probe
      cases size : firstLength f.edit f.spec with
      | none => exact ⟨size,probe⟩
      | some n => exact ⟨size,Or.inr probe⟩
    | some c =>
      rw [found,ProbeResult] at probe
      exact probe

end ECMA.Arrays.Sparse.Splice
