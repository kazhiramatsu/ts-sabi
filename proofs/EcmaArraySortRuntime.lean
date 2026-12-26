import EcmaArraySortComparator
import EcmaArrayDense

/- ECMA-262 (2025) §§23.1.3.30, 23.1.3.34. For dense ordinary arrays
   of bigints with the standard iterator, skip-holes and read-through-holes
   collect the same items. Every index is written, so sort has no trailing
   deletions. A spread creates an independent value copy. The identity
   flag distinguishes the return of the original array from a fresh one.
   No observable iterator hooks, custom prototypes or proxies. -/
namespace ECMA.Arrays.Sort
open Primitive
open Sparse (copy)
open Sparse.Dense

inductive Method where
  | inPlace
  | spread
  | toSorted
  deriving DecidableEq

structure Response where
  original : Sparse.State
  result : Sparse.State
  aliases : Bool

def Method.runtime (m : Method) (k : Key) (c : Int) (source : Sparse.State) :
    Option Response := do
  let xs ← values source
  let sorted := insertion (k.before c) xs
  let target := match m with
    | .inPlace => source
    | .spread => copy xs
    | .toSorted => Sparse.Iteration.blank source.length
  let answer := fill target 0 sorted
  if answer.error.isSome then none
  else some ⟨if m = .inPlace then answer.state else source, answer.state, decide (m = .inPlace)⟩

def Method.output (m : Method) (k : Key) (c : Int) (xs : List Int) : Option (List Int) :=
  (m.runtime k c (copy xs)).bind fun out => values out.result

def Key.typedCompare (k : Key) (c x y : Int) : Term JSNumber :=
  let a := k.formula.typed c (.ord 0) (Term.ret x)
  let b := k.formula.typed c (.ord 0) (Term.ret y)
  Term.branch (Term.binary a b (fun l r => decide (l < r))) (Term.ret (unitNumber !k.descending))
    (Term.branch (Term.binary a b (fun l r => decide (l > r))) (Term.ret (unitNumber k.descending))
      (Term.ret (.ord 0)))

def Key.typedBefore (k : Key) (c x y : Int) :=
  match (k.typedCompare c x y).execute with
  | .ok n => n.le (.ord 0)
  | .error _ => false

def Key.typed (k : Key) (c : Int) (xs : List Int) := xs.mergeSort (k.typedBefore c)

theorem Key.typed_sign (k : Key) (c x y : Int) :
    (k.typedCompare c x y).execute = .ok (sign (k.rank c x) (k.rank c y)) := by
  have zero : (JSNumber.ord 0).toBig? = some (Int.ofNat 0) := by decide +kernel
  have left := k.formula.typed_value c zero (Term.execute_ret x)
  have right := k.formula.typed_value c zero (Term.execute_ret y)
  simp only [typedCompare, Term.execute_branch, Term.execute_ret, Term.execute_binary,
    left, right, Except.bind, Except.map]
  cases d : k.descending <;> simp only [rank, value, d, sign, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] <;> split <;>
    (repeat' first | rfl | omega | split)

theorem Key.typed_order (k : Key) (c : Int) : k.typedBefore c = le (k.rank c) := by
  funext x y
  rw [typedBefore, k.typed_sign]
  exact sign_order _ _

theorem Key.sorted (k : Key) (c : Int) (xs : List Int) : Sorted (k.rank c) xs (k.typed c xs) := by
  rw [typed, k.typed_order]
  exact ordered_sorted _ _

theorem Key.pair (k : Key) (c a b : Int) (h : k.rank c a ≤ k.rank c b) :
    k.typed c [a,b] = [a,b] := by
  rw [sorted_iff.mp (k.sorted ..), ordered_pair, ite_eq_left h]

variable {xs ys : List Int}

theorem Method.executes (m : Method) (k : Key) (c : Int) (valid : xs.length < NativeArray.limit) :
    m.runtime k c (copy xs) =
      some ⟨if m = .inPlace then copy (k.typed c xs) else copy xs,
        copy (k.typed c xs), decide (m = .inPlace)⟩ := by
  have len := (k.sorted c xs).length
  have sorted : insertion (k.before c) xs = k.typed c xs := by
    rw [k.order, insertion_ordered, Key.typed, k.typed_order]; rfl
  have fillOld := fill_copy valid _ len
  have fillNew := fill_fresh (len ▸ valid : (k.typed c xs).length < NativeArray.limit)
  rw [len] at fillNew
  cases m <;> simp only [runtime, values_copy, bind, Option.bind, sorted, copy_length, fillOld,
    fillNew, Sparse.done] <;> rfl

theorem Method.returns (m : Method) (k : Key) (c : Int) (valid : xs.length < NativeArray.limit) :
    m.output k c xs = some (k.typed c xs) := by
  rw [output, m.executes k c valid, Option.bind_some, values_copy]

theorem Method.spec (m : Method) (k : Key) (c : Int) (valid : xs.length < NativeArray.limit) :
    m.output k c xs = some ys ↔ Sorted (k.rank c) xs ys := by
  rw [m.returns k c valid, Option.some.injEq]
  exact ⟨fun h => h ▸ k.sorted c xs, fun h => (k.sorted c xs).unique h⟩

theorem copies_equivalent (k : Key) (c : Int) (valid : xs.length < NativeArray.limit) :
    Method.spread.runtime k c (copy xs) = Method.toSorted.runtime k c (copy xs) := by
  rw [Method.executes _ _ _ valid, Method.executes _ _ _ valid]
  rfl

theorem in_place (k : Key) (c : Int) (valid : xs.length < NativeArray.limit) :
    Method.inPlace.runtime k c (copy xs) =
      some ⟨copy (k.typed c xs), copy (k.typed c xs), true⟩ :=
  Method.executes _ _ _ valid

end ECMA.Arrays.Sort
