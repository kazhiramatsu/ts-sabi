import EcmaArraySpliceLiteral
import EcmaArrayStackFile
import EcmaArrayIndexedContract

namespace ECMA.Arrays.Sparse.Splice
open Primitive Dense

structure Patch where
  start : Nat
  remove : Nat
  items : List Indexed.Formula
  bound : start + remove ≤ maxLength
  enough : items.length ≤ remove
  deriving DecidableEq

def Patch.stop (p : Patch) := p.start + p.remove

def Patch.values (p : Patch) (c : Int) := p.items.map fun e => e.value c 0 0

def Patch.apply (p : Patch) (xs : List Int) (c : Int) := edited xs p.start p.remove (p.values c)

def Patch.terms (p : Patch) (c : Int) :=
  Term.mapList (fun e => e.typed c (.ord 0) (Term.ret 0)) p.items

def Patch.typed (p : Patch) (xs : List Int) (c : Int) :=
  Term.unary (p.terms c) (edited xs p.start p.remove)

def changed (out : Outcome) : Option State := out.result.toOption.map (fun _ => out.state)

def Patch.runtime (p : Patch) (xs : List Int) (c : Int) (mutateCopy : Bool) : Option State :=
  (p.items.mapM fun e => Stack.computed e c 0).bind fun vs =>
    if mutateCopy then changed (splice (copy xs) (args p.start p.remove vs))
    else (toSpliced (copy xs) (args p.start p.remove vs)).result.toOption

def Patch.expected (p : Patch) (xs : List Int) (c : Int) : Option (List Int) :=
  (Dense.values (before (copy xs) (.fromBig p.start))).bind fun first =>
    (p.items.mapM fun e => Stack.computed e c 0).bind fun vs =>
      (Dense.values (after (copy xs) (.fromBig p.stop))).map fun last => first ++ vs ++ last

variable {xs : List Int}

theorem Patch.small (p : Patch) : p.start ≤ maxLength ∧ p.remove ≤ maxLength := by
  have h := p.bound
  omega

theorem Patch.valid (p : Patch) (legal : xs.length < NativeArray.limit) (c : Int) :
    (p.apply xs c).length < NativeArray.limit := by
  have h := p.bound
  have m := p.enough
  apply room_for_all legal <;> rw [values, List.length_map] <;> omega

theorem Patch.terms_execute (p : Patch) (c : Int) :
    (p.terms c).execute = .ok (p.values c) := by
  rw [terms, Term.execute_map, values]
  generalize p.items = items
  induction items with
  | nil => rfl
  | cons e rest ih =>
    rw [List.mapM_cons, e.typed_value c Stack.zero_exact (Term.execute_ret _), ih]
    rfl

theorem Patch.typed_executes (p : Patch) (xs : List Int) (c : Int) :
    (p.typed xs c).execute = .ok (p.apply xs c) := by
  rw [typed, Term.execute_unary, terms_execute]
  rfl

theorem Patch.computes (p : Patch) (c : Int) :
    (p.items.mapM fun e => Stack.computed e c 0) = some (p.values c) := by
  rw [values]
  generalize p.items = items
  induction items with
  | nil => rfl
  | cons e rest ih =>
    rw [List.mapM_cons, Stack.computes, ih]
    rfl

theorem Patch.executes (p : Patch) (valid : xs.length < NativeArray.limit) (c : Int)
    (mutateCopy : Bool) : p.runtime xs c mutateCopy = some (copy (p.apply xs c)) := by
  obtain ⟨first,second⟩ := literal_result valid p.small.1 p.small.2 (p.valid valid c)
  rw [runtime, computes, Option.bind_some, first, second]
  cases mutateCopy <;> rfl

theorem Patch.expected_eq (p : Patch) (valid : xs.length < NativeArray.limit) (c : Int) :
    p.expected xs c = some (p.apply xs c) := by
  rw [expected, first_slice valid p.small.1, values_copy, Option.bind_some, computes,
    Option.bind_some, stop, last_slice valid p.bound, values_copy, Option.map_some]
  rfl

theorem Patch.output_length (p : Patch) (xs : List Int) (c : Int) :
    (p.apply xs c).length =
      min p.start xs.length + (p.values c).length + (xs.length - p.stop) := edited_length ..

theorem Patch.empty (p : Patch) (c : Int) : p.apply [] c = p.values c := by
  simp [apply, edited]

theorem Patch.noop (p : Patch) (empty : p.remove = 0) (xs : List Int) (c : Int) :
    p.apply xs c = xs := by
  have bound := p.enough
  have nil : p.items = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [apply, edited, values, nil, empty]

-- Empty input determines the inserted values, including their order.
-- Lengths at the largest legal input and just beyond the earlier start
-- determine both deletion boundaries. A no-op has no observable start.
theorem patches_iff (p q : Patch) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c, p.apply xs c = q.apply xs c) ↔
      p.remove = q.remove ∧ (p.start = q.start ∨ p.remove = 0) ∧
      ∀ c, p.values c = q.values c := by
  constructor
  · intro all
    have same (c : Int) : p.values c = q.values c := by
      simpa only [Patch.empty] using all [] (by decide) c
    have length (n : Nat) (bound : n ≤ maxLength) :
        min p.start n + (n - (p.start+p.remove)) = min q.start n + (n - (q.start+q.remove)) := by
      have legal : (List.replicate n (0 : Int)).length < NativeArray.limit := by
        rw [List.length_replicate]
        exact Nat.lt_succ_of_le bound
      have agree := congrArg List.length (all _ legal 0)
      rw [Patch.output_length, Patch.output_length, same, List.length_replicate, Patch.stop, Patch.stop] at agree
      omega
    have l := p.bound
    have r := q.bound
    have max := length maxLength (Nat.le_refl _)
    have count : p.remove = q.remove := by omega
    refine ⟨count,?_,same⟩
    by_cases zero : p.remove = 0
    · exact Or.inr zero
    have near := length (min p.start q.start + 1) (by omega)
    omega
  · rintro ⟨remove, start | zero, same⟩ xs _ c
    · rw [Patch.apply, Patch.apply, remove, start, same]
    · rw [p.noop zero, q.noop (remove ▸ zero)]

end ECMA.Arrays.Sparse.Splice
