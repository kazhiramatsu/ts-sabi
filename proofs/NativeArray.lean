import Translation
import Conversion

/- Native arrays have a uint32 length. Check the final length *after*
   evaluating all constructor arguments and before returning the array.
   A failed argument has priority over the length check. -/
namespace NativeArray
variable {α : Type}

abbrev limit : Nat := 4294967296

def valid (xs : List α) : Bool := decide (xs.length < limit)

theorem length_exact (xs : List α) (h : valid xs = true) :
    (JSNumber.fromBig xs.length).toBig? = some (Int.ofNat xs.length) := by
  apply JSNumber.length_conversion
  simp [valid, limit] at h
  omega

theorem append_valid (xs ys : List α) :
    valid (xs ++ ys) = true ↔ xs.length + ys.length < limit := by
  simp [valid]

theorem first_overflow (n m : Nat) (h : n < limit) :
    limit ≤ n + m ↔ limit - n ≤ m := by omega

theorem append_left (xs ys : List α) (i : Nat) (h : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := List.getElem?_append_left h

theorem append_right (xs ys : List α) (i : Nat) :
    (xs ++ ys)[xs.length + i]? = ys[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

end NativeArray

namespace Outcome
variable {α : Type}

@[simp] def makeArray (t : Outcome (List α)) : Outcome (List α) :=
  bind t fun xs => ⟨xs, NativeArray.valid xs, .capacity⟩

theorem makeArray_run (t : Outcome (List α)) :
    (makeArray t).run = t.run.filter NativeArray.valid := by
  rw [makeArray, run_bind]
  cases t.run <;> simp [run, Option.filter]

theorem makeArray_fault (t : Outcome (List α)) :
    (makeArray t).failure =
    if !t.ok then t.failure
    else if NativeArray.valid t.value then none else some .capacity := by
  cases ho : t.ok <;> cases hv : NativeArray.valid t.value <;> simp [failure, ho, hv]

theorem append_fault (a b : Outcome (List α)) :
    (makeArray (binary a b List.append)).failure =
    if !a.ok then a.failure else if !b.ok then b.failure
    else if a.value.length + b.value.length < NativeArray.limit then none else some .capacity := by
  rw [makeArray_fault]
  cases ha : a.ok <;> cases hb : b.ok <;> simp [ha, hb, failure, NativeArray.append_valid]

end Outcome

namespace Term
variable {α : Type}

def makeArray (t : Term (List α)) : Term (List α) :=
  ⟨t.eval.filter NativeArray.valid, Outcome.makeArray t.out, by
    rw [Outcome.makeArray_run, t.preserves]⟩

@[simp] theorem makeArray_out (t : Term (List α)) :
    (makeArray t).out = Outcome.makeArray t.out := rfl

theorem array_success (t : Term (List α)) (xs : List α) :
    (makeArray t).eval = some xs ↔ t.eval = some xs ∧ xs.length < NativeArray.limit := by
  simp [makeArray, NativeArray.valid]

def append (a b : Term (List α)) : Term (List α) := binary a b List.append

theorem append_success (a b : Term (List α)) (xs : List α) :
    (makeArray (append a b)).eval = some xs ↔
    ∃ ys zs, a.eval = some ys ∧ b.eval = some zs ∧
      xs = ys ++ zs ∧ ys.length + zs.length < NativeArray.limit := by
  rw [array_success]
  simp [append, binary, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  grind

end Term

attribute [simp] Term.append NativeArray.valid NativeArray.limit

-- A maximum-length witness is a mathematical list. No allocator, engine
-- limit or bounded search needs to construct it during verification.
theorem NativeArray.full {α : Type} (p : α → Prop) (v : α) (ok : p v) :
    ∃ xs : List α, xs.length = 4294967295 ∧ (∀ x ∈ xs, p x) := by
  refine ⟨List.replicate 4294967295 v, List.length_replicate, ?_⟩
  intro x hx
  have eq := (List.mem_replicate.mp hx).2
  exact eq.symm ▸ ok

theorem Outcome.excludes_failure {α : Type} {body : Outcome α} {post : α → Outcome Bool}
    {fault : Fault} (h : body.failure = some fault) : ¬ body.Meets post := by
  rintro ⟨v, hv, _⟩
  have hn := (failure_iff body).mpr ⟨v, hv⟩
  rw [h] at hn
  contradiction

namespace NativeArray
variable {α : Type}

-- Unlike concat, an array literal creates individual properties without
-- a final Set(length). Keys starting at 2^32 - 1 are ordinary properties.
-- Only the dense, length-indexed prefix is observable in this fragment.
def elements (xs : List α) : List α := xs.take 4294967295

@[simp] theorem elements_length (xs : List α) :
    (elements xs).length = min 4294967295 xs.length := by simp [elements]

@[simp, grind =] theorem elements_valid (xs : List α) (h : xs.length < 4294967296) :
    elements xs = xs := List.take_of_length_le (by omega)

theorem elements_index (xs : List α) (i : Nat) (hi : i < 4294967295) :
    (elements xs)[i]? = xs[i]? := by simp [elements, hi]

theorem elements_extra (xs ys : List α) (h : xs.length = 4294967295) :
    elements (xs ++ ys) = xs := by
  unfold elements
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

end NativeArray

namespace Term
variable {α : Type}

def arrayLiteral (t : Term (List α)) := unary t NativeArray.elements

theorem arrayLiteral_eval (t : Term (List α)) :
    (arrayLiteral t).eval = t.eval.map NativeArray.elements := rfl

theorem literal_fault (t : Term (List α)) :
    (arrayLiteral t).out.failure = t.out.failure := by
  cases h : t.out.ok <;> simp [arrayLiteral, Outcome.failure, h]

end Term

attribute [simp] Term.arrayLiteral

theorem Outcome.excludes_false {α : Type} {body : Outcome α} {post : α → Outcome Bool}
    (h : body.ok = true ∧ (post body.value).ok = true ∧ (post body.value).value = false) :
    ¬ body.Meets post := by
  rw [meets_iff, check]
  simp [h.2.2]
