import EcmaArraySparseShape

/- Dense ordinary bigint arrays as instances of the sparse property
   model. Collection visits all indices in order. Encountering a hole or
   a non-bigint is outside this restricted domain. Filling a fixed-size
   result uses a sequence of strict writes with ordinary descriptors. -/
namespace ECMA.Arrays.Sparse.Dense
open Primitive

def read (s : State) (i : Nat) : Option Int :=
  match s.get (.nat i) with
  | .big x => some x
  | _ => none

def values (s : State) : Option (List Int) := (List.range s.length).mapM (read s)

def fill (s : State) (i : Nat) : List Int → Completion
  | [] => done s
  | x :: xs => (s.write (.nat i) (.big x)).bind fun t => fill t (i + 1) xs

private theorem collect (s : State) (f : Nat → Int) (indices : List Nat)
    (agree : ∀ i ∈ indices, read s i = some (f i)) :
    indices.mapM (read s) = some (indices.map f) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [List.mapM_cons, agree i List.mem_cons_self,
      ih (fun j h => agree j (List.mem_cons_of_mem _ h))]
    rfl

theorem copy_length (xs : List Int) : (copy xs).length = xs.length := List.length_map _

theorem copy_cell {xs : List Int} {i : Nat} (h : i < xs.length) :
    (copy xs).slots (.nat i) = some { value := .big xs[i] } := by
  simp [copy, State.dense, List.getElem?_eq_getElem h]

theorem copy_empty {xs : List Int} {i : Nat} (h : xs.length ≤ i) :
    (copy xs).slots (.nat i) = none := by
  simp [copy, State.dense, List.getElem?_eq_none h]

theorem values_copy (xs : List Int) : values (copy xs) = some xs := by
  rw [values, copy_length, collect _ (fun i => xs[i]?.getD 0)]
  · congr 1
    apply List.ext_getElem (by simp)
    intro i l r
    simp [List.getElem?_eq_getElem r]
  · intro i hi
    have h := List.mem_range.mp hi
    simp [read, State.get, copy_cell h, List.getElem?_eq_getElem h]

variable {s : State} {xs : List Int}

private theorem plain_ext (ok : Ordinary s) (length : s.length = xs.length)
    (slots : ∀ k, s.slots k = (copy xs).slots k) : s = copy xs := by
  cases s
  rw [copy, State.dense, State.mk.injEq]
  exact ⟨length.trans (copy_length xs).symm, funext slots, ok.writable, ok.extensible, ok.clear⟩

private def outside (start stop : Nat) : Key → Prop
  | .nat j => j < start ∨ stop ≤ j
  | .other _ => True

private theorem filling (ok : Ordinary s) (length : s.length = xs.length) (i : Nat) (ys : List Int)
    (size : i + ys.length = xs.length)
    (same : ∀ k, outside i xs.length k → s.slots k = (copy xs).slots k)
    (rest : ∀ j (h : j < ys.length), (copy xs).slots (.nat (i + j)) =
      some { value := .big ys[j] }) : fill s i ys = done (copy xs) := by
  induction ys generalizing s i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at size
    rw [fill, plain_ext ok length]
    intro k
    apply same
    cases k <;> simp only [outside] <;> first | trivial | omega
  | cons y ys ih =>
    have inside : i < xs.length := by simp only [List.length_cons] at size; omega
    have index := Nat.lt_of_lt_of_le (length ▸ inside : i < s.length) ok.toValid.length
    rw [fill, ok.write]
    change fill _ _ _ = _
    apply ih (ok.put _ _)
    · simp [State.put, Key.bound, index, length, Nat.max_eq_left inside]
    · simp only [List.length_cons] at size
      omega
    · intro k h
      simp only [State.put, State.replace]
      split
      next eq => subst k; exact (rest 0 (Nat.zero_lt_succ _)).symm
      next ne =>
        apply same
        cases k <;> simp only [outside, Key.nat.injEq] at * <;> first | trivial | omega
    · intro j h
      rw [show i + 1 + j = i + (j+1) by omega]
      exact rest (j+1) (Nat.succ_lt_succ h)

theorem fill_copy (valid : xs.length < NativeArray.limit) (ys : List Int)
    (same : ys.length = xs.length) : fill (copy xs) 0 ys = done (copy ys) := by
  apply filling (copy_ordinary valid) ((copy_length xs).trans same.symm) _ _ (Nat.zero_add _)
  · intro k h
    cases k with
    | other => rfl
    | nat i =>
      simp [outside] at h
      rw [copy_empty h, copy_empty (by omega : xs.length ≤ i)]
  · intro j h
    simpa using (copy_cell h : (copy ys).slots (.nat j) = _)

theorem fill_fresh (valid : xs.length < NativeArray.limit) :
    fill (Iteration.blank xs.length) 0 xs = done (copy xs) := by
  apply filling (Iteration.blank_ordinary (Nat.le_of_lt_succ valid)) rfl _ _ (Nat.zero_add _)
  · intro k h
    cases k with
    | other => rfl
    | nat i =>
      simp [outside] at h
      exact (copy_empty h).symm
  · intro j h
    simpa using (copy_cell h : (copy xs).slots (.nat j) = _)

end ECMA.Arrays.Sparse.Dense
