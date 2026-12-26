import EcmaArraySpliceRead

/- A mismatch can first appear at index 2^32 - 2. Do not materialize
   such an array in the search or in the kernel. The length theorem
   transports a constant-sized arithmetic witness to every list of the
   indicated length, including lists with arbitrary elements. -/
namespace ECMA.Arrays.Sparse.Splice

def Patch.lengthAt (p : Patch) (n : Nat) :=
  min p.start n + p.items.length + (n - (p.start + p.remove))

theorem Patch.length_eq (p : Patch) (xs : List Int) (c : Int) :
    (p.apply xs c).length = p.lengthAt xs.length := by
  rw [p.output_length, Patch.values, List.length_map]
  rfl

def firstLength (p q : Patch) : Option Nat :=
  if p.items.length ≠ q.items.length then some 0
  else if p.remove = 0 then
    if q.remove = 0 then none else some (q.start + 1)
  else if q.remove = 0 then some (p.start + 1)
  else if p.start ≠ q.start then some (min p.start q.start + 1)
  else if p.remove ≠ q.remove then some (p.start + min p.remove q.remove + 1)
  else none

def IsFirst (p q : Patch) : Option Nat → Prop
  | none => ∀ m, p.lengthAt m = q.lengthAt m
  | some n => n < NativeArray.limit ∧ p.lengthAt n ≠ q.lengthAt n ∧
      ∀ m, m < n → p.lengthAt m = q.lengthAt m

set_option maxHeartbeats 700000 in
theorem firstLength_spec (p q : Patch) : IsFirst p q (firstLength p q) := by
  have le := p.bound
  have ge := q.bound
  unfold firstLength
  repeat' split
  all_goals
    simp only [IsFirst, Patch.lengthAt, NativeArray.limit, maxLength] at *
    try refine ⟨by omega, by omega, ?_⟩
    intros
    omega

structure LengthFailure (ts js : List Nat) (f : File) (n actual expected : Nat) : Prop where
  legal : n < NativeArray.limit
  different : actual ≠ expected
  shorter : ∀ m, m < n → f.edit.lengthAt m = f.spec.lengthAt m
  violates : ∀ xs : List Int, xs.length = n → ∀ c : Int, ∃ ys,
    (f.typed xs c).execute = .ok ys ∧
    f.output xs c = some ys ∧ ys.length = actual ∧
    (f.spec.apply xs c).length = expected ∧
    (f.post xs c ys).execute = .ok false ∧ f.checked xs c ys = some false ∧
    check ts js xs c = some false

variable {ts js : List Nat} {f : File} {n actual expected : Nat}

theorem Corresponds.failed_check (pair : Corresponds ts js f) (xs ys : List Int)
    (ok : xs.length < NativeArray.limit) (c : Int)
    (output : f.output xs c = some ys) (checked : f.checked xs c ys = some false) :
    check ts js xs c = some false := by
  have failed : f.judge xs c = false := by rw [File.judge, output, Option.any_some, checked]; rfl
  simp [check, NativeArray.valid, ok, _root_.guard, readPair_iff.mpr pair, failed]

theorem File.length_test_false (file : File) (xs : List Int) (c : Int)
    (different : (file.edit.apply xs c).length ≠ (file.spec.apply xs c).length) :
    file.test xs c (file.edit.apply xs c) = false := by
  simp only [File.test, beq_eq_false_iff_ne.mpr different, Bool.false_and]

theorem Corresponds.bad_length (pair : Corresponds ts js f)
    (first : firstLength f.edit f.spec = some n)
    (sizes : f.edit.lengthAt n = actual ∧ f.spec.lengthAt n = expected) :
    LengthFailure ts js f n actual expected := by
  have spec := firstLength_spec f.edit f.spec
  rw [first, IsFirst] at spec
  obtain ⟨legal, diff, prior⟩ := spec
  rw [sizes.1, sizes.2] at diff
  refine ⟨legal, diff, prior, ?_⟩
  intro xs len c
  have ok : xs.length < NativeArray.limit := len.symm ▸ legal
  have output := f.returns c ok
  have left : (f.edit.apply xs c).length = actual := by rw [Patch.length_eq, len, sizes.1]
  have right : (f.spec.apply xs c).length = expected := by rw [Patch.length_eq, len, sizes.2]
  have failed := f.length_test_false xs c (by rw [left, right]; exact diff)
  have evaluated := f.checks c ok (f.edit.valid ok c)
  have checked := evaluated.1.trans (congrArg some failed)
  have typed := evaluated.2.trans (congrArg Except.ok failed)
  exact ⟨f.edit.apply xs c, f.edit.typed_executes xs c, output, left, right, typed, checked,
    pair.failed_check xs _ ok c output checked⟩

theorem LengthFailure.refutes (bad : LengthFailure ts js f n actual expected) :
    ¬ ProgramCorrect ts js := by
  obtain ⟨_, _, _, _, _, _, _, hit⟩ :=
    bad.violates (List.replicate n (0 : Int)) List.length_replicate 0
  exact failed_at _ _ hit

end ECMA.Arrays.Sparse.Splice
