import EcmaArraySpliceItems

namespace ECMA.Arrays.Sparse.Splice

/- Complete source-level decision and shortest counterexamples. A length
   fault applies to every input of that length. A value fault is fully
   observable on the empty input, without constructing a long list. -/
structure ItemsFailure (ts js : List Nat) (f : File) (c : Int) : Prop where
  different : f.edit.values c ≠ f.spec.values c
  typed : (f.typed [] c).execute = .ok (f.edit.values c)
  output : f.output [] c = some (f.edit.values c)
  expected : f.spec.expected [] c = some (f.spec.values c)
  post : (f.post [] c (f.edit.values c)).execute = .ok false
  checked : f.checked [] c (f.edit.values c) = some false
  violates : check ts js [] c = some false

variable {ts js : List Nat} {f : File} {n : Nat} {c : Int}

theorem ItemsFailure.refutes (bad : ItemsFailure ts js f c) : ¬ ProgramCorrect ts js :=
  failed_at [] c bad.violates

theorem Corresponds.bad_items (pair : Corresponds ts js f)
    (different : f.edit.values c ≠ f.spec.values c) : ItemsFailure ts js f c := by
  have legal : ([] : List Int).length < NativeArray.limit := by decide
  have typed := f.edit.typed_executes [] c
  have output := f.returns c legal
  have expected := f.spec.expected_eq legal c
  have valid := f.edit.valid legal c
  rw [Patch.empty] at typed output expected valid
  have fail : f.test [] c (f.edit.values c) = false := by
    rw [Bool.eq_false_iff,ne_eq,f.test_iff,Patch.empty]
    exact different
  obtain ⟨observed,post⟩ := f.checks c legal valid
  rw [fail] at observed post
  exact ⟨different,typed,output,expected,post,observed,pair.failed_check [] _ legal c output observed⟩

theorem exact_items (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true)
    (found : f.findExact = some (.items c)) : ItemsFailure ts js f c := by
  have inspected := File.inspect_exact ok
  rw [found, File.inspection] at inspected
  exact (readPair_iff.mp parsed).bad_items inspected

theorem exact_length (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true)
    (found : f.findExact = some (.length n)) :
    LengthFailure ts js f n (f.edit.lengthAt n) (f.spec.lengthAt n) ∧
    ∀ xs : List Int, xs.length < n → ∀ c, check ts js xs c = some true := by
  have inspected := File.inspect_exact ok
  rw [found,File.inspection] at inspected
  have pair := readPair_iff.mp parsed
  have failed := pair.bad_length inspected.1 ⟨rfl,rfl⟩
  refine ⟨failed,fun xs shorter c => ?_⟩
  rcases inspected.2 with zero | equal
  · omega
  exact pair.prefix_correct (Nat.lt_trans shorter failed.legal) (equal c)
    (fun k small => failed.shorter k (by omega))

theorem exact_none_iff (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true) :
    f.findExact = none ↔ ProgramCorrect ts js := by
  constructor
  · intro found
    have inspected := File.inspect_exact ok
    rw [found,File.inspection] at inspected
    have sizes := firstLength_spec f.edit f.spec
    rw [inspected.1, IsFirst] at sizes
    apply program_iff.mpr
    exact fun xs valid c => (readPair_iff.mp parsed).prefix_correct valid (inspected.2 c)
      (fun k _ => sizes k)
  · intro all
    cases found : f.findExact with
    | none => rfl
    | some problem =>
      cases problem with
      | items c => exact False.elim ((exact_items parsed ok found).refutes all)
      | length n => exact False.elim ((exact_length parsed ok found).1.refutes all)

theorem decideAll_correct (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true) :
    f.decideAll = true ↔ ProgramCorrect ts js := by
  rw [File.decideAll, Bool.and_eq_true,ok,eq_self,true_and,Option.isNone_iff_eq_none]
  exact exact_none_iff parsed ok

theorem proved_all (parsed : readPair ts js = some f) (accepted : f.decideAll = true) :
    ProgramCorrect ts js :=
  (decideAll_correct parsed ((Bool.and_eq_true _ _).mp accepted).1).mp accepted

theorem refuted_all (parsed : readPair ts js = some f) (ok : f.arithmeticOnly = true)
    (failed : f.decideAll = false) : ¬ ProgramCorrect ts js := by
  intro correct
  rw [(decideAll_correct parsed ok).mpr correct] at failed
  contradiction

end ECMA.Arrays.Sparse.Splice
