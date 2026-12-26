import EcmaArrayStackPosition

namespace ECMA.Arrays.Sparse.Stack
open Methods

def File.checked (f : File) (xs : List Int) (c : Int) (ys : List Int) : Option Bool := do
  let old ← coalesce (lastValue xs) f.specFallback
  if !lengthTest xs ys then return false
  (Methods.every (f.matches xs ys c old) () ys).result.toOption

def File.post (f : File) (xs : List Int) (c : Int) (ys : List Int) : Term Bool :=
  Term.branch (Term.ret (ys.length == xs.length - 1 + 1))
    (Term.everyIndexed (fun y i => f.matchTerm xs ys c (call ys i y)) ys) (Term.ret false)

def File.test (f : File) (xs : List Int) (c : Int) (ys : List Int) :=
  ys.length == xs.length - 1 + 1 && ys.zipIdx.all (fun e => f.testAt xs c e.2 e.1)

def File.judge (f : File) (xs : List Int) (c : Int) :=
  (f.output xs c).any fun ys => f.checked xs c ys == some true

variable {xs ys : List Int}

theorem File.checks (f : File) (c : Int)
    (valid : xs.length < NativeArray.limit) (legal : ys.length < NativeArray.limit) :
    f.checked xs c ys = some (f.test xs c ys) ∧
    (f.post xs c ys).execute = .ok (f.test xs c ys) := by
  simp only [checked, last_read valid, coalesced, bind, Option.bind, length_test valid legal,
    post, Term.execute_branch, Term.execute_ret, Except.bind, test]
  by_cases h : ys.length = xs.length - 1 + 1
  · have runtime := every_total (f.matches xs ys c (xs.getLast?.getD f.specFallback)) ys (f.testAt xs c)
      (fun _ _ found => (f.match_total c valid legal h found).1)
    have typed := every_typed_total (f.matchTerm xs ys c) ys (f.testAt xs c)
      (fun _ _ found => (f.match_total c valid legal h found).2)
    simp only [h, BEq.rfl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      runtime, typed, Bool.true_and, Except.toOption]
    exact ⟨trivial,trivial⟩
  · simp [h]

theorem File.test_iff (f : File) (c : Int) :
    f.test xs c ys = true ↔ ys = rebuild xs (f.specLast xs c) := by
  rw [test, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    _root_.Outcome.forall_zip ys (fun y i => f.testAt xs c i y = true)]
  constructor
  · rintro ⟨len, agrees⟩
    apply List.ext_getElem (len.trans (rebuilt_length ..).symm)
    intro i hi hj
    have found := agrees i hi
    rw [testAt, beq_iff_eq, List.getElem?_eq_getElem hj, Option.some.injEq] at found
    exact found.symm
  · rintro rfl
    refine ⟨rebuilt_length .., fun i hi => ?_⟩
    rw [testAt, List.getElem?_eq_getElem hi, BEq.rfl]

theorem File.judge_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ ∃ ys, f.output xs c = some ys ∧ f.checked xs c ys = some true := by
  simp [judge, Option.any_eq_true]

theorem File.correct_iff (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.judge xs c = true ↔ f.newLast xs c = f.specLast xs c := by
  rw [judge_iff, f.returns c valid]
  simp only [Option.some.injEq, exists_eq_left', (f.checks c valid (rebuilt_valid valid (f.newLast xs c))).1,
    f.test_iff]
  simp only [rebuild, List.append_cancel_left_eq, List.cons.injEq, and_true]

-- The popped element has only two cases. Any nonempty failure has a
-- singleton witness and the empty case checks the defaults separately.
theorem File.characterize (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c, f.judge xs c = true) ↔
      (∀ c x, f.value c x = f.expected c x) ∧
      (∀ c, f.value c f.fallback = f.expected c f.specFallback) := by
  constructor
  · intro all
    constructor
    · intro c x
      have legal : [x].length < NativeArray.limit := by change 1 < NativeArray.limit; decide
      exact (f.correct_iff c legal).mp (all [x] legal c)
    · intro c
      exact (f.correct_iff c (by decide : ([] : List Int).length < NativeArray.limit)).mp
        (all [] (by decide) c)
  · rintro ⟨nonempty, empty⟩ xs legal c
    rw [f.correct_iff c legal, newLast, specLast]
    cases xs.getLast? with
    | none => exact empty c
    | some x => exact nonempty c x

end ECMA.Arrays.Sparse.Stack
