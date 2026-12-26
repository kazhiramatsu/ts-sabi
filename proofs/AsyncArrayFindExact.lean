import AsyncArrayFindRead
import AsyncArrayFindDecision

namespace ECMA.AsyncArrayFind

structure ShortestFailure (ts js : List Nat) (f : File) (xs : List Int) (c : Int) : Prop where
  short : xs.length ≤ 2
  legal : xs.length < NativeArray.limit
  different : f.returned xs c ≠ f.wanted xs c
  typed : (f.typed xs c).execute = .ok (f.returned xs c)
  output : f.output xs c = some (f.returned xs c)
  asyncExec : Execution xs f.mode (f.test c) (f.initial c) (f.returned xs c)
  post : (f.post xs c (f.returned xs c)).execute = .ok false
  violates : check ts js xs c = some false
  shorter : ∀ ys : List Int, ys.length < xs.length → ∀ d, check ts js ys d = some true

variable {ts js : List Nat} {f : File} {xs : List Int} {c : Int}

theorem ShortestFailure.refutes (bad : ShortestFailure ts js f xs c) :
    ¬ ProgramCorrect ts js := failed_at xs c bad.violates

theorem exact_failure (parsed : readPair ts js = some f) (ok : f.supported = true)
    (found : f.findExact = some (xs,c)) : ShortestFailure ts js f xs c := by
  have inspected := File.inspect_exact ok
  rw [found,File.inspection] at inspected
  obtain ⟨short,failed,prior⟩ := inspected
  have valid : xs.length < NativeArray.limit := by unfold NativeArray.limit; omega
  refine ⟨short,valid,beq_eq_false_iff_ne.mp failed,f.body.typed_executes _ _ _,?_,
    (f.asyncExec _ _ _).mpr rfl,?_,?_,?_⟩
  · rw [File.output,Query.searched]
    rfl
  · rw [File.post_executes,show (f.returned xs c == f.wanted xs c) = false from failed]
  · simp [check,NativeArray.valid,parsed,valid,_root_.guard,failed]
  intro ys lt d
  have legal := Nat.lt_trans lt valid
  simp [check,NativeArray.valid,parsed,legal,_root_.guard,prior ys lt d]

theorem exact_none_iff (parsed : readPair ts js = some f) (ok : f.supported = true) :
    f.findExact = none ↔ ProgramCorrect ts js := by
  constructor
  · intro found
    have inspected := File.inspect_exact ok
    rw [found,File.inspection] at inspected
    exact (readPair_iff.mp parsed).correct.mpr fun xs _ => inspected xs
  · intro all
    cases found : f.findExact with
    | none => rfl
    | some pair =>
      obtain ⟨ys,d⟩ := pair
      exact False.elim ((exact_failure parsed ok found).refutes all)

theorem decideAll_correct (parsed : readPair ts js = some f) (ok : f.supported = true) :
    f.decideAll = true ↔ ProgramCorrect ts js := by
  rw [File.decideAll,Bool.and_eq_true,ok,eq_self,true_and,Option.isNone_iff_eq_none]
  exact exact_none_iff parsed ok

theorem proved_all (parsed : readPair ts js = some f) (accepted : f.decideAll = true) :
    ProgramCorrect ts js :=
  (decideAll_correct parsed ((Bool.and_eq_true _ _).mp accepted).1).mp accepted

theorem refuted_all (parsed : readPair ts js = some f) (ok : f.supported = true)
    (failed : f.decideAll = false) : ¬ ProgramCorrect ts js := by
  intro correct
  rw [(decideAll_correct parsed ok).mpr correct] at failed
  contradiction

end ECMA.AsyncArrayFind
