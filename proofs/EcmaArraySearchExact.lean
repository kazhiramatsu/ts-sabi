import EcmaArraySearchDecision

namespace ECMA.Arrays.Search

open Methods

def File.returned (f : File) (xs : List Int) (c : Int) :=
  f.body.answer (close f.capture c) xs

def File.wanted (f : File) (xs : List Int) (c : Int) :=
  f.spec.answer (close f.postCapture c) xs

structure ShortestFailure (ts js : List Nat) (f : File) (xs : List Int) (c : Int) : Prop where
  short : xs.length ≤ 1
  legal : xs.length < NativeArray.limit
  different : f.returned xs c ≠ f.wanted xs c
  typed : (f.typed xs c).execute = .ok (f.returned xs c)
  execute : f.execute xs c = .ok (f.returned xs c)
  output : f.output xs c = some (f.returned xs c)
  post : (f.post xs c (f.returned xs c)).execute = .ok false
  violates : check ts js xs c = some false
  shorter : ∀ ys : List Int, ys.length < xs.length → ∀ d, check ts js ys d = some true

variable {ts js : List Nat} {f : File} {xs : List Int} {c : Int}

theorem ShortestFailure.refutes (bad : ShortestFailure ts js f xs c) :
    ¬ ProgramCorrect ts js := failed_at xs c bad.violates

theorem exact_failure (parsed : readPair ts js = some f) (found : f.findExact = some (xs,c)) :
    ShortestFailure ts js f xs c := by
  obtain ⟨short,failed,empty⟩ := File.failed found
  have bad : f.returned xs c ≠ f.wanted xs c := by
    intro eq
    rw [(f.answer_iff xs c).mpr eq] at failed
    contradiction
  have runtime : f.execute xs c = .ok (f.returned xs c) := f.body.executes _ _
  have valid : xs.length < NativeArray.limit := by unfold NativeArray.limit; omega
  refine ⟨short,valid,bad,(f.agrees xs c _).mpr runtime,runtime,?_,?_,?_,?_⟩
  · rw [File.output,runtime]
    rfl
  · rw [File.post, Term.execute_unary,Query.typed_executes]
    exact congrArg Except.ok (beq_eq_false_iff_ne.mpr bad)
  · simp [check,NativeArray.valid,parsed,valid,_root_.guard,failed]
  intro ys lt d
  have noItems : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
  have same := empty.resolve_left (by intro eq;rw [eq,List.length_nil] at lt;omega)
  subst ys
  have accepted : f.judge [] d = true := by
    rw [f.answer_iff]
    simp [Query.answer,same]
  simp [check,NativeArray.valid,parsed,NativeArray.limit,_root_.guard,accepted]

theorem exact_none_iff (parsed : readPair ts js = some f) (ok : f.supported = true) :
    f.findExact = none ↔ ProgramCorrect ts js := by
  constructor
  · exact fun found => (characterize parsed).mpr (File.complete ok found)
  · intro all
    cases found : f.findExact with
    | none => rfl
    | some pair =>
      obtain ⟨ys,d⟩ := pair
      exact False.elim ((exact_failure parsed found).refutes all)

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

end ECMA.Arrays.Search
