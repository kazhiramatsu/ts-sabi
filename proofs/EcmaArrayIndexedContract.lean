import EcmaArrayIndexedExpr
import LengthComparison

/- The postcondition is a short-circuiting length equality followed by
   every over the result, comparing y at i to f(xs[i], BigInt(i), c).
   A length mismatch cannot trigger a read of a missing element. -/
namespace ECMA.Arrays.Indexed
open Primitive Methods

def Formula.matchesAt (f : Formula) (c : Int) (xs : List Int) (i : Nat) (y : Int) : Bool :=
  xs[i]?.any fun x => y == f.value c i x

def Formula.all (f : Formula) (c : Int) (xs ys : List Int) : Bool :=
  ys.zipIdx.all fun e => f.matchesAt c xs e.2 e.1

def lengthEq (ys xs : List Int) :=
  strict (run (ys.map Value.big) .length) (run (xs.map Value.big) .length)

def Formula.check (f : Formula) (c : Int) (xs ys : List Int) : Except Failure Bool :=
  if lengthEq ys xs then (Methods.every (f.compare c xs) () ys).result else .ok false

def Formula.post (f : Formula) (c : Int) (xs ys : List Int) : Term Bool :=
  Term.branch (Term.ret (ys.length == xs.length))
    (Term.everyIndexed (fun y i => f.compareTerm c xs (call ys i y)) ys) (Term.ret false)

variable {xs ys : List Int} {i : Nat} {y : Int}

theorem length_eq (valid : xs.length < NativeArray.limit) (legal : ys.length < NativeArray.limit) :
    lengthEq ys xs = (ys.length == xs.length) := by
  rw [lengthEq, run, run, size_map, size_map]
  unfold NativeArray.limit at valid legal
  exact (Source.Scalar.Binary.length_length ys.length xs.length (by omega) (by omega) .eq).symm

theorem Formula.compare_total (f : Formula) (c : Int) (valid : xs.length < NativeArray.limit)
    (same : ys.length = xs.length) (present : ys[i]? = some y) :
    f.compare c xs () (call ys i y) = ⟨(), .ok (.bool (f.matchesAt c xs i y))⟩ ∧
    (f.compareTerm c xs (call ys i y)).execute = .ok (f.matchesAt c xs i y) := by
  have lt : i < xs.length := same ▸ (List.getElem?_eq_some_iff.mp present).choose
  have read := List.getElem?_eq_getElem lt
  have legal : ys.length < NativeArray.limit := same ▸ valid
  obtain ⟨_, index, converted⟩ := exact_index legal present
  rw [matchesAt, read]
  exact ⟨congrArg asTest (f.compare_code c _ read valid index converted),
    f.compare_typed c _ read valid index converted⟩

theorem Formula.checks (f : Formula) (c : Int) (valid : xs.length < NativeArray.limit)
    (legal : ys.length < NativeArray.limit) :
    f.check c xs ys = .ok ((ys.length == xs.length) && f.all c xs ys) := by
  rw [check, length_eq valid legal]
  by_cases same : ys.length = xs.length
  · simp only [same, BEq.rfl, ite_true, Bool.true_and]
    exact every_total (f.compare c xs) ys (f.matchesAt c xs)
      fun _ _ present => (f.compare_total c valid same present).1
  · simp [same]

theorem Formula.post_executes (f : Formula) (c : Int) (valid : xs.length < NativeArray.limit) :
    (f.post c xs ys).execute = .ok ((ys.length == xs.length) && f.all c xs ys) := by
  rw [post, Term.execute_branch, Term.execute_ret, Term.execute_ret]
  by_cases same : ys.length = xs.length
  · simp only [same, BEq.rfl, Except.bind, ite_true, Bool.true_and]
    exact every_typed_total (f.compareTerm c xs) ys (f.matchesAt c xs)
      fun _ _ present => (f.compare_total c valid same present).2
  · simp [same, Except.bind]

theorem Formula.all_iff (f : Formula) (c : Int) :
    ((ys.length == xs.length) && f.all c xs ys) = true ↔
      ys = xs.mapIdx (fun j x => f.value c j x) := by
  rw [Bool.and_eq_true, beq_iff_eq, all, List.all_eq_true,
    Outcome.forall_zip ys (fun y i => f.matchesAt c xs i y = true)]
  constructor
  · rintro ⟨len, prop⟩
    apply List.ext_getElem (by simpa using len)
    intro i hi _
    have source : i < xs.length := len ▸ hi
    have ok := prop i hi
    rw [matchesAt, List.getElem?_eq_getElem source] at ok
    simpa using ok
  · rintro rfl
    refine ⟨List.length_mapIdx, ?_⟩
    intro i hi
    have source := List.length_mapIdx ▸ hi
    simp [matchesAt, List.getElem?_eq_getElem (show i < xs.length from source)]

theorem Formula.correct (f : Formula) (c : Int) (valid : xs.length < NativeArray.limit)
    (legal : ys.length < NativeArray.limit) :
    (f.check c xs ys = .ok true ↔ ys = xs.mapIdx (fun j x => f.value c j x)) ∧
    ((f.post c xs ys).execute = .ok true ↔ ys = xs.mapIdx (fun j x => f.value c j x)) := by
  rw [f.checks c valid legal, f.post_executes c valid]
  simp only [Except.ok.injEq, f.all_iff, and_self]

end ECMA.Arrays.Indexed
