import EcmaArrayStackFile
import EcmaArrayIndexedContract

namespace ECMA.Arrays.Sparse.Stack
open Primitive Methods

def number (n : Nat) : JSNumber := .fromBig n

def lengthTest (xs ys : List Int) : Bool :=
  let len := run (xs.map Value.big) .length
  strict (run (ys.map Value.big) .length) (if strict len (.num (number 0)) then .num (number 1) else len)

def finalIndex (ys : List Int) (key : JSNumber) :=
  key.eq ((size (ys.map Value.big)).sub (number 1))

def File.testAt (f : File) (xs : List Int) (c : Int) (i : Nat) (y : Int) :=
  (rebuild xs (f.specLast xs c))[i]? == some y

def File.matchCore (f : File) (xs : List Int) (c old : Int) (a : Argument Int) (last : Bool) :
    Reply Unit Indexed.Failure Value :=
  if last then
    Indexed.asTest (Indexed.runCode (.bin .eq (.lit (.big a.item)) (f.spec.code c (.ord 0) (.big old))))
  else ⟨(), .ok (.bool (strict (.big a.item) (run (xs.map Value.big) (.index a.index))))⟩

def File.matches (f : File) (xs ys : List Int) (c old : Int) : Predicate Unit Indexed.Failure Int :=
  fun _ a => f.matchCore xs c old a (finalIndex ys a.index)

def File.termCore (f : File) (xs : List Int) (c : Int) (a : Argument Int) (last : Bool) : Term Bool :=
  let old := xs.getLast?.getD f.specFallback
  Term.branch (Term.ret last)
    (Term.binary (Term.ret a.item) (f.spec.typed c (.ord 0) (Term.ret old)) (· == ·))
    (Term.binary (Term.ret a.item) (Term.byNumber (Term.ret xs) (Term.ret a.index)) (· == ·))

def File.matchTerm (f : File) (xs ys : List Int) (c : Int) (a : Argument Int) : Term Bool :=
  f.termCore xs c a (finalIndex ys a.index)

variable {xs ys : List Int} {i : Nat} {y : Int}

private theorem eq_num (m n : Nat) (l : m ≤ maxLength) (r : n ≤ maxLength) :
    (number m).eq (number n) = (m == n) := by
  unfold maxLength at *
  exact (Source.Scalar.Binary.length_length m n (by omega) (by omega) .eq).symm

theorem length_test (valid : xs.length < NativeArray.limit) (legal : ys.length < NativeArray.limit) :
    lengthTest xs ys = (ys.length == xs.length - 1 + 1) := by
  have sx : xs.length ≤ maxLength := Nat.le_of_lt_succ valid
  have sy : ys.length ≤ maxLength := Nat.le_of_lt_succ legal
  rw [lengthTest, run, run, size_map, size_map]
  change strict (.num (number ys.length)) (if (number xs.length).eq (number 0)
    then .num (number 1) else .num (number xs.length)) = _
  rw [eq_num _ _ sx (by decide)]
  cases h : xs.length with
  | zero => exact eq_num _ 1 sy (by decide)
  | succ n =>
    rw [Nat.add_sub_cancel]
    exact eq_num _ _ sy (h ▸ sx)

private theorem symm_eq (a b : JSNumber) : a.eq b = b.eq a := by
  simp only [JSNumber.eq]
  cases a.raw <;> cases b.raw <;> simp [JSNum.eq, BEq.comm]

theorem final_index (legal : ys.length < NativeArray.limit) (present : ys[i]? = some y) :
    finalIndex ys (call ys i y).index = decide (i = ys.length - 1) := by
  have bound : ys.length ≤ maxLength := Nat.le_of_lt_succ legal
  have ix := (List.getElem?_eq_some_iff.mp present).choose
  rw [finalIndex, size_map, number, symm_eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change (JSNumber.sub _ _).eq (.fromBig i) = true ↔ _
  rw [numeric_eq _ i (by omega), Key.numeric, JSNumber.difference_index _
    _ (by unfold maxLength at bound; omega) (by decide), ite_eq_left (by omega : 1 ≤ ys.length)]
  simp [eq_comm]

private theorem last_test (f : File) (c old x : Int) :
    Indexed.runCode (.bin .eq (.lit (.big x)) (f.spec.code c (.ord 0) (.big old))) =
      some (.ok (.bool (x == f.expected c old))) := by
  have h := f.spec.runtime c old zero_exact
  unfold Indexed.runCode Effect.evaluate at h ⊢
  simp only [Eval.expr, h]
  rfl

theorem File.test_last (f : File) (xs : List Int) (c y : Int) :
    f.testAt xs c (xs.length - 1) y = (y == f.specLast xs c) := by
  rw [testAt, rebuild, List.getElem?_append_right (by rw [List.length_dropLast]; exact Nat.le_refl _),
    List.length_dropLast, Nat.sub_self, List.getElem?_cons_zero]
  exact BEq.comm

theorem File.test_earlier (f : File) (c y : Int) (early : i < xs.length - 1) :
    f.testAt xs c i y = (y == xs[i]'(by omega)) := by
  have h : i < xs.dropLast.length := by rwa [List.length_dropLast]
  rw [testAt, rebuild, List.getElem?_append_left h, List.getElem?_dropLast, ite_eq_left early,
    List.getElem?_eq_getElem (by omega)]
  exact BEq.comm

private theorem File.final_case (f : File) (xs : List Int) (c : Int) (a : Argument Int) :
    f.matchCore xs c (xs.getLast?.getD f.specFallback) a true =
      ⟨(), .ok (.bool (a.item == f.specLast xs c))⟩ ∧
    (f.termCore xs c a true).execute = .ok (a.item == f.specLast xs c) := by
  rw [matchCore, termCore, Term.execute_branch, Term.execute_ret]
  simp only [ite_true, Except.bind, Term.execute_binary, Term.execute_ret,
    f.spec.typed_value c zero_exact (Term.execute_ret _), last_test]
  exact ⟨rfl,rfl⟩

private theorem File.early_case (f : File) (xs : List Int) (c : Int) (a : Argument Int) (x : Int)
    (read : run (xs.map Value.big) (.index a.index) = .big x)
    (typed : (Term.byNumber (Term.ret xs) (Term.ret a.index)).execute = .ok x) :
    f.matchCore xs c (xs.getLast?.getD f.specFallback) a false =
      ⟨(), .ok (.bool (a.item == x))⟩ ∧
    (f.termCore xs c a false).execute = .ok (a.item == x) := by
  rw [matchCore, termCore, Term.execute_branch, Term.execute_ret]
  simp only [Bool.false_eq_true, ite_false, Except.bind,
    Term.execute_binary, Term.execute_ret, typed, read]
  exact ⟨rfl,rfl⟩

theorem File.match_total (f : File) (c : Int)
    (valid : xs.length < NativeArray.limit) (legal : ys.length < NativeArray.limit)
    (size : ys.length = xs.length - 1 + 1) (present : ys[i]? = some y) :
    f.matches xs ys c (xs.getLast?.getD f.specFallback) () (call ys i y) =
      ⟨(), .ok (.bool (f.testAt xs c i y))⟩ ∧
    (f.matchTerm xs ys c (call ys i y)).execute = .ok (f.testAt xs c i y) := by
  have last := final_index legal present
  rw [size, Nat.add_sub_cancel] at last
  by_cases h : i = xs.length - 1
  · rw [decide_eq_true h] at last
    rw [File.matches, matchTerm, last]
    subst i
    rw [test_last]
    exact f.final_case xs c (call _ _ _)
  · have ix := (List.getElem?_eq_some_iff.mp present).choose
    have early : i < xs.length - 1 := by omega
    obtain ⟨read, _, typed⟩ := Indexed.indexed_read (exact_index legal present).2.1 valid
      (List.getElem?_eq_getElem (by omega))
    rw [decide_eq_false h] at last
    rw [File.matches, matchTerm, last, test_earlier f c y early]
    exact f.early_case xs c _ _ read typed

end ECMA.Arrays.Sparse.Stack
