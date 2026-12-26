import EcmaArraySortPairs

namespace ECMA.Arrays.Sort
open Methods

structure File where
  name : Ident
  array : Ident
  capture : Option Ident
  viaSpread : Bool
  comparison : Key
  comparatorParams : Ident × Ident
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  order : Key
  orderParams : Ident × Ident × Ident × Ident
  countParams : Ident × Ident × Ident
  deriving DecidableEq

def File.method (f : File) : Method := if f.viaSpread then .spread else .toSorted

def File.sortedValues (f : File) (xs : List Int) (c : Int) := f.comparison.typed c xs

def File.typed (f : File) (xs : List Int) (c : Int) := Term.ret (f.sortedValues xs c)

def File.output (f : File) (xs : List Int) (c : Int) := f.method.output f.comparison c xs

def File.checked (f : File) (xs : List Int) (c : Int) (ys : List Int) : Option Bool := do
  if !Indexed.lengthEq ys xs then return false
  let ok ← (Methods.every (f.order.outer c ys) () ys).result.toOption
  if !ok then return false
  (Methods.every (countTest xs ys) () xs).result.toOption

def File.post (f : File) (xs : List Int) (c : Int) (ys : List Int) : Term Bool :=
  Term.branch (Term.ret (ys.length == xs.length))
    (Term.branch (Term.everyIndexed (fun x i => f.order.outerTerm c ys (call ys i x)) ys)
      (Term.everyIndexed (fun x i => countTerm xs ys (call xs i x)) xs) (Term.ret false))
    (Term.ret false)

def File.judge (f : File) (xs : List Int) (c : Int) :=
  (f.output xs c).any fun ys => f.checked xs c ys == some true

def File.rank (f : File) (c x : Int) := f.comparison.rank c x

def File.expected (f : File) (c x : Int) := f.order.rank c x

def File.monotone (f : File) : Prop :=
  ∀ c x y, f.rank c x ≤ f.rank c y → f.expected c x ≤ f.expected c y

def File.test (f : File) (xs : List Int) (c : Int) (ys : List Int) :=
  ys.length == xs.length && f.order.pairs c ys && agreement xs ys

variable {xs ys : List Int}

theorem File.checks (f : File) (c : Int)
    (valid : xs.length < NativeArray.limit) (legal : ys.length < NativeArray.limit) :
    f.checked xs c ys = some (f.test xs c ys) ∧
    (f.post xs c ys).execute = .ok (f.test xs c ys) := by
  simp only [checked, post, Indexed.length_eq valid legal, f.order.order_runs c legal,
    counts_run valid legal, Term.execute_branch, Term.execute_ret, f.order.order_typed c legal,
    counts_typed, test, Except.toOption, bind, Option.bind, Except.bind]
  cases ys.length == xs.length <;> cases f.order.pairs c ys <;> exact ⟨rfl,rfl⟩

theorem File.test_iff (f : File) (c : Int) :
    f.test xs c ys = true ↔ ys.Perm xs ∧ ys.Pairwise (fun x y => f.expected c x ≤ f.expected c y) := by
  simp only [test, Bool.and_eq_true, beq_iff_eq, Key.pairs_iff, ← permutation_iff, expected]
  exact ⟨fun ⟨⟨l,o⟩,p⟩ => ⟨⟨l,p⟩,o⟩, fun ⟨⟨l,p⟩,o⟩ => ⟨⟨l,o⟩,p⟩⟩

theorem File.executes (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.output xs c = some (f.sortedValues xs c) := f.method.returns f.comparison c valid

theorem File.original (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.method.runtime f.comparison c (Sparse.copy xs) =
      some ⟨Sparse.copy xs, Sparse.copy (f.sortedValues xs c), false⟩ := by
  rw [Method.executes _ _ _ valid, method, sortedValues]
  cases f.viaSpread <;> rfl

theorem File.sorted (f : File) (xs : List Int) (c : Int) :
    Sorted (f.rank c) xs (f.sortedValues xs c) := f.comparison.sorted c xs

theorem File.stable (f : File) (c : Int) (valid : xs.length < NativeArray.limit)
    (returned : f.output xs c = some ys) (r : Int) :
    ys.filter (fun x => f.rank c x == r) = xs.filter (fun x => f.rank c x == r) :=
  ((Method.spec _ _ _ valid).mp returned).stable r

theorem File.judge_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ ∃ ys, f.output xs c = some ys ∧ f.checked xs c ys = some true := by
  simp [judge, Option.any_eq_true]

theorem File.correct_iff (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.judge xs c = true ↔ (f.sortedValues xs c).Pairwise (fun x y => f.expected c x ≤ f.expected c y) := by
  have sorted := f.sorted xs c
  have legal := sorted.length ▸ valid
  rw [judge_iff, f.executes c valid]
  simp only [Option.some.injEq, exists_eq_left', (f.checks c valid legal).1,
    f.test_iff, sorted.permutation, true_and]

-- For these pure orderings a failing specification always has a witness
-- of length two. Ties in the implementation must also be specification
-- ties since both possible input orders are quantified.
theorem File.characterize (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c, f.judge xs c = true) ↔ f.monotone := by
  constructor
  · intro all c x y le
    have ok := (f.correct_iff c (by change 2 < NativeArray.limit; decide : [x,y].length < NativeArray.limit)).mp
      (all [x,y] (by change 2 < NativeArray.limit; decide) c)
    rw [sortedValues, f.comparison.pair c x y le, List.pairwise_cons] at ok
    exact ok.1 y List.mem_cons_self
  · intro mono xs legal c
    apply (f.correct_iff c legal).mpr
    exact (f.sorted xs c).order.imp fun h => mono c _ _ h

theorem File.counterexample (f : File) (c x y : Int) (le : f.rank c x ≤ f.rank c y)
    (bad : f.expected c y < f.expected c x) :
    f.output [x,y] c = some [x,y] ∧ f.judge [x,y] c = false := by
  have valid : [x,y].length < NativeArray.limit := by change 2 < NativeArray.limit; decide
  have same : f.sortedValues [x,y] c = [x,y] := f.comparison.pair c x y le
  refine ⟨(f.executes c valid).trans (congrArg some same), ?_⟩
  rw [Bool.eq_false_iff, ne_eq, f.correct_iff c valid, same, List.pairwise_cons]
  exact fun h => (Int.not_le.mpr bad) (h.1 y List.mem_cons_self)

end ECMA.Arrays.Sort
