import EcmaArraySortRuntime
import EcmaArraySortCounts

/- Orderedness as two nested every calls. Each index is a binary64
   Number supplied by the corresponding callback, while projections use
   bigint arithmetic. The i >= j disjunct short-circuits the projection. -/
namespace ECMA.Arrays.Sort
open Primitive Methods
open Indexed (runCode asTest)

def Key.test (k : Key) (c : Int) (i : Nat) (x : Int) (j : Nat) (y : Int) :=
  decide (i ≥ j) || le (k.rank c) x y

def Key.remaining (k : Key) (c : Int) (xs : List Int) (i : Nat) (x : Int) :=
  xs.zipIdx.all fun e => k.test c i x e.2 e.1

def Key.pairs (k : Key) (c : Int) (xs : List Int) :=
  xs.zipIdx.all fun e => k.remaining c xs e.2 e.1

def Key.projected (k : Key) (c x y : Int) : Expr :=
  .bin (if k.descending then .ge else .le) (k.code c x) (k.code c y)

def Key.pairCode (k : Key) (c : Int) (a b : Argument Int) : Expr :=
  .bin .orOp (.bin .ge (.lit (.num a.index)) (.lit (.num b.index))) (k.projected c a.item b.item)

def Key.inner (k : Key) (c : Int) (a : Argument Int) : Methods.Predicate Unit Indexed.Failure Int :=
  fun _ b => asTest (runCode (k.pairCode c a b))

def Key.outer (k : Key) (c : Int) (xs : List Int) : Methods.Predicate Unit Indexed.Failure Int :=
  fun _ a => ⟨(), ((Methods.every (k.inner c a) () xs).result).map Value.bool⟩

def Key.innerTerm (k : Key) (c : Int) (a b : Argument Int) : Term Bool :=
  Term.branch (Term.ret (b.index.le a.index)) (Term.ret true)
    (Term.binary (k.formula.typed c (.ord 0) (Term.ret a.item))
      (k.formula.typed c (.ord 0) (Term.ret b.item)) fun x y =>
        if k.descending then decide (x ≥ y) else decide (x ≤ y))

def Key.outerTerm (k : Key) (c : Int) (xs : List Int) (a : Argument Int) : Term Bool :=
  Term.everyIndexed (fun y j => k.innerTerm c a (call xs j y)) xs

private theorem zero : (JSNumber.ord 0).toBig? = some (Int.ofNat 0) := by decide +kernel

private theorem projection (k : Key) (c x y : Int) :
    runCode (k.projected c x y) = some (.ok (.bool (le (k.rank c) x y))) := by
  have l := k.formula.runtime c x zero
  have r := k.formula.runtime c y zero
  have neg : ∀ a b : Int, -a ≤ -b ↔ a ≥ b := by intros; omega
  unfold runCode Effect.evaluate at l r ⊢
  cases d : k.descending <;> simp only [Key.projected, Key.code, d, Bool.false_eq_true, ite_false,
    ite_true, Eval.expr, l, r, le, Key.rank, Key.value, neg] <;> rfl

private theorem disjunction {l r : Expr} {x y : Bool}
    (first : runCode l = some (.ok (.bool x))) (second : runCode r = some (.ok (.bool y))) :
    runCode (.bin .orOp l r) = some (.ok (.bool (x || y))) := by
  unfold runCode Effect.evaluate at first second ⊢
  rw [Eval.expr, first, second]
  cases x <;> rfl

variable {xs : List Int} {i j : Nat} {x y : Int}

private theorem index_ge (valid : xs.length < NativeArray.limit)
    (first : xs[i]? = some x) (second : xs[j]? = some y) :
    (call xs j y).index.le (call xs i x).index = decide (i ≥ j) := by
  have l := (List.getElem?_eq_some_iff.mp first).choose
  have r := (List.getElem?_eq_some_iff.mp second).choose
  unfold NativeArray.limit at valid
  exact (Source.Scalar.Binary.length_length i j (by omega) (by omega) .ge).symm

theorem Key.pair_runs (k : Key) (c : Int) (valid : xs.length < NativeArray.limit)
    (first : xs[i]? = some x) (second : xs[j]? = some y) :
    runCode (k.pairCode c (call xs i x) (call xs j y)) = some (.ok (.bool (k.test c i x j y))) := by
  rw [pairCode, test, ← index_ge valid first second]
  exact disjunction rfl (projection k c x y)

theorem Key.pair_typed (k : Key) (c : Int) (valid : xs.length < NativeArray.limit)
    (first : xs[i]? = some x) (second : xs[j]? = some y) :
    (k.innerTerm c (call xs i x) (call xs j y)).execute = .ok (k.test c i x j y) := by
  rw [innerTerm, Term.execute_branch, Term.execute_ret, Term.execute_ret,
    index_ge valid first second, Term.execute_binary,
    k.formula.typed_value c zero (Term.execute_ret _),
    k.formula.typed_value c zero (Term.execute_ret _)]
  have neg : ∀ a b : Int, -a ≤ -b ↔ a ≥ b := by intros; omega
  cases h : decide (i ≥ j) <;> cases d : k.descending <;>
    simp [Except.bind, Except.map, test, h, le, rank, d, value, call, neg] <;> rfl

theorem Key.order_runs (k : Key) (c : Int) (valid : xs.length < NativeArray.limit) :
    (Methods.every (k.outer c xs) () xs).result = .ok (k.pairs c xs) := by
  apply every_total _ _ (k.remaining c xs)
  intro i x first
  rw [outer, every_total _ xs (k.test c i x) (by
    intro j y second
    exact congrArg asTest (k.pair_runs c valid first second))]
  rfl

theorem Key.order_typed (k : Key) (c : Int) (valid : xs.length < NativeArray.limit) :
    (Term.everyIndexed (fun x i => k.outerTerm c xs (call xs i x)) xs).execute = .ok (k.pairs c xs) := by
  apply every_typed_total (k.outerTerm c xs) _ (k.remaining c xs)
  intro i x first
  exact every_typed_total (k.innerTerm c (call xs i x)) xs (k.test c i x)
    (fun _ _ second => k.pair_typed c valid first second)

theorem Key.pairs_iff (k : Key) (c : Int) :
    k.pairs c xs = true ↔ xs.Pairwise (fun x y => k.rank c x ≤ k.rank c y) := by
  rw [pairs, List.all_eq_true, Outcome.forall_zip xs (fun x i => k.remaining c xs i x = true),
    List.pairwise_iff_getElem]
  have row (i : Nat) (x : Int) :
      k.remaining c xs i x = true ↔ ∀ j (h : j < xs.length), i < j → k.rank c x ≤ k.rank c xs[j] := by
    rw [remaining, List.all_eq_true, Outcome.forall_zip xs (fun y j => k.test c i x j y = true)]
    simp only [test, le, Bool.or_eq_true, decide_eq_true_eq]
    exact forall_congr' fun j => forall_congr' fun _ => by omega
  simp only [row]
  exact ⟨fun h i j l r => h i l j r, fun h i l j r => h i j l r⟩

end ECMA.Arrays.Sort
