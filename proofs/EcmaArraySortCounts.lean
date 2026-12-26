import EcmaArrayIndexedContract
import EcmaArrayMethodsPure

/- The multiplicity clause counts by strict equality in both arrays.
   Its outer every visits only the source. Combined with equal lengths,
   this already rules out all additional elements in the target. -/
namespace ECMA.Arrays.Sort
open Primitive Methods

def copies (x : Int) (xs : List Int) :=
  (Methods.filter (keep fun y => strict (.big y) (.big x)) () xs).result

def countTest (xs ys : List Int) : Predicate Unit Error Int :=
  fun _ a => ⟨(), (copies a.item xs).bind fun left =>
    (copies a.item ys).map fun right => .bool (Indexed.lengthEq left right)⟩

def copiesTerm (x : Int) (xs : List Int) :=
  Term.filterList (fun y => Term.ret (y == x)) xs

def countTerm (xs ys : List Int) (a : Argument Int) :=
  Term.binary (copiesTerm a.item xs) (copiesTerm a.item ys) fun l r => l.length == r.length

def agreement (xs ys : List Int) :=
  xs.all fun x => xs.count x == ys.count x

theorem copies_run (x : Int) (xs : List Int) : copies x xs = .ok (xs.filter (· == x)) := by
  rw [copies, filter_pure]
  rfl

theorem copies_term (x : Int) (xs : List Int) :
    (copiesTerm x xs).execute = .ok (xs.filter (· == x)) := by
  rw [copiesTerm, Term.execute_filter]
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.filterMapM_cons, Term.execute_ret, ih, List.filter_cons]
    cases v == x <;> rfl

variable {xs ys : List Int}

private theorem agreement_idx (xs ys : List Int) :
    agreement xs ys = (xs.zipIdx.all fun e => xs.count e.1 == ys.count e.1) := by
  have same := List.all_map (l := xs.zipIdx) (f := Prod.fst)
    (p := fun x => xs.count x == ys.count x)
  rw [List.zipIdx_map_fst] at same
  exact same

theorem counts_run (valid : xs.length < NativeArray.limit) (legal : ys.length < NativeArray.limit) :
    (Methods.every (countTest xs ys) () xs).result = .ok (agreement xs ys) := by
  rw [agreement_idx]
  apply every_total _ _ (fun _ x => xs.count x == ys.count x)
  intro i x _
  have ok := Indexed.length_eq (Nat.lt_of_le_of_lt (List.length_filter_le (· == x) ys) legal)
    (Nat.lt_of_le_of_lt (List.length_filter_le (· == x) xs) valid)
  simp only [countTest, call, copies_run, Except.bind, Except.map, ok, List.count_eq_length_filter]

theorem counts_typed (xs ys : List Int) :
    (Term.everyIndexed (fun x i => countTerm xs ys (call xs i x)) xs).execute = .ok (agreement xs ys) := by
  rw [agreement_idx]
  apply every_typed_total (countTerm xs ys) _ (fun _ x => xs.count x == ys.count x)
  intro i x _
  rw [countTerm, Term.execute_binary, copies_term, copies_term, List.count_eq_length_filter,
    List.count_eq_length_filter]
  rfl

private theorem perm_of_counts (length : xs.length = ys.length)
    (same : ∀ a ∈ xs, xs.count a = ys.count a) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.eq_nil_of_length_eq_zero length.symm
    rw [this]
  | cons x xs ih =>
    have pos := same x List.mem_cons_self
    rw [List.count_cons_self] at pos
    have mem : x ∈ ys := List.count_pos_iff.mp (by omega)
    apply List.Perm.trans _ (List.perm_cons_erase mem).symm
    apply List.Perm.cons
    apply ih (by rw [List.length_erase_of_mem mem, ← length, List.length_cons]; omega)
    intro a h
    by_cases eq : a = x
    · rw [eq, List.count_erase_self, ← pos]; omega
    · have count := same a (List.mem_cons_of_mem _ h)
      rw [List.count_cons_of_ne (Ne.symm eq)] at count
      rwa [List.count_erase_of_ne eq]

theorem permutation_iff :
    ys.length = xs.length ∧ agreement xs ys = true ↔ ys.Perm xs := by
  simp only [agreement, List.all_eq_true, beq_iff_eq]
  exact ⟨fun ⟨len, equal⟩ => (perm_of_counts len.symm equal).symm,
    fun perm => ⟨perm.length_eq, fun x _ => perm.symm.count_eq x⟩⟩

end ECMA.Arrays.Sort
