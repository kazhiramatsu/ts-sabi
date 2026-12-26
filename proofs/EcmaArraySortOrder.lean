import Std

/- ECMA-262 (2025) §23.1.3.30.1. The order of comparator invocations
   is implementation-defined. For a pure, consistent comparator on all
   inputs, the permutation of tagged occurrences is nevertheless unique.
   The algorithm below is one witness. The specification makes no
   reference to a particular implementation or its call order. -/
namespace ECMA.Arrays.Sort

abbrev Rank := Int → Int
abbrev Occurrence := Int × Nat

def le (key : Rank) (a b : Int) : Bool := decide (key a ≤ key b)

def earlier (key : Rank) (a b : Occurrence) : Prop :=
  key a.1 < key b.1 ∨ (key a.1 = key b.1 ∧ a.2 < b.2)

def Sorted (key : Rank) (xs ys : List Int) : Prop :=
  ∃ tagged : List Occurrence, tagged.Perm xs.zipIdx ∧
    tagged.map Prod.fst = ys ∧ tagged.Pairwise (earlier key)

def ordered (key : Rank) (xs : List Int) := xs.mergeSort (le key)

theorem trans (key : Rank) (a b c : Int) :
    le key a b = true → le key b c = true → le key a c = true := by
  simp only [le, decide_eq_true_eq]
  omega

theorem total (key : Rank) (a b : Int) : (le key a b || le key b a) = true := by
  simp only [le, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem tagged_before {key : Rank} {a b : Occurrence}
    (different : a.2 ≠ b.2) (sorted : List.zipIdxLE (le key) a b = true) :
    earlier key a b := by
  simp only [List.zipIdxLE, le, decide_eq_true_eq] at sorted
  unfold earlier
  split at sorted
  · split at sorted
    · have lt := of_decide_eq_true sorted
      omega
    · omega
  · contradiction

theorem ordered_sorted (key : Rank) (xs : List Int) : Sorted key xs (ordered key xs) := by
  let tagged := xs.zipIdx.mergeSort (List.zipIdxLE (le key))
  have perm : tagged.Perm xs.zipIdx := List.mergeSort_perm _ _
  have nodup : (tagged.map Prod.snd).Nodup := by
    apply (perm.map Prod.snd).symm.nodup
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have neq : tagged.Pairwise (fun a b => a.2 ≠ b.2) := List.pairwise_map.mp nodup
  have sorted := List.pairwise_mergeSort (List.zipIdxLE_trans (trans key))
    (List.zipIdxLE_total (total key)) xs.zipIdx
  refine ⟨tagged, perm, List.mergeSort_zipIdx, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j ltI ltJ before
  exact tagged_before (List.pairwise_iff_getElem.mp neq i j ltI ltJ before)
    (List.pairwise_iff_getElem.mp sorted i j ltI ltJ before)

variable {key : Rank} {xs ys zs : List Int}

theorem Sorted.unique (a : Sorted key xs ys) (b : Sorted key xs zs) : ys = zs := by
  obtain ⟨as, permA, rfl, orderA⟩ := a
  obtain ⟨bs, permB, rfl, orderB⟩ := b
  have same : as = bs := List.Perm.eq_of_pairwise (by
    intro l r _ _ first second
    unfold earlier at first second
    omega) orderA orderB (permA.trans permB.symm)
  rw [same]

theorem sorted_iff : Sorted key xs ys ↔ ys = ordered key xs := by
  constructor
  · exact fun ok => ok.unique (ordered_sorted ..)
  · rintro rfl
    exact ordered_sorted ..

theorem Sorted.permutation (ok : Sorted key xs ys) : ys.Perm xs := by
  rw [sorted_iff.mp ok]
  exact List.mergeSort_perm ..

theorem Sorted.order (ok : Sorted key xs ys) :
    ys.Pairwise (fun a b => key a ≤ key b) := by
  obtain ⟨_, _, rfl, before⟩ := ok
  rw [List.pairwise_map]
  exact before.imp fun h => by unfold earlier at h; omega

theorem Sorted.length (ok : Sorted key xs ys) : ys.length = xs.length :=
  ok.permutation.length_eq

theorem Sorted.counts (ok : Sorted key xs ys) (v : Int) :
    ys.count v = xs.count v := ok.permutation.count_eq v

-- Stability of complete equal-key subsequences, not just pairs of
-- values. Distinct bigints can share a rank and can repeat arbitrarily.
theorem Sorted.stable (ok : Sorted key xs ys) (rank : Int) :
    ys.filter (fun x => key x == rank) = xs.filter (fun x => key x == rank) := by
  let p := fun x => key x == rank
  have sorted : (xs.filter p).Pairwise (fun a b => le key a b = true) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    have first := (List.mem_filter.mp (List.getElem_mem hi)).2
    have last := (List.mem_filter.mp (List.getElem_mem hj)).2
    simp only [p, beq_iff_eq] at first last
    simp [le, p, first, last]
  have preserved : (xs.filter p).Sublist ys := by
    rw [sorted_iff.mp ok]
    exact List.sublist_mergeSort (trans key) (total key) sorted List.filter_sublist
  have shorter := preserved.filter p
  have same : (xs.filter p).filter p = xs.filter p := by
    apply List.filter_eq_self.mpr
    exact fun _ mem => (List.mem_filter.mp mem).2
  rw [same] at shorter
  exact (shorter.eq_of_length (ok.permutation.filter p).length_eq.symm).symm

theorem ordered_pair (key : Rank) (a b : Int) :
    ordered key [a,b] = if key a ≤ key b then [a,b] else [b,a] := by
  simp [ordered, List.mergeSort_pair, le]

-- The executable JS witness uses a structural insertion sort. Its
-- comparison schedule may differ from the typed merge sort. Only the
-- total pure comparator and the stable result are observable here.
def insertBy (compare : Int → Int → Bool) (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if compare x y then x :: y :: ys else y :: insertBy compare x ys

def insertion (compare : Int → Int → Bool) (xs : List Int) := xs.foldr (insertBy compare) []

private theorem place (key : Rank) (x : Int) (left right : List Int)
    (before : ∀ y ∈ left, (!le key x y) = true)
    (after : ∀ y ∈ right, le key x y = true) :
    insertBy (le key) x (left ++ right) = left ++ x :: right := by
  induction left with
  | nil =>
    cases right with
    | nil => rfl
    | cons y ys =>
      simp only [List.nil_append, insertBy, after y List.mem_cons_self, ite_true]
  | cons y left ih =>
    have lt : le key x y = false := by simpa using before y List.mem_cons_self
    rw [List.cons_append, insertBy, lt, List.cons_append,
      ih (fun z h => before z (List.mem_cons_of_mem _ h))]
    rfl

theorem insertion_ordered (key : Rank) (xs : List Int) :
    insertion (le key) xs = ordered key xs := by
  unfold insertion ordered
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨left, right, whole, rest, before⟩ := List.mergeSort_cons (trans key) (total key) x xs
    rw [List.foldr_cons, ih, rest, whole]
    have order := List.pairwise_mergeSort (trans key) (total key) (x :: xs)
    rw [whole, List.pairwise_append] at order
    exact place key x left right before (List.pairwise_cons.mp order.2.1).1

end ECMA.Arrays.Sort
