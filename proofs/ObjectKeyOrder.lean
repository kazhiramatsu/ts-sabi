import ObjectOrdinary

/- A kernel-reducible equivalent of OrdinaryOwnPropertyKeys.
   Lean's stable merge sort computes in the runtime but its general
   recursive definition can get stuck in a proof by reduction. Use
   stable insertion for certificates and prove agreement for every
   object, including interleaved numeric, string and symbol keys. -/
namespace ECMA.Objects.KeyOrder

def insert (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: rest => if le a b then a :: b :: rest else b :: insert le a rest

def sort (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: rest => insert le a (sort le rest)

private theorem position {le : α → α → Bool} {a : α} {before after : List α}
    (earlier : ∀ b ∈ before, !le a b) (later : ∀ b ∈ after, le a b) :
    insert le a (before ++ after) = before ++ a :: after := by
  induction before with
  | nil =>
    cases after with
    | nil => rfl
    | cons b rest => simp [insert, later b (by simp)]
  | cons b rest ih =>
    have skip : le a b = false := by simpa using earlier b (by simp)
    simp [insert, skip, ih (fun v hv => earlier v (by simp [hv]))]

theorem sort_eq {le : α → α → Bool}
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (xs : List α) : sort le xs = xs.mergeSort le := by
  induction xs with
  | nil => simp [sort]
  | cons a rest ih =>
    obtain ⟨l, r, first, second, earlier⟩ := List.mergeSort_cons trans total a rest
    have ordered := List.pairwise_mergeSort trans total (a :: rest)
    rw [first] at ordered
    have later := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1
    rw [sort, ih, second, first]
    exact position earlier later

def order (keys : List Key) : List Key :=
  let indices := keys.filterMap fun k => k.arrayIndex.map (fun i => (i, k))
  let strings := keys.filter fun k => match k with
    | .str _ => k.arrayIndex.isNone
    | .sym _ => false
  let symbols := keys.filter fun k => match k with
    | .str _ => false
    | .sym _ => true
  ((sort (fun a b => a.1 ≤ b.1) indices).map Prod.snd) ++ strings ++ symbols

theorem order_eq (keys : List Key) : order keys = orderKeys keys := by
  have trans : ∀ a b c : Nat × Key, decide (a.1 ≤ b.1) → decide (b.1 ≤ c.1) →
      decide (a.1 ≤ c.1) := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ l r => Nat.le_trans l r
  have total : ∀ a b : Nat × Key, decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  unfold order orderKeys
  simp only [sort_eq (le := fun a b : Nat × Key => a.1 ≤ b.1) trans total] <;> rfl'

def own (o : Obj) := order ((o.props.map Prod.fst).eraseDups)

theorem own_eq (o : Obj) : own o = o.ownKeys := order_eq _

end ECMA.Objects.KeyOrder
