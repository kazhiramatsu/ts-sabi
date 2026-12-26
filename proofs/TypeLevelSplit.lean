import TypeLevelTypes

/- The literal between two 'infer' placeholders selects the first
   occurrence, even when two occurrences overlap. An empty separator
   consumes one character. Texts use UTF-16 throughout. -/
namespace Source.TypeLevel.Template

def first (sep : Text) : Text → Option (Text × Text)
  | [] => none
  | u :: us =>
    if (u :: us).take sep.length = sep then some ([], (u :: us).drop sep.length)
    else (first sep us).map (fun (a,b) => (u :: a,b))

def First (sep xs a b : Text) : Prop :=
  xs = a ++ sep ++ b ∧ ∀ i, i < a.length → (xs.drop i).take sep.length ≠ sep

theorem first_iff {sep xs a b : Text} (nonempty : sep ≠ []) :
    first sep xs = some (a,b) ↔ First sep xs a b := by
  induction xs generalizing a with
  | nil =>
    cases a <;> simp [first,First,nonempty]
  | cons u us ih =>
    have here : (u :: us).take sep.length = sep →
        u :: us = sep ++ (u :: us).drop sep.length := by
      intro eq
      exact (List.take_append_drop sep.length (u :: us)).symm.trans
        (congrArg (· ++ (u :: us).drop sep.length) eq)
    rw [first]
    constructor
    · intro ok
      split at ok
      · rename_i test
        cases ok
        exact ⟨here test, by simp⟩
      · rename_i skip
        obtain ⟨⟨l,r⟩,tail,hit⟩ := Option.map_eq_some_iff.mp ok
        cases hit
        obtain ⟨joined,earlier⟩ := ih.mp tail
        refine ⟨by simp [joined],?_⟩
        intro i atIndex
        cases i with
        | zero => exact skip
        | succ k => exact earlier k (Nat.lt_of_succ_lt_succ atIndex)
    · rintro ⟨joined,earlier⟩
      cases a with
      | nil =>
        have h : u :: us = sep ++ b := by simpa using joined
        have cut : (u :: us).take sep.length = sep := by rw [h]; simp
        rw [ite_eq_left cut]
        simp [h]
      | cons v vs =>
        have skip : (u :: us).take sep.length ≠ sep := earlier 0 (by simp)
        rw [ite_eq_right skip]
        obtain ⟨rfl,tail⟩ := List.cons.inj joined
        have rest : First sep us vs b := by
          exact ⟨tail, fun i lt => earlier (i+1) (Nat.succ_lt_succ lt)⟩
        rw [ih.mpr rest]
        rfl

theorem first_le {sep xs a b other rest : Text} (nonempty : sep ≠ [])
    (ok : first sep xs = some (a,b)) (eq : xs = other ++ sep ++ rest) :
    a.length ≤ other.length := by
  apply Nat.le_of_not_gt
  intro lt
  have h := ((first_iff nonempty).mp ok).2 other.length lt
  apply h
  simp [eq,List.append_assoc]

-- A valid surrogate pair consumes both units. An isolated surrogate
-- remains a single unit, as does any other BMP character.
def pair (u v : UInt16) : Bool :=
  0xd800 ≤ u && u ≤ 0xdbff && 0xdc00 ≤ v && v ≤ 0xdfff

def character : Text → Option (Text × Text)
  | [] => none
  | [u] => some ([u],[])
  | u :: v :: more =>
    if pair u v then some ([u,v],more) else some ([u],v :: more)

def Character (xs a b : Text) : Prop :=
  xs = a ++ b ∧
    ((∃ u, a = [u] ∧ ∀ v rest, b = v :: rest → pair u v = false) ∨
      ∃ u v, a = [u,v] ∧ pair u v = true)

theorem character_iff {xs a b : Text} :
    character xs = some (a,b) ↔ Character xs a b := by
  constructor
  · intro h
    match xs with
    | [] => contradiction
    | [u] => cases h; exact ⟨rfl,.inl ⟨u,rfl,by simp⟩⟩
    | u :: v :: more =>
      cases ok : pair u v
      · simp only [character,ok,Bool.false_eq_true,ite_false] at h
        cases h
        exact ⟨rfl,.inl ⟨u,rfl,by simp [ok]⟩⟩
      · simp only [character,ok,ite_true] at h
        cases h
        exact ⟨rfl,.inr ⟨u,v,rfl,ok⟩⟩
  · rintro ⟨rfl,(⟨u,rfl,ok⟩|⟨u,v,rfl,ok⟩)⟩
    · cases b with
      | nil => rfl
      | cons v rest => simp [character,ok v rest rfl]
    · simp [character,ok]

def split (sep xs : Text) :=
  if sep.isEmpty then character xs else first sep xs

theorem split_iff {sep xs a b : Text} :
    split sep xs = some (a,b) ↔
      (sep = [] ∧ Character xs a b) ∨ (sep ≠ [] ∧ First sep xs a b) := by
  by_cases empty : sep = []
  · simp [split,empty,character_iff]
  · simp [split,List.isEmpty_iff,empty,first_iff empty]

-- A compiler that works on Unicode scalars can disagree with a
-- code-unit search when a fixed literal ends or begins inside a pair.
def safeEnd (xs : Text) : Bool :=
  !xs.getLast?.any fun u => 0xd800 ≤ u && u ≤ 0xdbff

def safeStart (xs : Text) : Bool :=
  !xs.head?.any fun u => 0xdc00 ≤ u && u ≤ 0xdfff

theorem end_whole {xs : Text} (safe : safeEnd xs = true)
    {u v : UInt16} (last : xs.getLast? = some u) : pair u v = false := by
  unfold safeEnd at safe
  rw [last] at safe
  have absent : (decide (0xd800 ≤ u) && decide (u ≤ 0xdbff)) = false :=
    by simpa only [Option.any, Bool.not_eq_true'] using safe
  unfold pair
  rw [absent]
  rfl

theorem start_whole {xs : Text} (safe : safeStart xs = true)
    {u v : UInt16} (head : xs.head? = some v) : pair u v = false := by
  unfold safeStart at safe
  rw [head] at safe
  have absent : (decide (0xdc00 ≤ v) && decide (v ≤ 0xdfff)) = false :=
    by simpa only [Option.any, Bool.not_eq_true'] using safe
  unfold pair
  rw [Bool.and_assoc (decide (0xd800 ≤ u) && decide (u ≤ 0xdbff)),absent]
  simp

end Source.TypeLevel.Template
