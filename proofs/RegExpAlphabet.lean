import RegExpAutomaton

namespace ECMA.RegExp
open JSText

/- Each reachable state has its own finite partition of the UTF-16 alphabet.
   Representatives are the smallest code units of the intervals. -/
def SameCell (u v : Nat) (cuts : List Nat) : Prop :=
  ∀ k ∈ cuts, u < k ↔ v < k

def representatives (cuts : List Nat) : Units :=
  ((0 :: cuts).filter fun k => k < 65536).eraseDups.map Nat.toUInt16

def canonical (cuts : List Nat) (u : UInt16) : UInt16 :=
  (((0 :: cuts).filter fun k => decide (k ≤ u.toNat)).max?.getD 0).toUInt16

theorem canonical_cell (u : UInt16) (cuts : List Nat) :
    canonical cuts u ∈ representatives cuts ∧
      SameCell u.toNat (canonical cuts u).toNat cuts := by
  let candidates := (0 :: cuts).filter fun k => decide (k ≤ u.toNat)
  have initial : 0 ∈ candidates := List.mem_filter.mpr ⟨by simp, by simp⟩
  cases h : candidates.max? with
  | none =>
      rw [List.max?_eq_none_iff.mp h] at initial
      contradiction
  | some m =>
      obtain ⟨mem, hmax⟩ := List.max?_eq_some_iff.mp h
      obtain ⟨cut, below⟩ := List.mem_filter.mp mem
      have le := of_decide_eq_true below
      have fits := Nat.lt_of_le_of_lt le u.toNat_lt
      have value : canonical cuts u = m.toUInt16 := by
        unfold canonical
        change (candidates.max?.getD 0).toUInt16 = m.toUInt16
        rw [h]
        rfl
      rw [value]
      refine ⟨List.mem_map.mpr ⟨m, List.mem_eraseDups.mpr
        (List.mem_filter.mpr ⟨cut, decide_eq_true fits⟩), rfl⟩, ?_⟩
      intro k hcut
      rw [Nat.toUInt16_eq, UInt16.toNat_ofNat', Nat.mod_eq_of_lt fits]
      constructor
      · exact fun lt => Nat.lt_of_le_of_lt le lt
      · intro lt
        apply Nat.lt_of_not_ge
        intro h
        exact (Nat.not_le.mpr lt) (hmax k (List.mem_filter.mpr
          ⟨List.mem_cons_of_mem 0 hcut, decide_eq_true h⟩))

theorem representative (u : UInt16) (cuts : List Nat) :
    ∃ v ∈ representatives cuts, SameCell u.toNat v.toNat cuts :=
  ⟨canonical cuts u, canonical_cell u cuts⟩

theorem canonical_congr {u v : UInt16} {cuts : List Nat} (same : SameCell u.toNat v.toNat cuts) :
    canonical cuts u = canonical cuts v := by
  have filters : ((0 :: cuts).filter fun k => decide (k ≤ u.toNat)) =
                 ((0 :: cuts).filter fun k => decide (k ≤ v.toNat)) := by
    apply List.filter_congr
    intro k mem
    rcases List.mem_cons.mp mem with rfl | m
    · simp
    · have eq := same k m
      rw [decide_eq_decide]
      omega
  rw [canonical, canonical, filters]

variable {u v : Nat} {l r : List Nat}

theorem SameCell.left (h : SameCell u v (l ++ r)) : SameCell u v l :=
  fun k m => h k (List.mem_append_left _ m)

theorem SameCell.right (h : SameCell u v (l ++ r)) : SameCell u v r :=
  fun k m => h k (List.mem_append_right _ m)

theorem Class.congr (p : Class) (h : SameCell u v p.cuts) :
    p.accepts u = p.accepts v := by
  induction p with
  | empty => rfl
  | range lo hi =>
      have lower := h lo (by simp [cuts])
      have upper := h (hi + 1) (by simp [cuts])
      simp only [accepts, decide_eq_decide]
      omega
  | union p q ih jh =>
      rw [cuts] at h
      rw [accepts, accepts, ih h.left, jh h.right]
  | neg p ih => rw [accepts, accepts, ih h]

theorem Pattern.derive_congr (p : Pattern) (a z : Context) (h : SameCell u v p.cuts) :
    p.derive a z u = p.derive a z v := by
  induction p with
  | eps | begin | finish | wordBoundary => rfl
  | atom cls => rw [derive, derive, cls.congr h]
  | alt p q ih jh | seq p q ih jh =>
      rw [cuts] at h
      rw [derive, derive, ih h.left, jh h.right]
  | star p ih => rw [derive, derive, ih h]

def Core.cuts (s : Core) : List Nat :=
  (if s.multiline then Class.terminator.cuts else []) ++
    Class.word.cuts ++ s.residuals.flatMap Pattern.cuts

theorem Core.step_congr (s : Core) (h : SameCell u v s.cuts) : s.step u = s.step v := by
  rw [cuts] at h
  have agreeMark : mark s.multiline u = mark s.multiline v := by
    rw [mark, mark, Class.word.congr h.left.right]
    have classes := h.left.left
    cases hm : s.multiline with
    | false => rfl
    | true =>
        rw [hm] at classes
        rw [Class.terminator.congr classes]
  have all (ps : List Pattern) (agree : SameCell u v (ps.flatMap Pattern.cuts)) :
      (ps.flatMap fun p => p.derive s.start (mark s.multiline v) u) = (ps.flatMap fun p => p.derive s.start (mark s.multiline v) v) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
        rw [List.flatMap_cons] at agree
        rw [List.flatMap_cons, List.flatMap_cons, p.derive_congr s.start _ agree.left, ih agree.right]
  simp only [step, agreeMark, all _ h.right]

end ECMA.RegExp
