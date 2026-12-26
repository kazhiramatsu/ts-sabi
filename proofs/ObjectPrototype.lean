import ObjectLaws

/- Replacing an ordinary [[Prototype]] link cannot create a cycle.
   The algorithm may reject a cycle, reject a new parent for a sealed
   object, or return no answer when its traversal budget is too small. -/
namespace ECMA.Objects

inductive Reach (s : Heap) (y : Ref) : Option Ref → Prop
  | here : Reach s y (some y)
  | step (rest : Reach s y (s x).proto) : Reach s y (some x)

def Acyclic (s : Heap) := ∀ x, ¬ Reach s x (s x).proto

variable {s : Heap} {x y z : Ref} {p q : Option Ref} {n : Nat}

theorem Reach.chain (start : Reach s y p) (more : Reach s x (s y).proto) :
    Reach s x p := by
  induction start with
  | here => exact .step more
  | step _ ih => exact .step ih

theorem safe_clear (safe : safeParent s x n p = some true) : ¬ Reach s x p := by
  induction n generalizing p with
  | zero => cases p <;> simp [safeParent] at safe; intro h; cases h
  | succ n ih =>
    cases p with
    | none => intro h; cases h
    | some y =>
      rw [safeParent] at safe
      split at safe
      · contradiction
      · intro h
        cases h with
        | here => contradiction
        | step tail => exact ih safe tail

theorem unsafe_reaches (bad : safeParent s x n p = some false) : Reach s x p := by
  induction n generalizing p with
  | zero => cases p <;> simp [safeParent] at bad
  | succ n ih =>
    cases p with
    | none => simp [safeParent] at bad
    | some y =>
      rw [safeParent] at bad
      split at bad
      · subst y; exact .here
      · exact .step (ih bad)

theorem Reach.rejected (path : Reach s x p) : ∃ fuel, ∀ n ≥ fuel, safeParent s x n p = some false := by
  induction path with
  | here =>
    refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => contradiction
    | succ n => simp [safeParent]
  | @step y _ ih =>
    obtain ⟨fuel, rest⟩ := ih
    refine ⟨fuel + 1, fun n hn => ?_⟩
    cases n with
    | zero => contradiction
    | succ n =>
      rw [safeParent]
      split
      · rfl
      · exact rest n (Nat.le_of_succ_le_succ hn)

def reparent (s : Heap) (x : Ref) (p : Option Ref) : Heap := put s x { s x with proto := p }

@[simp] theorem parent_here : (reparent s x p x).proto = p := by simp [reparent]

@[simp] theorem parent_other (ne : y ≠ x) : reparent s x p y = s y := by simp [reparent, ne]

-- Every path either already existed, or uses the new edge once.
theorem Reach.reparent (clear : ¬ Reach s x p) (path : Reach (reparent s x p) y q) :
    Reach s y q ∨ (Reach s x q ∧ Reach s y p) := by
  induction path with
  | here => exact .inl .here
  | @step z _ ih =>
    by_cases same : z = x
    · subst z
      rw [parent_here] at ih
      exact .inr ⟨.here, ih.resolve_right (fun h => clear h.1)⟩
    · rw [parent_other same] at ih
      rcases ih with old | ⟨first, last⟩
      · exact .inl (.step old)
      · exact .inr ⟨.step first, last⟩

theorem Acyclic.reparent (ok : Acyclic s) (clear : ¬ Reach s x p) :
    Acyclic (reparent s x p) := by
  intro y cycle
  have splitPath := cycle.reparent clear
  by_cases eq : y = x
  · subst y
    rw [parent_here] at splitPath
    exact clear (splitPath.elim id And.left)
  · rw [parent_other eq] at splitPath
    exact splitPath.elim (ok y) (fun h => clear (h.2.chain h.1))

theorem same_parent (same : (s x).proto = p) :
    ordinarySetPrototypeOf n x p s = some ⟨s, .ok true, []⟩ := by
  simp [ordinarySetPrototypeOf, same]
  rfl

theorem locked_parent (changed : (s x).proto ≠ p) (locked : (s x).extensible = false) :
    ordinarySetPrototypeOf n x p s = some ⟨s, .ok false, []⟩ := by
  simp [ordinarySetPrototypeOf, changed, locked]
  rfl

theorem cycle_denied (changed : (s x).proto ≠ p) (cycle : safeParent s x n p = some false) :
    ordinarySetPrototypeOf n x p s = some ⟨s, .ok false, []⟩ := by
  cases ext : (s x).extensible
  · exact locked_parent changed ext
  · simp [ordinarySetPrototypeOf, changed, ext, cycle]
    rfl

theorem parent_changed (changed : (s x).proto ≠ p) (ext : (s x).extensible)
    (safe : safeParent s x n p = some true) :
    ordinarySetPrototypeOf n x p s = some ⟨reparent s x p, .ok true, [.prototype x p]⟩ := by
  simp [ordinarySetPrototypeOf, changed, ext, safe, reparent]
  rfl

theorem prototype_acyclic {out : Finish Bool} (ok : Acyclic s)
    (ran : ordinarySetPrototypeOf n x p s = some out) :
    Acyclic out.heap ∧ (∀ z, (out.heap z).props = (s z).props ∧
      (out.heap z).privates = (s z).privates) ∧ ∀ z ≠ x, out.heap z = s z := by
  have unchanged : out.heap = s ∨ (out.heap = reparent s x p ∧ ¬ Reach s x p) := by
    by_cases same : (s x).proto = p
    · rw [same_parent same] at ran; cases ran; exact .inl rfl
    cases ext : (s x).extensible
    · rw [locked_parent same ext] at ran; cases ran; exact .inl rfl
    cases safe : safeParent s x n p with
    | none => simp [ordinarySetPrototypeOf, same, ext, safe, unsupported] at ran
    | some b =>
      cases b
      · rw [cycle_denied same safe] at ran; cases ran; exact .inl rfl
      · rw [parent_changed same ext safe] at ran
        cases ran; exact .inr ⟨rfl, safe_clear safe⟩
  rcases unchanged with stable | ⟨changed, clear⟩
  · simp [stable, ok]
  · rw [changed]
    refine ⟨ok.reparent clear, ?_, fun _ ne => parent_other ne⟩
    intro z
    by_cases eq : z = x
    · subst z; simp [reparent]
    · simp [eq]

end ECMA.Objects
