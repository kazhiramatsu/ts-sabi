import RegExpPositionRuntime

namespace ECMA.RegExp.Position
open JSText Index

/- Two patterns share the same position space when the Unicode,
   multiline and word projection modes agree. The length of the match and all captures may
   differ. We compare only the first code-unit index or the -1 sentinel. -/
def Earlier (i j : Int) : Prop := 0 ≤ i ∧ (j < 0 ∨ i < j)

theorem earlier_iff (r s : Literal) (method other : Method) (xs : Units) :
    Earlier (r.index method xs) (s.index other xs) ↔
      ∃ i, r.Starts xs i ∧ ∀ j, s.Starts xs j → i < j := by
  have h := r.returns method xs
  have k := s.returns other xs
  generalize r.index method xs = a at h ⊢
  generalize s.index other xs = b at k ⊢
  unfold Earlier
  rcases h with ⟨rfl,no⟩ | ⟨i,rfl,first,minimal⟩
  · constructor
    · simp
    · rintro ⟨i,bad,_⟩
      exact False.elim (no i bad)
  · rcases k with ⟨rfl,none⟩ | ⟨j,rfl,second,least⟩
    · exact ⟨fun _ => ⟨i,first,fun n bad => False.elim (none n bad)⟩,by omega⟩
    · constructor
      · rintro ⟨_,lt⟩
        exact ⟨i,first,fun n h => by have := least n h; omega⟩
      · rintro ⟨n,h,lt⟩
        have := minimal n h
        have := lt j second
        omega

def acceptsFrom (m : Bool) (full : Codes) (p : Look) (a : Context) (xs : Codes) : Prop :=
  ∃ b t, p.Matches m outside full a xs b t

def positionState (u m : Bool) (p q : Look) : State :=
  (Core.mk outside (.before (p.compile anySuffix) (q.compile anySuffix) .nil .nil) m).lift u

theorem position_iff (p q : Look) (u m : Bool) (xs : Units) :
    ((positionState u m p q).walk xs).accept = true ↔
      Before m (acceptsFrom m (decode u xs) p) (acceptsFrom m (decode u xs) q)
        outside (decode u xs) := by
  rw [positionState,Core.stream,Core.walk_iff]
  simp only [Engine.Holds,Pending.Holds,not_false_eq_true,true_and,or_false]
  apply Before.congr (bound := (decode u xs).length)
  · intro b t _
    simp only [Look.compile_iff,anySuffix_holds,and_true,acceptsFrom]
  · intro b t _
    simp only [Look.compile_iff,anySuffix_holds,and_true,acceptsFrom]
  · exact Nat.le_refl _

theorem earlier_state (r s : Literal) (method other : Method) (xs : Units)
    (u : r.unicode = s.unicode) (m : r.multiline = s.multiline)
    (proj : r.project = s.project) :
    ((positionState r.unicode r.multiline r.plan.erase s.plan.erase).walk (Case.input r.project xs)).accept = true ↔
    Earlier (r.index method xs) (s.index other xs) := by
  have short (v : Nat) (tail : Codes) : units [] < units (v :: tail) := by
    rw [units,units,width]
    split <;> omega
  have order (v : Nat) (ys zs : Codes) :
      units (v :: ys) < units (v :: zs) ↔ units ys < units zs := by
    rw [units,units]; omega
  rw [position_iff,Before.earliest _ _ _ units short order,earlier_iff]
  simp only [Literal.Starts,Literal.codes,acceptsFrom,u,m,proj]
  constructor
  · rintro ⟨head,tail,eq,⟨b,t,h⟩,first⟩
    refine ⟨units head,⟨head,tail,b,t,eq,rfl,h⟩,?_⟩
    rintro _ ⟨k,r,z,v,full,rfl,run⟩
    exact first k r full ⟨z,v,run⟩
  · rintro ⟨i,⟨head,tail,b,t,eq,rfl,h⟩,first⟩
    refine ⟨head,tail,eq,⟨b,t,h⟩,?_⟩
    rintro k r full ⟨z,v,run⟩
    exact first (units k) ⟨k,r,z,v,full,rfl,run⟩


/- Either ordering is exclusive. A search that misses has index -1
   but comes after every successful search in the ordering above. -/
theorem opposite (a b : Int) (lo : -1 ≤ a) (hi : -1 ≤ b)
    (p q : Bool) (left : p = true ↔ Earlier a b) (right : q = true ↔ Earlier b a) :
    (p != q) = decide (a ≠ b) := by
  unfold Earlier at left right
  cases p <;> cases q <;> simp at left right ⊢ <;> omega

def Literal.withPlan (r : Literal) (plan : Ordered) : Literal := {r with plan}

def positionPair (r : Literal) (plan : Ordered) (unequal : Bool) : Pair :=
  ⟨positionState r.unicode r.multiline r.plan.erase plan.erase,
   positionState r.unicode r.multiline plan.erase r.plan.erase,
   false,unequal,r.project,r.project⟩

theorem Literal.lower_bound (r : Literal) (method : Method) (xs : Units) :
    -1 ≤ r.index method xs := by
  have h := r.bounds method xs
  omega

theorem position_pair_iff (r : Literal) (plan : Ordered) (method other : Method)
    (unequal : Bool) (xs : Units) :
    (positionPair r plan unequal).Fails xs ↔
      decide (r.index method xs = (r.withPlan plan).index other xs) ≠ !unequal := by
  let s := r.withPlan plan
  have order := opposite _ _ (r.lower_bound method xs) (s.lower_bound other xs) _ _
    (earlier_state r s method other xs rfl rfl rfl) (earlier_state s r other method xs rfl rfl rfl)
  unfold Pair.Fails
  rw [Pair.walk_fields]
  let p := ((positionState r.unicode r.multiline r.plan.erase plan.erase).walk (Case.input r.project xs)).accept
  let q := ((positionState r.unicode r.multiline plan.erase r.plan.erase).walk (Case.input r.project xs)).accept
  change ((p != false) != (q != unequal)) = true ↔
    decide (r.index method xs = s.index other xs) ≠ !unequal
  change (p != q) = _ at order
  rw [decide_not] at order
  generalize decide (r.index method xs = s.index other xs) = eq at order ⊢
  revert order
  cases p <;> cases q <;> cases unequal <;> cases eq <;> decide

end ECMA.RegExp.Position
