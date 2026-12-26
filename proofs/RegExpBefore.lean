import RegExpTrackerLaws

namespace ECMA.RegExp
open JSText

/- A starting position satisfies P before Q if P has a successful
   continuation there and Q cannot start at any earlier or equal position.
   If Q never succeeds, any success of P is sufficient. -/
def Before (m : Bool) (p q : Context → Codes → Prop) : Context → Codes → Prop
  | a, [] => ¬ q a [] ∧ p a []
  | a, u :: tail =>
      ¬ q a (u :: tail) ∧ (p a (u :: tail) ∨ Before m p q (mark m u) tail)

theorem Before.congr {m : Bool} {p q r s : Context → Codes → Prop} {bound : Nat}
    (left : ∀ b t, t.length ≤ bound → (p b t ↔ r b t))
    (right : ∀ b t, t.length ≤ bound → (q b t ↔ s b t))
    (a : Context) (xs : Codes) (le : xs.length ≤ bound) :
    Before m p q a xs ↔ Before m r s a xs := by
  induction xs generalizing a with
  | nil => rw [Before,Before,left a [] le,right a [] le]
  | cons u xs ih =>
      rw [Before,Before,left a _ le,right a _ le,ih _ (by simp at le; omega)]

theorem Before.earliest (m : Bool) (p q : Context → Codes → Prop)
    (measure : Codes → Nat)
    (short : ∀ u xs, measure [] < measure (u :: xs))
    (order : ∀ u xs ys, measure (u :: xs) < measure (u :: ys) ↔ measure xs < measure ys)
    (a : Context) (xs : Codes) :
    Before m p q a xs ↔
      ∃ head tail, xs = head ++ tail ∧ p (cursor m a head) tail ∧
        ∀ k t, xs = k ++ t → q (cursor m a k) t → measure head < measure k := by
  induction xs generalizing a with
  | nil =>
      constructor
      · rintro ⟨no,h⟩
        refine ⟨[],[],rfl,h,?_⟩
        intro k t eq ask
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
        exact False.elim (no ask)
      · rintro ⟨head,tail,eq,h,first⟩
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
        exact ⟨fun yes => Nat.lt_irrefl _ (first [] [] rfl yes),h⟩
  | cons u xs ih =>
      rw [Before,ih]
      constructor
      · rintro ⟨no,h | ⟨head,tail,eq,h,first⟩⟩
        · refine ⟨[],_,rfl,h,?_⟩
          rintro (_ | ⟨v,k⟩) t e ask
          · obtain rfl := e
            exact False.elim (no ask)
          · exact short v k
        · refine ⟨u :: head,tail,by rw [eq]; rfl,h,?_⟩
          rintro (_ | ⟨v,k⟩) t e ask
          · obtain rfl := e
            exact False.elim (no ask)
          · obtain ⟨rfl,e'⟩ := List.cons.inj e
            exact (order ..).mpr (first k t e' ask)
      · rintro ⟨head,tail,eq,h,first⟩
        have no : ¬ q a (u :: xs) := by
          intro yes
          have lt := first [] _ rfl yes
          cases head with
          | nil => exact Nat.lt_irrefl _ lt
          | cons v k => exact Nat.lt_asymm lt (short v k)
        refine ⟨no,?_⟩
        cases head with
        | nil =>
            obtain rfl := eq
            exact .inl h
        | cons v head =>
            obtain ⟨rfl,eq'⟩ := List.cons.inj eq
            refine .inr ⟨head,tail,eq',h,?_⟩
            intro k t e ask
            exact (order ..).mp (first (u :: k) t (by rw [e]; rfl) ask)

-- A consumed prefix followed by skip already guarantees a successful
-- match for every remaining suffix. Common after the first matching atom.
def Tracker.guaranteed : Tracker → Bool
  | .constant b => b
  | .basic ps => ps.contains (.seq .eps .skip) || ps.contains .skip
  | .both p q => p.guaranteed && q.guaranteed
  | .either p q => p.guaranteed || q.guaranteed
  | .negate p => p.dead
  | _ => false

def Pending.guaranteed : Pending → Bool
  | .nil => false
  | .cons p ps => p.guaranteed || ps.guaranteed

variable {m : Bool} {a origin : Context} {full xs : Codes}

theorem Tracker.guaranteed_true (t : Tracker) (sure : t.guaranteed = true) :
    t.Holds m origin full a xs := by
  induction t using Tracker.rec (motive_2 := fun _ => True) with
  | basic ps =>
      have h := skip_run m a xs []
      rw [List.append_nil] at h
      rw [guaranteed,Bool.or_eq_true] at sure
      rcases sure with yes | yes
      · exact ⟨_,List.contains_iff_mem.mp yes,_,Run.seq .eps h⟩
      · exact ⟨_,List.contains_iff_mem.mp yes,_,h⟩
  | constant => exact sure
  | both p q ih jh =>
      rw [guaranteed,Bool.and_eq_true] at sure
      exact ⟨ih sure.1,jh sure.2⟩
  | either p q ih jh =>
      rw [guaranteed,Bool.or_eq_true] at sure
      exact sure.imp ih jh
  | negate p _ => exact p.dead_false sure
  | split | behind => contradiction
  | nil | cons => trivial

theorem Pending.guaranteed_true (l : Pending) (sure : l.guaranteed = true) :
    l.Holds m origin full a xs := by
  induction l using Pending.rec (motive_1 := fun _ => True) with
  | nil => contradiction
  | cons p ps _ ih =>
      rw [guaranteed,Bool.or_eq_true] at sure
      exact sure.imp (Tracker.guaranteed_true p) ih
  | _ => trivial

theorem before_next (p q prior trials rest : Prop) :
    (¬(q ∨ prior) ∧ rest ∨ (p ∧ ¬(q ∨ prior) ∨ trials)) ↔
      (¬prior ∧ ¬q ∧ (p ∨ rest) ∨ trials) := by
  constructor
  · rintro (⟨no,r⟩ | ⟨l,no⟩ | t)
    · exact .inl ⟨fun h => no (.inr h),fun h => no (.inl h),.inr r⟩
    · exact .inl ⟨fun h => no (.inr h),fun h => no (.inl h),.inl l⟩
    · exact .inr t
  · rintro (⟨a,b,l | r⟩ | t)
    · exact .inr (.inl ⟨l, fun h => h.elim b a⟩)
    · exact .inl ⟨fun h => h.elim b a,r⟩
    · exact .inr (.inr t)

/- Only a top-level comparison needs to retain earlier starts. The
   ordinary regex tracker and all of its lookaround children keep their
   original transition rules. -/
inductive Engine where
  | regular (t : Tracker)
  | before (p q : Tracker) (prior trials : Pending)
  deriving DecidableEq, Repr

def Engine.step (a z : Context) (u : Nat) : Engine → Engine
  | .regular t => .regular (t.step a z u)
  | .before p q prior trials =>
      -- A new candidate can win if P starts now but no Q can start at
      -- or before this position. Later Q starts cannot invalidate it.
      let seen := (prior.step a z u).insert (q.step a z u)
      let old := trials.step a z u
      if seen.guaranteed then .regular (.split [] (.constant false) old)
      else
        let excluded := Tracker.split [] (.constant false) seen
        let candidate := Tracker.both (p.step a z u) (.negate excluded)
        .before (p.remember a z u) (q.remember a z u) seen (old.insert candidate)

def Engine.accept (a : Context) : Engine → Bool
  | .regular t => t.accept a
  | .before p q prior trials =>
      (!prior.accept a && !q.accept a && p.accept a) || trials.accept a

def Engine.cuts : Engine → List Nat
  | .regular t => t.cuts
  | .before p q prior trials => p.cuts ++ q.cuts ++ prior.cuts ++ trials.cuts

def Engine.Holds (m : Bool) (origin : Context) (full : Codes) :
    Engine → Context → Codes → Prop
  | .regular t, a, xs => t.Holds m origin full a xs
  | .before p q prior trials, a, xs =>
      (¬prior.Holds m origin full a xs ∧
        Before m (p.Holds m origin full) (q.Holds m origin full) a xs) ∨
      trials.Holds m origin full a xs

theorem Pending.empty_iff (l : Pending) (m : Bool) (a : Context) :
    l.accept a = true ↔ l.Holds m a [] a [] := by
  induction l using Pending.rec (motive_1 := fun _ => True) with
  | nil => simp [accept,Holds]
  | cons p ps _ ih => rw [accept,Holds,Bool.or_eq_true,p.empty_iff m a,ih]
  | _ => trivial

theorem Pending.step_iff (l : Pending) (m : Bool) (a : Context) (u : Nat) (xs : Codes) :
    (l.step a (mark m u) u).Holds m (mark m u) xs (mark m u) xs ↔
      l.Holds m a (u :: xs) a (u :: xs) := by
  induction l using Pending.rec (motive_1 := fun _ => True) with
  | nil => rfl
  | cons p ps _ ih => rw [step,insert_iff,Holds,p.step_iff,ih]
  | _ => trivial

theorem Engine.empty_iff (t : Engine) (m : Bool) (a : Context) :
    t.accept a = true ↔ t.Holds m a [] a [] := by
  cases t with
  | regular t => exact t.empty_iff m a
  | before p q prior trials =>
      rw [accept,Holds,Before]
      simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
        Tracker.empty_iff _ m,Pending.empty_iff _ m,and_assoc]

theorem Engine.step_iff (t : Engine) (m : Bool) (a : Context) (u : Nat) (xs : Codes) :
    (t.step a (mark m u) u).Holds m (mark m u) xs (mark m u) xs ↔
      t.Holds m a (u :: xs) a (u :: xs) := by
  cases t with
  | regular t => exact t.step_iff ..
  | before p q prior trials =>
      have ih := p.step_iff m a u xs
      have jh := q.step_iff m a u xs
      have kh := prior.step_iff m a u xs
      have lh := trials.step_iff m a u xs
      have rest := Before.congr (m := m) (p.remember_iff m a u xs)
        (q.remember_iff m a u xs) (mark m u) xs (Nat.le_refl _)
      simp only [step]
      split
      · rename_i sure
        have yes := Pending.guaranteed_true (m := m) (origin := mark m u) (full := xs)
          (a := mark m u) (xs := xs) _ sure
        rw [Pending.insert_iff,jh,kh] at yes
        simp only [Holds,Tracker.Holds,Before.eq_2,List.not_mem_nil,false_and,exists_false,false_or,lh]
        exact (or_iff_right (fun h => yes.elim h.2.1 h.1)).symm
      · simp only [Holds,Tracker.Holds,Pending.insert_iff,ih,jh,kh,lh,rest,
          List.not_mem_nil,false_and,exists_false,false_or]
        rw [Before.eq_2,before_next]

end ECMA.RegExp
