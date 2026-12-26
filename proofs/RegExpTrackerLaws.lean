import RegExpTracker

namespace ECMA.RegExp
open JSText

variable {m : Bool} {a : Context} {xs : Codes}

theorem ready_iff (m : Bool) (ps : List Pattern) (a : Context) (xs : Codes) :
    ready ps a (endHint m xs) = true ↔ ∃ p ∈ ps, Run m p a xs a xs := by
  simp only [ready, List.any_eq_true, run_nullable]

theorem split_empty (m : Bool) (ps : List Pattern) (a : Context) (K : Context → Codes → Prop) :
    (∃ p ∈ ps, ∃ b t, Run m p a [] b t ∧ K b t) ↔ ready ps a outside = true ∧ K a [] := by
  rw [show outside = endHint m [] from rfl, ready_iff]
  constructor
  · rintro ⟨p,mem,b,t,run,h⟩
    obtain ⟨rfl,rfl⟩ := run.unchanged (Nat.zero_le _)
    exact ⟨⟨p,mem,run⟩,h⟩
  · rintro ⟨⟨p,mem,run⟩,h⟩
    exact ⟨p,mem,a,[],run,h⟩

theorem split_step (m : Bool) (ps : List Pattern) (a : Context)
    (u : Nat) (xs : Codes) (K : Context → Codes → Prop) :
    (∃ p ∈ ps, ∃ b t, Run m p a (u :: xs) b t ∧ K b t) ↔
      (∃ q ∈ advance ps a (mark m u) u, ∃ b t, Run m q (mark m u) xs b t ∧ K b t) ∨
      (ready ps a (mark m u) = true ∧ K a (u :: xs)) := by
  have nullable : ready ps a (mark m u) = true ↔ ∃ p ∈ ps, Run m p a (u :: xs) a (u :: xs) :=
    ready_iff m ps a (u :: xs)
  simp only [advance, List.mem_eraseDups, List.mem_flatMap, nullable]
  constructor
  · rintro ⟨p,mem,b,t,run,h⟩
    by_cases consumed : t.length ≤ xs.length
    · obtain ⟨q,deriv,r⟩ := (consumes ..).mp ⟨run,consumed⟩
      exact .inl ⟨q,⟨p,mem,deriv⟩,b,t,r,h⟩
    · obtain ⟨rfl,rfl⟩ := run.unchanged (by simp; omega)
      exact .inr ⟨⟨p,mem,run⟩,h⟩
  · rintro (⟨q,⟨p,mem,deriv⟩,b,t,r,h⟩ | ⟨⟨p,mem,r⟩,h⟩)
    · exact ⟨p,mem,b,t,((consumes ..).mpr ⟨q,deriv,r⟩).1,h⟩
    · exact ⟨p,mem,a,u :: xs,r,h⟩

theorem advance_iff (m : Bool) (ps : List Pattern) (a : Context) (u : Nat)
    (xs : Codes) (b : Context) (t : Codes) (le : t.length ≤ xs.length) :
    (∃ q ∈ advance ps a (mark m u) u, Run m q (mark m u) xs b t) ↔
      ∃ p ∈ ps, Run m p a (u :: xs) b t := by
  simp only [advance,List.mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨q,⟨p,mem,deriv⟩,r⟩
    exact ⟨p,mem,((consumes ..).mpr ⟨q,deriv,r⟩).1⟩
  · rintro ⟨p,mem,r⟩
    obtain ⟨q,deriv,run⟩ := (consumes ..).mp ⟨r,le⟩
    exact ⟨q,⟨p,mem,deriv⟩,run⟩

theorem Tracker.remember_iff (t : Tracker) (m : Bool) (a : Context) (u : Nat)
    (xs : Codes) (b : Context) (r : Codes) (le : r.length ≤ xs.length) :
    (t.remember a (mark m u) u).Holds m (mark m u) xs b r ↔
      t.Holds m a (u :: xs) b r := by
  induction t using Tracker.rec
      (motive_2 := fun l => ∀ c s, s.length ≤ xs.length →
        ((l.remember a (mark m u) u).Holds m (mark m u) xs c s ↔
          l.Holds m a (u :: xs) c s)) generalizing b r with
  | basic | constant => rfl
  | behind positive ps => rw [remember,Holds,Holds,advance_iff m ps a u xs b r le]
  | both p q ih jh | either p q ih jh => rw [remember,Holds,Holds,ih b r le,jh b r le]
  | negate p ih => rw [remember,Holds,Holds,ih b r le]
  | split ps seed active ih jh =>
      rw [remember,Holds,Holds,jh b r le]
      apply or_congr_left
      constructor
      · rintro ⟨p,mem,c,s,h,k⟩
        exact ⟨p,mem,c,s,h,(ih c s (Nat.le_trans h.le le)).mp k⟩
      · rintro ⟨p,mem,c,s,h,k⟩
        exact ⟨p,mem,c,s,h,(ih c s (Nat.le_trans h.le le)).mpr k⟩
  | nil => intros; rfl
  | cons h tail ih jh =>
      rename_i c s bound
      rw [Pending.remember,Pending.Holds,Pending.Holds,ih c s bound,jh c s bound]

variable {origin : Context} {full : Codes}

theorem Tracker.dead_false (t : Tracker) (dead : t.dead = true) : ¬t.Holds m origin full a xs := by
  induction t using Tracker.rec (motive_2 := fun _ => True) with
  | basic ps =>
      simp [Tracker.dead] at dead
      simp [dead,Holds]
  | both p q ih jh =>
      simp only [Tracker.dead, Bool.or_eq_true] at dead
      rw [Holds]
      exact fun h => dead.elim (fun x => ih x h.1) (fun x => jh x h.2)
  | either p q ih jh =>
      simp only [Tracker.dead, Bool.and_eq_true] at dead
      rw [Holds]
      exact fun h => h.elim (ih dead.1) (jh dead.2)
  | negate p _ | behind => contradiction
  | constant b => cases b <;> simp [Tracker.dead,Holds] at dead ⊢
  | split ps seed active _ _ =>
      cases ps <;> cases active <;> simp [Tracker.dead, Holds, Pending.Holds] at dead ⊢
  | nil | cons => trivial

theorem Pending.insertUnique_iff (live : Pending) (t : Tracker) :
    (live.insertUnique t).Holds m origin full a xs ↔ t.Holds m origin full a xs ∨ live.Holds m origin full a xs := by
  match live with
  | .nil => rfl
  | .cons h tail =>
      rw [insertUnique]
      split
      · rename_i eq
        subst h
        rw [Pending.Holds]
        exact ⟨Or.inr, fun h => h.elim Or.inl id⟩
      · rw [Pending.Holds, Pending.Holds, tail.insertUnique_iff]
        exact or_left_comm
termination_by structural live

theorem Pending.insert_iff (live : Pending) (t : Tracker) :
    (live.insert t).Holds m origin full a xs ↔ t.Holds m origin full a xs ∨ live.Holds m origin full a xs := by
  rw [insert]
  split
  · rename_i dead
    simp [Tracker.dead_false t dead]
  · exact live.insertUnique_iff t

theorem check_polarity (v p : Bool) :
    (v == p) = true ↔ (v = true ↔ p = true) := by cases v <;> cases p <;> decide

theorem Tracker.empty_iff (t : Tracker) (m : Bool) (a : Context) :
    t.accept a = true ↔ t.Holds m a [] a [] := by
  induction t using Tracker.rec
      (motive_2 := fun l => l.accept a = true ↔ l.Holds m a [] a []) with
  | basic ps => simp only [accept, ready, Holds, List.any_eq_true, whole_empty]
  | constant => rfl
  | behind positive ps =>
      rw [accept,Holds,check_polarity,show outside = endHint m [] from rfl,ready_iff]
  | both p q ih jh => rw [accept,Holds,Bool.and_eq_true,ih,jh]
  | either p q ih jh => rw [accept,Holds,Bool.or_eq_true,ih,jh]
  | negate p ih => rw [accept,Holds,← ih]; cases p.accept a <;> decide
  | split ps seed active ih jh =>
      rw [accept,Holds,Bool.or_eq_true,Bool.and_eq_true,ih,jh,split_empty m ps a (seed.Holds m a [])]
  | nil => simp [Pending.accept,Pending.Holds]
  | cons h tail ih jh => rw [Pending.accept,Pending.Holds,Bool.or_eq_true,ih,jh]


theorem Tracker.step_iff (t : Tracker) (m : Bool) (a : Context) (u : Nat) (xs : Codes) :
    (t.step a (mark m u) u).Holds m (mark m u) xs (mark m u) xs ↔ t.Holds m a (u :: xs) a (u :: xs) := by
  induction t using Tracker.rec
      (motive_2 := fun l =>
        (l.step a (mark m u) u).Holds m (mark m u) xs (mark m u) xs ↔ l.Holds m a (u :: xs) a (u :: xs)) with
  | basic ps =>
      simp only [step, Holds, advance, List.mem_eraseDups, List.mem_flatMap, whole_cons]
      constructor
      · rintro ⟨q,⟨p,mem,deriv⟩,run⟩
        exact ⟨p,mem,q,deriv,run⟩
      · rintro ⟨p,mem,q,deriv,run⟩
        exact ⟨q,⟨p,mem,deriv⟩,run⟩
  | constant => rfl
  | behind positive ps =>
      rw [step,Holds,Holds,check_polarity]
      exact iff_congr (ready_iff m ps a (u :: xs)) Iff.rfl
  | both p q ih jh => rw [step,Holds,Holds,ih,jh]
  | either p q ih jh => rw [step,Holds,Holds,ih,jh]
  | negate p ih => rw [step,Holds,Holds,ih]
  | split ps seed active ih jh =>
      simp only [step,Holds]
      rw [split_step m ps a u xs (seed.Holds m a (u :: xs)), or_assoc]
      apply or_congr
      · constructor
        · rintro ⟨q,mem,b,t,r,h⟩
          exact ⟨q,mem,b,t,r,(seed.remember_iff m a u xs b t r.le).mp h⟩
        · rintro ⟨q,mem,b,t,r,h⟩
          exact ⟨q,mem,b,t,r,(seed.remember_iff m a u xs b t r.le).mpr h⟩
      split
      · rename_i yes
        rw [Pending.insert_iff, ih, jh, and_iff_right yes]
      · rename_i no
        simp [jh,no]
  | nil => rfl
  | cons h tail ih jh => rw [Pending.step, Pending.insert_iff, Pending.Holds, ih, jh]

end ECMA.RegExp
