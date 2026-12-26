import GeneratorYield

/- Relate the static summary to actual generator replies. Only successful
   iterator results with done=false are yields. A return value, thrown
   reason, and any response from a completed generator are excluded. -/
namespace ECMA.Generators.Yields
open Objects

def emitted : Reply → Option Val
  | .ok ⟨v,false⟩ => some v
  | _ => none

def observed (replies : List Reply) : List Val := replies.filterMap emitted

def reply (n : Int) : Reply := .ok ⟨.big n,false⟩

def canonical (xs : List Int) : List Request :=
  List.replicate (xs.length + 1) (.next .undef)

theorem observed_closed (qs : List Request) : observed (qs.map closed) = [] := by
  induction qs with
  | nil => rfl
  | cons q qs ih => cases q <;> exact ih

theorem observed_exit (e : Exit) (rs : List Reply) :
    observed (e.reply :: rs) = observed rs := by cases e <;> rfl

theorem observed_full (xs : List Int) (e : Exit) :
    observed (xs.map reply ++ [e.reply]) = xs.map Val.big := by
  induction xs with
  | nil => exact observed_exit e []
  | cons n xs ih => exact congrArg (Val.big n :: ·) ih

theorem resumed (k : Request → Body) (h : Heap) (q : Request) (qs : List Request) :
    drive (.suspendedYield k) h (q :: qs) =
      drive (.suspendedStart (k q)) h (.next .undef :: qs) := by
  rw [drive,drive]
  rfl

section
variable {b : Body} {xs : List Int} {f : Bool} {h : Heap}
    {qs : List Request} {t : Generators.State} {rs : List Reply}

theorem Full.realized (full : Full b xs f) (h : Heap) :
    ∃ e, falls e = f ∧ drive (.suspendedStart b) h (canonical xs) =
      some ⟨.completed,h,xs.map reply ++ [e.reply],[]⟩ := by
  induction full with
  | finish => exact ⟨_,rfl,rfl⟩
  | @pause k ys _ n _ ih =>
    obtain ⟨e,ending,ran⟩ := ih
    refine ⟨e,ending,?_⟩
    have rest : canonical (n :: ys) = .next .undef :: canonical ys := by
      rw [canonical,List.length_cons,List.replicate_succ]
      rfl
    have tail : drive (.suspendedYield k) h (canonical ys) =
        some ⟨.completed,h,ys.map reply ++ [e.reply],[]⟩ := by
      unfold canonical at ran ⊢
      rw [List.replicate_succ] at ran ⊢
      rw [resumed]
      exact ran
    rw [rest,drive]
    simp only [resume,enter,advance,Option.map_some,Segment.step,Option.bind_eq_bind,
      Option.bind_some,tail]
    rfl

theorem Bounded.requests (bound : Bounded b xs f) (h : Heap) (v : Val) (qs : List Request) :
    ∃ t rs, drive (.suspendedStart b) h (.next v :: qs) = some ⟨t,h,rs,[]⟩ ∧
      (observed rs).Sublist (xs.map Val.big) := by
  induction bound generalizing v qs with
  | @finish e _ _ _ =>
    refine ⟨.completed,e.reply :: qs.map closed,?_,?_⟩
    · rw [drive]
      simp only [resume,enter,advance,Option.map_some,Segment.step,Option.bind_eq_bind,
        Option.bind_some,drive_completed]
      rfl
    · rw [observed_exit,observed_closed]
      exact List.nil_sublist _
  | @pause n rest values k _ inside _ ih =>
    have subset := inside.map Val.big
    cases qs with
    | nil =>
      refine ⟨.suspendedYield k,[reply n],rfl,?_⟩
      exact (List.Sublist.cons_cons (Val.big n) (List.nil_sublist _)).trans subset
    | cons q qs =>
      obtain ⟨t,rs,later,sub⟩ := ih q .undef qs
      refine ⟨t,reply n :: rs,?_,(sub.cons_cons (Val.big n)).trans subset⟩
      rw [drive]
      simp only [resume,enter,advance,Option.map_some,Segment.step,Option.bind_eq_bind,
        Option.bind_some,resumed,later]
      rfl

theorem Bounded.history (bound : Bounded b xs f)
    (history : History h (.suspendedStart b) qs rs t) :
    (observed rs).Sublist (xs.map Val.big) := by
  have ran := history.drive
  cases qs with
  | nil =>
    rw [drive] at ran
    cases ran
    exact List.nil_sublist _
  | cons q qs =>
    cases q with
    | next v =>
      obtain ⟨_,_,also,sub⟩ := bound.requests h v qs
      cases Option.some.inj (ran.symm.trans also)
      exact sub
    | «return» | throw =>
      simp only [drive,resume,enter,Option.bind_eq_bind,Option.bind_some,drive_completed] at ran
      cases ran
      change (observed (qs.map closed)).Sublist _
      rw [observed_closed]
      exact List.nil_sublist _

theorem Bounded.count (bound : Bounded b xs f)
    (history : History h (.suspendedStart b) qs rs t) :
    (observed rs).length ≤ xs.length := by
  simpa using (bound.history history).length_le

end
end ECMA.Generators.Yields
